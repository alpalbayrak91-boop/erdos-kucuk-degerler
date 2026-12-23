# SPDX-License-Identifier: MIT
"""Offline unit tests for optional, default-off, fail-open Sentry observability in Erdos #272 SAT Runner.

Guarantees:
  1. Default-off behavior (even if SENTRY_DSN is set).
  2. Complete no-op when SENTRY_DSN is missing, blank, or malformed.
  3. Graceful no-op when sentry-sdk is not installed (mandatory dependencies unchanged).
  4. Mocked active tracing across sentry-sdk 1.x/2.x/3.x (start_transaction or start_span,
     explicit crons submodule, isolation_scope tag scoping, zero network imports).
  5. Fail-open resilience: SDK errors in init, check-in, tags, spans, capture_exception, or
     flush never abort scientific verification and never mask a scientific exception.
"""
from __future__ import annotations

import ast
import importlib.util
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest
from typing import Any, Dict, List, Optional, Tuple

ROOT = pathlib.Path(__file__).resolve().parents[1]
RUNNER_PATH = ROOT / "tools" / "erdos272_bosluk123_modal_sat_runner.py"
JSON_PATH = ROOT / "data" / "erdos272_bosluk123_modal_sat_results.json"
REQ_PATH = ROOT / "requirements.txt"
TEST_PATH = pathlib.Path(__file__).resolve()

SYNTHETIC_DSN = "https://publickey@o0.ingest.sentry.invalid/10001"
FORBIDDEN_NET_MODULES = frozenset({"socket", "urllib", "http", "requests", "httpx", "aiohttp"})


def _load_runner_module():
    spec = importlib.util.spec_from_file_location("erdos272_bosluk123_modal_sat_runner", RUNNER_PATH)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


class _FakeSpanContext:
    def __init__(
        self,
        log_list: List[Tuple[str, str, str]],
        kind: str,
        op: str,
        name: str,
        fail_on_enter: bool = False,
        fail_on_exit: bool = False,
    ) -> None:
        self._log = log_list
        self._kind = kind
        self.op = op
        self.name = name
        self._fail_on_enter = fail_on_enter
        self._fail_on_exit = fail_on_exit

    def __enter__(self) -> "_FakeSpanContext":
        if self._fail_on_enter:
            raise RuntimeError("simulated span enter error")
        self._log.append((f"{self._kind}:enter", self.op, self.name))
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> bool:
        if self._fail_on_exit:
            raise RuntimeError("simulated span exit error")
        suffix = "err" if exc_type is not None else "ok"
        self._log.append((f"{self._kind}:exit:{suffix}", self.op, self.name))
        return False


class _FakeScope:
    def __init__(self, scope_History: List[Dict[str, str]]) -> None:
        self.tags: Dict[str, str] = {}
        self._history = scope_History

    def __enter__(self) -> "_FakeScope":
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> bool:
        self._history.append(dict(self.tags))
        return False

    def set_tag(self, key: str, value: Any) -> None:
        self.tags[str(key)] = str(value)


class _FakeCronsNamespace:
    def __init__(self, fail_statuses: Optional[Tuple[str, ...]] = None) -> None:
        self.checkins: List[Dict[str, Any]] = []
        self._counter = 0
        self._fail_statuses = set(fail_statuses or ())

    def capture_checkin(
        self,
        monitor_slug: str,
        status: str,
        check_in_id: Optional[str] = None,
    ) -> str:
        if status in self._fail_statuses:
            raise RuntimeError(f"simulated checkin failure on {status}")
        if check_in_id is None:
            self._counter += 1
            cid = f"chk-{self._counter}"
        else:
            cid = check_in_id
        self.checkins.append(
            {
                "monitor_slug": monitor_slug,
                "status": status,
                "check_in_id": cid,
            }
        )
        return cid


class FakeSentrySdk:
    """Pure in-memory test double for sentry_sdk 1.x / 2.x (zero network I/O)."""

    def __init__(self, legacy_description_only: bool = False, attach_crons: bool = True) -> None:
        self.init_calls: List[Dict[str, Any]] = []
        self.tags: Dict[str, str] = {}
        self.scope_history: List[Dict[str, str]] = []
        self.events_log: List[Tuple[str, str, str]] = []
        self.captured_exceptions: List[BaseException] = []
        self.flush_calls: List[Optional[float]] = []
        if attach_crons:
            self.crons = _FakeCronsNamespace()
        self._legacy_description_only = legacy_description_only

    def init(self, **kwargs: Any) -> None:
        self.init_calls.append(dict(kwargs))

    def isolation_scope(self) -> _FakeScope:
        return _FakeScope(self.scope_history)

    def set_tag(self, key: str, value: Any) -> None:
        self.tags[str(key)] = str(value)

    def start_transaction(self, *, op: str, name: str) -> _FakeSpanContext:
        return _FakeSpanContext(self.events_log, "tx", op, name)

    def start_span(
        self,
        *,
        op: str,
        name: Optional[str] = None,
        description: Optional[str] = None,
    ) -> _FakeSpanContext:
        if self._legacy_description_only and name is not None:
            raise TypeError("legacy start_span expects description keyword")
        label = name if name is not None else (description or "")
        return _FakeSpanContext(self.events_log, "span", op, label)

    def capture_exception(self, exc: BaseException) -> None:
        self.captured_exceptions.append(exc)

    def flush(self, timeout: Optional[float] = None) -> None:
        self.flush_calls.append(timeout)


class FakeSentrySdkV3NoStartTransaction:
    """Simulates sentry-sdk 3.x where start_transaction is removed and crons is separate."""

    def __init__(self) -> None:
        self.init_calls: List[Dict[str, Any]] = []
        self.scope_history: List[Dict[str, str]] = []
        self.events_log: List[Tuple[str, str, str]] = []
        self.flush_calls: List[Optional[float]] = []

    def init(self, **kwargs: Any) -> None:
        self.init_calls.append(dict(kwargs))

    def isolation_scope(self) -> _FakeScope:
        return _FakeScope(self.scope_history)

    def start_span(self, *, op: str, name: str) -> _FakeSpanContext:
        return _FakeSpanContext(self.events_log, "span3", op, name)

    def flush(self, timeout: Optional[float] = None) -> None:
        self.flush_calls.append(timeout)


class BrokenSentrySdk:
    """Adversarial SDK double whose methods raise runtime errors to verify fail-open safety."""

    def __init__(self, fail_init: bool = False) -> None:
        self._fail_init = fail_init
        self.events_log: List[Tuple[str, str, str]] = []
        self.crons = _FakeCronsNamespace(fail_statuses=("in_progress", "ok", "error"))

    def init(self, **_kwargs: Any) -> None:
        if self._fail_init:
            raise RuntimeError("simulated sdk.init failure")

    def set_tag(self, _key: str, _value: Any) -> None:
        raise RuntimeError("simulated set_tag failure")

    def start_transaction(self, *, op: str, name: str) -> _FakeSpanContext:
        return _FakeSpanContext(self.events_log, "tx", op, name, fail_on_exit=True)

    def start_span(self, *, op: str, name: str) -> _FakeSpanContext:
        return _FakeSpanContext(self.events_log, "span", op, name, fail_on_enter=True)

    def capture_exception(self, _exc: BaseException) -> None:
        raise RuntimeError("simulated capture_exception failure")

    def flush(self, timeout: Optional[float] = None) -> None:
        raise RuntimeError(f"simulated flush failure ({timeout})")


class TestOptionalSentryObservability(unittest.TestCase):
    def test_hygiene_ast_no_network_and_mandatory_dependencies_untouched(self) -> None:
        for p in (RUNNER_PATH, TEST_PATH, REQ_PATH):
            txt = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt, f"Forbidden currency byte in {p}")
            self.assertNotIn("/" + "home" + "/" + "alp", txt, f"Forbidden host path in {p}")
        for py_path in (RUNNER_PATH, TEST_PATH):
            tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        root_mod = alias.name.split(".")[0]
                        self.assertNotIn(root_mod, FORBIDDEN_NET_MODULES)
                elif isinstance(node, ast.ImportFrom) and node.module:
                    root_mod = node.module.split(".")[0]
                    self.assertNotIn(root_mod, FORBIDDEN_NET_MODULES)
        req_lines = [
            ln.strip().lower()
            for ln in REQ_PATH.read_text(encoding="utf-8").splitlines()
            if ln.strip() and not ln.strip().startswith("#")
        ]
        self.assertFalse(
            any("sentry" in ln for ln in req_lines),
            "sentry-sdk must remain optional and absent from mandatory requirements.txt",
        )

    def test_default_off_even_when_dsn_present(self) -> None:
        mod = _load_runner_module()
        fake_sdk = FakeSentrySdk()
        baseline = mod.dispatch_bosluk123_modal_sat(mode="verify-disk", json_path=JSON_PATH, environ={})
        obs = mod.OptionalSentryObserver.from_runtime(
            enable_sentry=False,
            environ={"SENTRY_DSN": SYNTHETIC_DSN},
            sdk_module=fake_sdk,
        )
        rep = mod.dispatch_bosluk123_modal_sat(
            mode="verify-disk",
            json_path=JSON_PATH,
            enable_sentry=False,
            environ={"SENTRY_DSN": SYNTHETIC_DSN},
            sentry_sdk_module=fake_sdk,
        )
        self.assertFalse(obs.enabled)
        self.assertFalse(obs.active)
        self.assertEqual(obs.reason, "disabled_by_default")
        self.assertEqual(fake_sdk.init_calls, [])
        self.assertEqual(rep, baseline)

    def test_enabled_without_dsn_or_invalid_dsn_is_complete_noop(self) -> None:
        mod = _load_runner_module()
        fake_sdk = FakeSentrySdk()
        baseline = mod.dispatch_bosluk123_modal_sat(mode="verify-disk", json_path=JSON_PATH, environ={})
        obs_empty = mod.OptionalSentryObserver.from_runtime(
            enable_sentry=True,
            environ={"SENTRY_DSN": "   "},
            sdk_module=fake_sdk,
        )
        obs_invalid = mod.OptionalSentryObserver.from_runtime(
            enable_sentry=False,
            environ={"ALPLAB_ENABLE_SENTRY": "1", "SENTRY_DSN": "not-a-valid-dsn"},
            sdk_module=fake_sdk,
        )
        rep = mod.dispatch_bosluk123_modal_sat(
            mode="verify-disk",
            json_path=JSON_PATH,
            enable_sentry=True,
            environ={},
            sentry_sdk_module=fake_sdk,
        )
        self.assertTrue(obs_empty.enabled)
        self.assertFalse(obs_empty.active)
        self.assertEqual(obs_empty.reason, "missing_dsn")
        self.assertEqual(obs_invalid.reason, "invalid_dsn_format")
        self.assertEqual(fake_sdk.init_calls, [])
        self.assertEqual(rep, baseline)

    def test_enabled_with_missing_sentry_sdk_package_degrades_gracefully(self) -> None:
        mod = _load_runner_module()
        obs = mod.OptionalSentryObserver.from_runtime(
            enable_sentry=True,
            environ={"SENTRY_DSN": SYNTHETIC_DSN},
            sdk_module=False,
        )
        rep = mod.dispatch_bosluk123_modal_sat(
            mode="verify-disk",
            json_path=JSON_PATH,
            enable_sentry=True,
            environ={"SENTRY_DSN": SYNTHETIC_DSN},
            sentry_sdk_module=False,
        )
        self.assertTrue(obs.enabled)
        self.assertFalse(obs.active)
        self.assertEqual(obs.reason, "sentry_sdk_not_installed")
        self.assertEqual(rep["status"], "OK")

    def test_enabled_with_mock_sdk_traces_shards_cron_and_budget_branches(self) -> None:
        mod = _load_runner_module()
        env = {
            "SENTRY_DSN": SYNTHETIC_DSN,
            "SENTRY_ENVIRONMENT": "offline-ci",
            "SENTRY_MONITOR_SLUG": "erdos272-bosluk123",
            "ALPLAB_SENTRY_TRACES_SAMPLE_RATE": "0.5",
        }
        baseline = mod.dispatch_bosluk123_modal_sat(mode="verify-disk", json_path=JSON_PATH, environ={})
        fake_sdk_run = FakeSentrySdk(legacy_description_only=True)
        rep = mod.dispatch_bosluk123_modal_sat(
            mode="verify-disk",
            json_path=JSON_PATH,
            enable_sentry=True,
            environ=env,
            sentry_sdk_module=fake_sdk_run,
        )
        self.assertEqual(rep, baseline)
        self.assertEqual(len(fake_sdk_run.init_calls), 1)
        init_kw = fake_sdk_run.init_calls[0]
        self.assertEqual(init_kw["dsn"], SYNTHETIC_DSN)
        self.assertEqual(init_kw["environment"], "offline-ci")
        self.assertEqual(init_kw["traces_sample_rate"], 0.5)
        self.assertFalse(init_kw["send_default_pii"])
        self.assertEqual(
            fake_sdk_run.events_log,
            [
                ("tx:enter", "verification.controller", "erdos272.dispatch_bosluk123"),
                ("span:enter", "verification.shard", "BOSLUK_1"),
                ("span:exit:ok", "verification.shard", "BOSLUK_1"),
                ("span:enter", "verification.shard", "BOSLUK_2"),
                ("span:exit:ok", "verification.shard", "BOSLUK_2"),
                ("span:enter", "verification.shard", "BOSLUK_3"),
                ("span:exit:ok", "verification.shard", "BOSLUK_3"),
                ("tx:exit:ok", "verification.controller", "erdos272.dispatch_bosluk123"),
            ],
        )
        self.assertEqual(
            fake_sdk_run.crons.checkins,
            [
                {"monitor_slug": "erdos272-bosluk123", "status": "in_progress", "check_in_id": "chk-1"},
                {"monitor_slug": "erdos272-bosluk123", "status": "ok", "check_in_id": "chk-1"},
            ],
        )
        self.assertEqual(len(fake_sdk_run.scope_history), 1)
        scoped_tags = fake_sdk_run.scope_history[0]
        self.assertEqual(scoped_tags["verification.status"], "OK")
        self.assertEqual(scoped_tags["verification.mode"], "verify-disk")
        self.assertEqual(len(scoped_tags["verification.results_sha12"]), 12)
        self.assertNotIn(SYNTHETIC_DSN, json.dumps(scoped_tags))
        self.assertNotIn(SYNTHETIC_DSN, json.dumps(rep))
        self.assertEqual(fake_sdk_run.flush_calls, [2.0])

        # Also test BLOCKED_BUDGET and NaN sample-rate clamping
        fake_budget = FakeSentrySdk()
        rep_blocked = mod.dispatch_bosluk123_modal_sat(
            mode="verify-disk",
            spent_nano_usd=30_000_000_000,
            json_path=JSON_PATH,
            enable_sentry=True,
            environ={"SENTRY_DSN": SYNTHETIC_DSN, "ALPLAB_SENTRY_TRACES_SAMPLE_RATE": "nan"},
            sentry_sdk_module=fake_budget,
        )
        self.assertEqual(rep_blocked["status"], "BLOCKED_BUDGET")
        self.assertEqual(fake_budget.init_calls[0]["traces_sample_rate"], 1.0)
        self.assertEqual(fake_budget.scope_history[0]["verification.status"], "BLOCKED_BUDGET")

    def test_sentry_sdk_v3_no_start_transaction_and_separate_crons_module(self) -> None:
        mod = _load_runner_module()
        v3_sdk = FakeSentrySdkV3NoStartTransaction()
        separate_crons = _FakeCronsNamespace()
        env = {
            "SENTRY_DSN": SYNTHETIC_DSN,
            "SENTRY_MONITOR_SLUG": "erdos272-v3-cron",
        }
        rep = mod.dispatch_bosluk123_modal_sat(
            mode="verify-disk",
            json_path=JSON_PATH,
            enable_sentry=True,
            environ=env,
            sentry_sdk_module=v3_sdk,
            sentry_crons_module=separate_crons,
        )
        self.assertEqual(rep["status"], "OK")
        self.assertEqual(
            v3_sdk.events_log[0],
            ("span3:enter", "verification.controller", "erdos272.dispatch_bosluk123"),
        )
        self.assertEqual(
            v3_sdk.events_log[-1],
            ("span3:exit:ok", "verification.controller", "erdos272.dispatch_bosluk123"),
        )
        self.assertEqual(
            [c["status"] for c in separate_crons.checkins],
            ["in_progress", "ok"],
        )

    def test_fail_open_resilience_never_breaks_run_or_masks_scientific_error(self) -> None:
        mod = _load_runner_module()
        env = {
            "ALPLAB_ENABLE_SENTRY": "true",
            "SENTRY_DSN": SYNTHETIC_DSN,
            "SENTRY_MONITOR_SLUG": "erdos272-broken",
        }
        # 1. sdk.init raises -> degrades cleanly to sdk_init_failed, scientific run succeeds
        broken_init = BrokenSentrySdk(fail_init=True)
        obs_failed = mod.OptionalSentryObserver.from_runtime(
            enable_sentry=True,
            environ=env,
            sdk_module=broken_init,
        )
        self.assertFalse(obs_failed.active)
        self.assertEqual(obs_failed.reason, "sdk_init_failed")

        # 2. All post-init SDK methods (checkin, set_tag, span enter, tx exit, flush) raise -> scientific run still succeeds!
        broken_runtime = BrokenSentrySdk(fail_init=False)
        rep_ok = mod.dispatch_bosluk123_modal_sat(
            mode="verify-disk",
            json_path=JSON_PATH,
            environ=env,
            sentry_sdk_module=broken_runtime,
        )
        self.assertEqual(rep_ok["status"], "OK")

        # 3. Scientific failure + broken capture_exception/checkin/flush/tx_exit -> ORIGINAL KeyError is still raised!
        with tempfile.TemporaryDirectory() as tmpdir:
            bad_json = pathlib.Path(tmpdir) / "corrupt.json"
            bad_json.write_text(json.dumps({"bosluk_karsi_ornek_tablosu": {}}), encoding="utf-8")
            with self.assertRaises(KeyError):
                mod.dispatch_bosluk123_modal_sat(
                    mode="verify-disk",
                    json_path=bad_json,
                    environ=env,
                    sentry_sdk_module=broken_runtime,
                )

    def test_enabled_with_mock_sdk_captures_and_reraises_failure(self) -> None:
        mod = _load_runner_module()
        fake_sdk = FakeSentrySdk()
        env = {
            "ALPLAB_ENABLE_SENTRY": "true",
            "SENTRY_DSN": SYNTHETIC_DSN,
            "SENTRY_MONITOR_SLUG": "erdos272-bosluk123",
        }
        with tempfile.TemporaryDirectory() as tmpdir:
            bad_json = pathlib.Path(tmpdir) / "corrupt.json"
            bad_json.write_text(json.dumps({"bosluk_karsi_ornek_tablosu": {}}), encoding="utf-8")
            with self.assertRaises(KeyError):
                mod.dispatch_bosluk123_modal_sat(
                    mode="verify-disk",
                    json_path=bad_json,
                    environ=env,
                    sentry_sdk_module=fake_sdk,
                )
        self.assertEqual(len(fake_sdk.captured_exceptions), 1)
        self.assertIsInstance(fake_sdk.captured_exceptions[0], KeyError)
        self.assertEqual(
            [c["status"] for c in fake_sdk.crons.checkins],
            ["in_progress", "error"],
        )
        self.assertEqual(fake_sdk.flush_calls, [2.0])

    def test_cli_entrypoint_default_and_enable_sentry_without_dsn(self) -> None:
        clean_env = {k: v for k, v in os.environ.items() if not k.startswith(("SENTRY_", "ALPLAB_ENABLE_SENTRY"))}
        r_default = subprocess.run(
            [sys.executable, str(RUNNER_PATH), "--mode", "verify-disk"],
            capture_output=True,
            text=True,
            env=clean_env,
            check=True,
        )
        r_flag_nodsn = subprocess.run(
            [sys.executable, str(RUNNER_PATH), "--mode", "verify-disk", "--enable-sentry"],
            capture_output=True,
            text=True,
            env=clean_env,
            check=True,
        )
        d_default = json.loads(r_default.stdout)
        d_flag_nodsn = json.loads(r_flag_nodsn.stdout)
        self.assertEqual(d_default["status"], "OK")
        self.assertEqual(d_default, d_flag_nodsn)


if __name__ == "__main__":
    unittest.main()
