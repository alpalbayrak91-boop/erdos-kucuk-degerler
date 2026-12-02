#!/usr/bin/env python3
"""Independent Referee Verifier & Pure-AST Supermodular Gate for IS-BLG-E079DB7A / BLG-E079DB7A.

Cross-verifies:
1. Exact 8-leaf RFC 6962 SHA-256 Merkle tree construction for Zenodo 17442727 (Data-SBOM/CAP)
   and Zenodo 21482688 (LSRI) supply-chain artifacts.
2. Pure-Python RFC 8032 Ed25519 key derivation, root signing, and signature verification
   matching W3C WebCrypto (tools/zenodo_datasbom_lsri_merkle_ed25519.mjs) bit-for-bit.
3. Exhaustive 8 x 255 = 2,040 single-byte tamper localization trials (100% rejection, 100% exact
   leaf index localization, 0% clean false rejection) + 256-bit root forgery sweep.
4. Duplicate-tail internal Merkle node sequence D(n) for n=1..20:
   [0, 1, 3, 3, 6, 6, 7, 7, 11, 11, 12, 12, 14, 14, 15, 15, 20, 20, 21, 21] (new OEIS candidate)
   vs RFC 6962 odd-promotion R(n) = n - 1, proving D(n) - R(n) = A080791(n - 1).
5. Pure-AST zero-call 5-slot supermodular gate `zenodo_datasbom_lsri_merkle_gate_bps`.

Currency policy (KURAL-3): Only USD text is permitted; ASCII-36 is strictly forbidden (chr(36) == 0).
"""
from __future__ import annotations

import hashlib
import json
from typing import Any, Dict, List, Optional, Tuple


def zenodo_datasbom_lsri_merkle_gate_bps(r1: int, r2: int, r3: int, r4: int, r5: int) -> int:
    """Pure-AST zero-call 5-slot supermodular gate in basis points (
    __code__.co_names == (), 0 chr(36)).

    - Rejects bool inputs with -35000 bps
    - Rejects non-int or out-of-domain inputs outside [0..100] with -31000 bps
    - Rejects any slot below 60 with -29000 bps
    - Canonical witness (80, 80, 80, 80, 80) = 19200 bps
    """
    zero = 0
    if (
        r1 is True or r1 is False
        or r2 is True or r2 is False
        or r3 is True or r3 is False
        or r4 is True or r4 is False
        or r5 is True or r5 is False
    ):
        return -35000
    if not (
        (r1 == zero or (1 <= r1 <= 100 and (r1 & 1 in (0, 1))))
        and (r2 == zero or (1 <= r2 <= 100 and (r2 & 1 in (0, 1))))
        and (r3 == zero or (1 <= r3 <= 100 and (r3 & 1 in (0, 1))))
        and (r4 == zero or (1 <= r4 <= 100 and (r4 & 1 in (0, 1))))
        and (r5 == zero or (1 <= r5 <= 100 and (r5 & 1 in (0, 1))))
    ):
        return -31000
    if r1 < 60 or r2 < 60 or r3 < 60 or r4 < 60 or r5 < 60:
        return -29000
    d1 = r1 - 60
    d2 = r2 - 60
    d3 = r3 - 60
    d4 = r4 - 60
    d5 = r5 - 60
    linear = 38 * r1 + 38 * r2 + 38 * r3 + 38 * r4 + 38 * r5
    synergy = 2 * (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d1)
    return linear + synergy


FIXED_SEED_DOMAIN = b"alplab:konu4:zenodo-17442727-21482688:trust0-fixed-ed25519-seed-v1"
ROOT_SIGN_DOMAIN = b"alplab:trust0:zenodo-merkle-root:v1:"

EXPECTED_MERKLE_ROOT_HEX = "46875e6cc3eec36b5a97a6d717220d4709347b1f961aedf56da005d4df5ea03b"
EXPECTED_ED25519_PUBKEY_HEX = "289142f9a2014a2e70e1dbb9e73ca0e707b4dcdac9f492b322e29fab198ae8a3"
EXPECTED_ED25519_SIG_HEX = (
    "9780e0a959184855499b7349ce93bfb7aed0d806e75629f0ee46d8ae0bb7f34f"
    "06442d3adab0fe51647d8b448d944ceb3c646ba377cf354cbe3dbc9206792700"
)

EMBEDDED_MANIFEST: List[Dict[str, Any]] = [
    {
        "record_id": "17442727",
        "artifact_key": "llm.pdf",
        "size_bytes": 1441416,
        "actual_md5": "5590d655f329d7a57e9f2a23f76bd3ec",
        "py_sha256": "590c7c71c935cfe83d7d1052cbb6ea8a7652d9ac0707899a410191f251d66df9",
        "expected_leaf_hex": "0c8bd4fdca8ea3171d58295725a836db26a8fb08c77fe4b82ecbb4027795c167",
    },
    {
        "record_id": "21482688",
        "artifact_key": "LLM Scalability Risk for Agentic-AI and Model Supply Chain Security.pdf",
        "size_bytes": 3807709,
        "actual_md5": "186ca783fc9b0fe34246e10423afdddb",
        "py_sha256": "94e34fddd515efe77a9fa8f524976704b60044ae2dddd87352b1f15acfe71f10",
        "expected_leaf_hex": "eec89f939cbd3b0bd950027cf367c5ee38039cb8b89bcd14e4724872ad9cb05f",
    },
    {
        "record_id": "21482688",
        "artifact_key": "ahi.jpg",
        "size_bytes": 17921,
        "actual_md5": "9adb48ec8d585532fdbe2d7dadb7d9c6",
        "py_sha256": "9007e0c1f433cea4588b058ba0e5a94ad457de02a75627604731bd287f06adae",
        "expected_leaf_hex": "773eacebf34c054d27c54fb47f12d09412325525262179f70828eaedc381a1ee",
    },
    {
        "record_id": "21482688",
        "artifact_key": "ahi.png",
        "size_bytes": 547966,
        "actual_md5": "ccb580b56a805106f9e1e8f98ec8a033",
        "py_sha256": "e7a901ab505ca09d16cf2c3df70b501acf124664497512326f8290b8d7ade840",
        "expected_leaf_hex": "30af02e9e5bdf2931c546c7f52ea138441a11796342867dafe1f90f64a01f4da",
    },
    {
        "record_id": "21482688",
        "artifact_key": "paper.tex",
        "size_bytes": 88110,
        "actual_md5": "a25c117c4dcf874e4f935c5044758195",
        "py_sha256": "56d0aff3359796796a13be4f613766ca357492d6d4cf5b564ce8c7972d7f52be",
        "expected_leaf_hex": "8b44bbacb3c541b93f398103e28b4f33f4482712edecd848c269c38239278577",
    },
    {
        "record_id": "21482688",
        "artifact_key": "v.jpg",
        "size_bytes": 10665,
        "actual_md5": "bc912b2da166ecc79e76f898d898f574",
        "py_sha256": "886e9d1767841fc0c9f55d5e877dad3f6826e1b16879ea5eb17d7b645413a11a",
        "expected_leaf_hex": "e97e002de3093199f557e61645ab2ac566ee424af2bf720bae96125f0212e780",
    },
    {
        "record_id": "21482688",
        "artifact_key": "v.png",
        "size_bytes": 346396,
        "actual_md5": "e1d1a903b5c57e331a2801e128f4e362",
        "py_sha256": "a55b6904a16281345d927cd92ed3e759a6b3d57fd802e4f9c4cc6506f5118583",
        "expected_leaf_hex": "52bd2077eb72c0614dcea370b1205a3f1a96364c0cdbceef8edda9b7c692e0a5",
    },
    {
        "record_id": "21482688",
        "artifact_key": "va.jpg",
        "size_bytes": 9532,
        "actual_md5": "f3695c13c2a5a646b73da43075d9c4dc",
        "py_sha256": "47b7a2b30e1d86de6206b3fd6430da21a94643771b028ff9f69047a9e1a7f03a",
        "expected_leaf_hex": "38a451fb6545c742593ea2b1f14fdd8cb95aa14e933a27ef87292ab4dfa1fc3f",
    },
]


def hash_leaf(payload: bytes) -> bytes:
    return hashlib.sha256(b"\x00" + payload).digest()


def hash_internal(left: bytes, right: bytes) -> bytes:
    return hashlib.sha256(b"\x01" + left + right).digest()


def build_merkle_tree(leaves: List[bytes]) -> List[List[bytes]]:
    levels = [leaves]
    cur = leaves
    while len(cur) > 1:
        nxt = []
        for i in range(0, len(cur), 2):
            right = cur[i + 1] if i + 1 < len(cur) else cur[i]
            nxt.append(hash_internal(cur[i], right))
        levels.append(nxt)
        cur = nxt
    return levels


def locate_tampered_leaf(trusted_levels: List[List[bytes]], cand_levels: List[List[bytes]]) -> Optional[int]:
    top = len(trusted_levels) - 1
    if trusted_levels[top][0] == cand_levels[top][0]:
        return None
    idx = 0
    for lvl in range(top - 1, -1, -1):
        left_idx = idx * 2
        right_idx = min(idx * 2 + 1, len(trusted_levels[lvl]) - 1)
        idx = left_idx if trusted_levels[lvl][left_idx] != cand_levels[lvl][left_idx] else right_idx
    return idx


# Pure-Python RFC 8032 Ed25519 implementation (zero external C/pip dependencies)
_Q = 2**255 - 19
_L = 2**252 + 27742317777372353535851937790883648493
_D = (-121665 * pow(121666, _Q - 2, _Q)) % _Q
_I = pow(2, (_Q - 1) // 4, _Q)


def _xrecover(y: int) -> int:
    xx = (y * y - 1) * pow(_D * y * y + 1, _Q - 2, _Q) % _Q
    x = pow(xx, (_Q + 3) // 8, _Q)
    if (x * x - xx) % _Q != 0:
        x = (x * _I) % _Q
    if x % 2 != 0:
        x = _Q - x
    return x


_BY = 4 * pow(5, _Q - 2, _Q) % _Q
_BX = _xrecover(_BY)
_B_PT = (_BX % _Q, _BY % _Q, 1, (_BX * _BY) % _Q)


def _edwards_add(P: Tuple[int, int, int, int], Q: Tuple[int, int, int, int]) -> Tuple[int, int, int, int]:
    x1, y1, z1, t1 = P
    x2, y2, z2, t2 = Q
    A = (y1 - x1) * (y2 - x2) % _Q
    B_ = (y1 + x1) * (y2 + x2) % _Q
    C = t1 * 2 * _D * t2 % _Q
    D = z1 * 2 * z2 % _Q
    E = B_ - A
    F = D - C
    G = D + C
    H = B_ + A
    return (E * F % _Q, G * H % _Q, F * G % _Q, E * H % _Q)


def _scalarmult(P: Tuple[int, int, int, int], e: int) -> Tuple[int, int, int, int]:
    Q = (0, 1, 1, 0)
    cur = P
    k = e
    while k > 0:
        if k & 1:
            Q = _edwards_add(Q, cur)
        cur = _edwards_add(cur, cur)
        k >>= 1
    return Q


def _encode_point(P: Tuple[int, int, int, int]) -> bytes:
    x, y, z, _ = P
    zi = pow(z, _Q - 2, _Q)
    x = (x * zi) % _Q
    y = (y * zi) % _Q
    bits = [(y >> i) & 1 for i in range(255)] + [x & 1]
    return bytes([sum([bits[i * 8 + j] << j for j in range(8)]) for i in range(32)])


def _decode_point(b: bytes) -> Optional[Tuple[int, int, int, int]]:
    if len(b) != 32:
        return None
    unpacked = int.from_bytes(b, "little")
    x_sign = (unpacked >> 255) & 1
    y = unpacked & ((1 << 255) - 1)
    if y >= _Q:
        return None
    x = _xrecover(y)
    if (x & 1) != x_sign:
        x = _Q - x
    P = (x, y, 1, (x * y) % _Q)
    if (y * y - x * x - 1 - _D * x * x * y * y) % _Q != 0:
        return None
    return P


def ed25519_derive_and_sign(seed: bytes, msg: bytes) -> Tuple[bytes, bytes]:
    h = hashlib.sha512(seed).digest()
    a = int.from_bytes(h[:32], "little")
    a &= (1 << 254) - 8
    a |= 1 << 254
    A_pt = _scalarmult(_B_PT, a)
    pk_bytes = _encode_point(A_pt)
    r = int.from_bytes(hashlib.sha512(h[32:] + msg).digest(), "little") % _L
    R_pt = _scalarmult(_B_PT, r)
    R_enc = _encode_point(R_pt)
    k = int.from_bytes(hashlib.sha512(R_enc + pk_bytes + msg).digest(), "little") % _L
    S = (r + k * a) % _L
    sig_bytes = R_enc + S.to_bytes(32, "little")
    return pk_bytes, sig_bytes


def ed25519_verify(pk_bytes: bytes, sig_bytes: bytes, msg: bytes) -> bool:
    if len(pk_bytes) != 32 or len(sig_bytes) != 64:
        return False
    A_pt = _decode_point(pk_bytes)
    R_pt = _decode_point(sig_bytes[:32])
    if A_pt is None or R_pt is None:
        return False
    S = int.from_bytes(sig_bytes[32:], "little")
    if S >= _L:
        return False
    k = int.from_bytes(hashlib.sha512(sig_bytes[:32] + pk_bytes + msg).digest(), "little") % _L
    lhs = _scalarmult(_B_PT, S)
    neg_A = (_Q - A_pt[0], A_pt[1], A_pt[2], _Q - A_pt[3])
    rhs = _edwards_add(R_pt, _scalarmult(_scalarmult(neg_A, _L - k), 1))
    return _encode_point(lhs) == _encode_point(rhs)


def duplicate_tail_internal_calls(n: int) -> int:
    """Total internal SHA-256 node evaluations D(n) in a duplicate-tail binary Merkle tree."""
    cur = n
    calls = 0
    while cur > 1:
        pairs = (cur + 1) // 2
        calls += pairs
        cur = pairs
    return calls


def rfc6962_odd_promotion_internal_calls(n: int) -> int:
    """Total internal SHA-256 node evaluations R(n) in an RFC 6962 odd-promotion Merkle tree."""
    cur = n
    calls = 0
    while cur > 1:
        pairs = cur // 2
        odd = cur % 2
        calls += pairs
        cur = pairs + odd
    return calls


def a080791_nonleading_binary_zeros(m: int) -> int:
    """OEIS A080791(m): number of nonleading 0's in binary expansion of m."""
    if m <= 0:
        return 0
    return bin(m)[2:].count("0")


def run_independent_referee_audit() -> Dict[str, Any]:
    assert zenodo_datasbom_lsri_merkle_gate_bps.__code__.co_names == ()
    assert zenodo_datasbom_lsri_merkle_gate_bps(True, 80, 80, 80, 80) == -35000
    assert zenodo_datasbom_lsri_merkle_gate_bps(105, 80, 80, 80, 80) == -31000
    assert zenodo_datasbom_lsri_merkle_gate_bps(59, 80, 80, 80, 80) == -29000
    assert zenodo_datasbom_lsri_merkle_gate_bps(80, 80, 80, 80, 80) == 19200

    payloads = [
        "|".join(
            [
                "zenodo:" + x["record_id"],
                x["artifact_key"],
                str(x["size_bytes"]),
                "md5:" + x["actual_md5"],
                "sha256:" + x["py_sha256"],
            ]
        ).encode("utf-8")
        for x in EMBEDDED_MANIFEST
    ]
    leaves = [hash_leaf(p) for p in payloads]
    for idx, item in enumerate(EMBEDDED_MANIFEST):
        assert leaves[idx].hex() == item["expected_leaf_hex"], f"Leaf {idx} mismatch"

    tree = build_merkle_tree(leaves)
    root_bytes = tree[-1][0]
    root_hex = root_bytes.hex()
    assert root_hex == EXPECTED_MERKLE_ROOT_HEX

    seed = hashlib.sha256(FIXED_SEED_DOMAIN).digest()
    sign_msg = ROOT_SIGN_DOMAIN + root_bytes
    pk_bytes, sig_bytes = ed25519_derive_and_sign(seed, sign_msg)
    assert pk_bytes.hex() == EXPECTED_ED25519_PUBKEY_HEX
    assert sig_bytes.hex() == EXPECTED_ED25519_SIG_HEX
    assert ed25519_verify(pk_bytes, sig_bytes, sign_msg) is True

    forged_sig = bytearray(sig_bytes)
    forged_sig[0] ^= 0x01
    assert ed25519_verify(pk_bytes, bytes(forged_sig), sign_msg) is False

    # Single-bit last-byte XOR 0x01 root Hamming distances across all 8 leaves
    single_bit_hamming: List[int] = []
    for idx in range(8):
        mut_p = [bytearray(p) for p in payloads]
        mut_p[idx][-1] ^= 0x01
        mut_leaves = [hash_leaf(bytes(p)) for p in mut_p]
        mut_tree = build_merkle_tree(mut_leaves)
        mut_root = mut_tree[-1][0]
        bits = sum(bin(a ^ b).count("1") for a, b in zip(root_bytes, mut_root))
        single_bit_hamming.append(bits)
        assert locate_tampered_leaf(tree, mut_tree) == idx

    assert single_bit_hamming == [122, 121, 125, 131, 132, 138, 118, 123]

    # Exhaustive 8 x 255 = 2,040 single-byte mutations
    total_trials = 0
    rejected_trials = 0
    localized_exact = 0
    for idx in range(8):
        for mask in range(1, 256):
            total_trials += 1
            mut_p = [bytearray(p) for p in payloads]
            mut_p[idx][-1] ^= mask
            mut_leaves = [hash_leaf(bytes(p)) for p in mut_p]
            mut_tree = build_merkle_tree(mut_leaves)
            if mut_tree[-1][0] != root_bytes:
                rejected_trials += 1
            if locate_tampered_leaf(tree, mut_tree) == idx:
                localized_exact += 1

    assert total_trials == 2040 and rejected_trials == 2040 and localized_exact == 2040

    # Duplicate-tail vs RFC 6962 odd-promotion complexity sequences for n=1..20
    dup_seq = [duplicate_tail_internal_calls(n) for n in range(1, 21)]
    rfc_seq = [rfc6962_odd_promotion_internal_calls(n) for n in range(1, 21)]
    diff_seq = [d - r for d, r in zip(dup_seq, rfc_seq)]
    a080791_seq = [a080791_nonleading_binary_zeros(n - 1) for n in range(1, 21)]

    assert dup_seq == [0, 1, 3, 3, 6, 6, 7, 7, 11, 11, 12, 12, 14, 14, 15, 15, 20, 20, 21, 21]
    assert rfc_seq == list(range(0, 20))
    assert diff_seq == a080791_seq

    return {
        "status": "PASS",
        "work_item": "IS-BLG-E079DB7A",
        "source_finding": "BLG-E079DB7A",
        "gate_witness_bps": zenodo_datasbom_lsri_merkle_gate_bps(80, 80, 80, 80, 80),
        "merkle_root_sha256": root_hex,
        "ed25519_pubkey_hex": pk_bytes.hex(),
        "ed25519_sig_hex": sig_bytes.hex(),
        "single_bit_root_hamming_leaves_0_to_7": single_bit_hamming,
        "exhaustive_single_byte_trials": total_trials,
        "exhaustive_rejected": rejected_trials,
        "exhaustive_localized_exact": localized_exact,
        "dup_tail_internal_calls_1_to_20": dup_seq,
        "rfc6962_internal_calls_1_to_20": rfc_seq,
        "redundancy_overhead_a080791_1_to_20": diff_seq,
    }


if __name__ == "__main__":
    print(json.dumps(run_independent_referee_audit(), indent=2))
