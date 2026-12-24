# Contributing to erdos-kucuk-degerler

Thank you for your interest in contributing! This project is an independent, OSI-licensed (MIT) open-source research repository maintained by Alp Albayrak.

## Developer Certificate of Origin (DCO 1.1)

No CLA is required. Please sign off commits with `git commit -s` confirming you have the right to submit your contribution under the MIT License.

## Development & Verification Workflow

1. Fork the repository and create a topic branch (`git checkout -b feat/my-problem`).
2. Run the local test suite before opening a pull request:
   ```bash
   python3 -m unittest discover -s tests -v
   ```
3. For Lean 4 files, verify with `lean --trust=0` and zero `sorry` placeholders.
4. Never commit secrets, API keys, private credentials, contact details, or local machine paths. `python3 tools/privacy_scan.py` checks the whole tree; CI runs it on every push.
