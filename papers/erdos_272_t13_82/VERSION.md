# Version of this folder

This folder mirrors version 1.0 of the Zenodo record

> Alp Albayrak, *The value t(13) = 82 in Erdős Problem #272 and families with no common element*,
> 3 December 2026, [doi:10.5281/zenodo.24780738](https://doi.org/10.5281/zenodo.24780738).

`sha256sum -c --ignore-missing SHA256SUMS` checks every file here except this one. Start with `README.md`.

One file of the record is not mirrored: `code/enumeration/struct_max.py`. It is a formatting helper that reads an
intermediate file which is not part of the archive, so it cannot be run from the archive, and this repository's CI
does not accept its use of `pickle`. Nothing in the note depends on it. It will be dropped from the next version of
the record.

## What it replaces

An earlier draft lived in this folder until 3 December 2026 ("On Arithmetic-Progression Intersecting Families:
Chromatic Non-Kernel Star Bounds, Strong Kernel Extremality, and t(13) = 82"). It is withdrawn and remains only in
the git history. It was replaced after an audit, for these reasons:

- Its upper bound for N = 13 rested on one program and one summary log line. Version 1.0 uses two separately written
  programs, per-root logs on two architectures, and a search mode that does not use Yang's Theorem 1.4.
- It described an N = 12 run as "reproduced on a second host". That run used a program from the same code family and
  its log was not released, so it was not an independent reproduction. The claim is gone.
- Its bound on the number of members through one element was a computation for N ≤ 14. Version 1.0 proves the bound
  for every N (Section 6).
- It did not cite the results of Li Xiang (N ≥ 19227), Peihan Wu and Kohlmeyer–Kruer, which appeared in the meantime.

Version 1.0 states what was verified and what was not; see "Scope of verification" in the note.
