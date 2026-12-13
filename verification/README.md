# Supplementary exact-arithmetic verification

These tests are independent of the general mathematical proofs and Lean kernel checks. Run from the repository root with Python 3, SymPy and NumPy. The release regression ran with Python 3.13.5, NumPy 2.3.5 and SymPy 1.14.0; `requirements.txt` pins the Python libraries.

```sh
python -m pip install -r verification/requirements.txt
export PYTHONDONTWRITEBYTECODE=1
python verification/check_identities.py
python verification/audit_witnesses.py
python verification/check_consolidation.py
python verification/check_search_wrapper.py
python verification/independent/checks.py 3 5 7 9 11 13 17 19 23 25 27 29 31 37 41 43 47 49 81 121 125 169 243
for f in sym.py extra.py laurent.py nonrecip.py corollary.py; do
  python "verification/independent/$f" || exit 1
done
```

The full independent census is substantially longer than the nine-field consolidated regression. The independent field toolkit and original per-field audit log are retained under `independent/`; `check_consolidation.py` reads that log to verify its totals. The additional wrapper test is a Python transcription of the Lean queue semantics, not a compiled Lean run.

## Reference evidence

- `logs/consolidated_reference.txt`: 3,789 certificates, 2,825 direct series checks, 41 determinant/specialization checks, 48 higher-degree checks.
- `independent/independent_audit_log.txt`: 135,279 coprime parameter pairs across 23 fields.
- `logs/independent_full_reference.txt`: supplied full independent replay record.
- `logs/local_census_replay.txt`: fresh pre-release replay of 19 fields, 19,365 pairs.
- `logs/release_replay.txt`: successful fresh consolidated and search-wrapper regression during release preparation.
- `SOURCE_AUDIT.md`: static source and archive audit of the earlier supplied package, including the additional 3,789-pair wrapper regression and its scope limits.

The formal proofs do not rely on these finite computations. Historical drafts and redundant replay transcripts are omitted from the release; no proof dependency uses them.
