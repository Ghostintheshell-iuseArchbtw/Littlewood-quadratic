# Genus-zero quadratic Laurent Littlewood — consolidated JNT review package

**Author:** Joesph Daniel Burke III, independent researcher. **Target:** Journal of Number Theory. This is an author-review / independent-verification draft, not a submitted or accepted article.

## Start here

- `manuscript.pdf`, `manuscript.tex`: consolidated standalone journal-format manuscript. The headline theorem is the genus-zero constant-field dichotomy in odd characteristic. It includes the full elementary quartic escape proof, the exact first-kind criterion, rational multiples and field descent, explicit transcendental counterexamples, general product/LCM Frobenius bootstrap and three higher-degree constructions.
- `LEAN_VERIFICATION.md`: A–H independent formalization gates. No Lean proof is claimed.
- `verification/`: original exact identity and witness replay scripts, independent audit source/log from Opus, and new checks for consolidation.
- `provenance/`: October 22 original and V3 unpublished manuscripts; November 16 recovery audit; December notes, prior proof archives and the independent audit ZIP. These are historical snapshots, not competing authoritative statements. The old general all-slope quartic conjecture was false; the common-root exponent differs for reciprocal and direct radicals. V3 did not claim universal finite-field seed existence.
- `SUBMISSION_CHECKLIST.md`: open publication and author-approval items; cover letter draft. `PROVENANCE_AND_PRIORITY.md`: source reconciliation and exact audit scope.

## Rebuild and replay

Install TeX Live (elsarticle, AMS, booktabs, hyperref), Python 3 and SymPy. From this directory:

```sh
pdflatex -interaction=nonstopmode -halt-on-error manuscript.tex
pdflatex -interaction=nonstopmode -halt-on-error manuscript.tex
python verification/check_identities.py
python verification/audit_witnesses.py
python verification/check_consolidation.py
```

The old witness run contains 3,789 certificates and 2,825 direct series checks in nine fields. The independent archive's saved per-field logs total exactly 135,279 coprime pairs in 23 fields, not the approximate 190,000 quoted in the narrative report. Its full census has not been rerun for this consolidation; the saved log is included unchanged. The October census claims are preserved in the original drafts but are not needed as proof premises and were not rerun. The October source texts were recovered from Library; the underlying large October certificate archive was not recovered in this pass. All statements in the manuscript are intended to have written proofs, not to depend on census results.

No submission, public deposit, email, ORCID registration, or formalization has been performed. The author should complete publication and priority checks before submitting.
