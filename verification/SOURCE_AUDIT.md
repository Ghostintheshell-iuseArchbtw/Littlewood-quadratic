# Audit of the supplied pre-release source archive

This report describes the original supplied archive before release cleanup; its file count, manuscript page count, and packaging findings refer to that earlier snapshot. The release preserves the Lean proof sources and updates documentation.

# Independent local archive inspection

**Archive:** `finallittlewoodlaurentquadratic.7z`  
**SHA-256:** `3b32aeb2e749e1b94f4b06719fc7a991599868d6a7fc4f302b6f0c9442e250e5`  
**Manuscript:** *The Littlewood property for genus-zero quadratic Laurent series in odd characteristic*, Joesph Daniel Burke III.

## Verdict

The supplied archive passed the local extraction, integrity, dependency-pin, source-inventory, audit-log consistency, statement-crosswalk and fresh mathematical regression checks described below. The 459 audited public theorem declarations cover the intended algebraic formalization, with the explicitly stated classical geometric genus interface. This is a local source inspection and computational replay, not a new Lean kernel execution: Lean, Lake and Elan are not installed in the audit container. The supplied build and axiom logs are consistent with the previously confirmed CI runs. Three corrected source files were also matched against their previously observed Git blob hashes. No original archive files were modified.

## Integrity and configuration

- Extracted all 112 regular files, totaling 1,419,437 bytes; 67 Littlewood modules, 69 Lean files including the aggregate import and audit, and 10,373 lines in the 67 module sources.
- All 29 entries of the historical SHA256SUMS manifest passed. All five embedded provenance ZIPs passed their internal integrity tests.
- The manuscript PDF contains 26 pages; the LaTeX source contains 18 labeled theorem, lemma, proposition and corollary statements. All 18 have crosswalk entries, and every principal declaration named in the crosswalk appears in the audit.
- The archive contains no .olean or .ilean files and no .lake directory.
- Compared the Lake manifest against the earlier archive: the JSON formatting changed, but the parsed objects are identical, including all nine package revisions. Lean is pinned to v4.24.0 and Mathlib to `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.
- The complete import graph reaches all 67 project modules from Audit.lean; there are no missing local imports or cycles. The only non-project import appearing in those module sources is Mathlib.
- Exact Git blob matches to earlier corrected versions: EscapeIndexCorrect.lean `2fc561cb5dbbbcac409aa6fc927a8f8cb1a102f6`; WitnessEquivalence.lean `038099a874592008302df39f6477f6e34c65ba07`; ParameterFieldEscape.lean `e2772038914b64663e29f5833523121130ddee0f`. This is not a bytewise comparison of the entire archive with a GitHub checkout.

## Source and axiom audit

The comment-stripped lexical scan of every Littlewood module found 460 explicit theorem declarations, 114 definitions, three structures, three abbreviations and one instance. All 459 public theorem names are represented by the 459 unique `#print axioms` commands. The sole private theorem, `atInfinity_regular`, supports `ratFuncAtInfinity` and its downstream results; it is not separately named in Audit.lean. This inventory is a source-level scan rather than Lean's elaborated environment census.

The 459 saved axiom records match the 459 audit commands exactly, in order. Their axiom counts are: `propext` 458, `Classical.choice` 441, `Quot.sound` 455. `Littlewood.runWord_none` has no axiom dependencies. No unexpected axiom appears in the report. No `sorry`, `admit`, `sorryAx`, `axiom`, `unsafe`, `opaque`, `extern`, `implemented_by` or `native_decide` token was found in the comment-stripped project module sources. The two `set_option maxHeartbeats` uses merely increase elaboration resources.

`BUILD.log` reports `Build completed successfully (7419 jobs).` It is a one-line summary in this supplied archive, not the complete raw local build transcript. The existing status and formalization files also identify the successful CI source checkpoint and its immutable commit.

## Mathematical scope

The source and manuscript crosswalk support the following:

1. Quartic escape: the main coefficient-vanishing proof covers all finite fields of odd characteristic. The singular and invertible branches are handled separately; the latter uses the reconstructed common second fixed point, followed by elimination in characteristic three or at least five.
2. The certified search proves soundness, completeness, a finite fuel bound, a first-hit invariant and a transition-count bound. The final wrapper returns an actual coefficient index n, with 2 <= n < p^(q+1), a zero coefficient, and at most pq outgoing transition tests. The parameter-field theorem restricts the calculation to the exact generated field and transports the zero coefficient back to the ambient field. Initial-column and matrix construction are not charged in the counter. The generic algorithm takes computable tables, while its abstract field instantiation is noncomputable. This is not a verified wall-clock complexity or executable finite-field binary claim.
3. Reciprocal reconstruction: the Dickson polynomial and resolvent identities turn a zero coefficient into a positive witness. Coprime, common-root, equal-center and affine-transport cases supply the arbitrary-center theorem. Exact Frobenius identities then yield the product exponent -QL-2.
4. First-kind criterion: the arbitrary odd-characteristic equivalence between the radical and reciprocal Littlewood properties and a positive witness is explicit; no finiteness restriction appears in that theorem. The determinant specialization gives the two uniform lower bounds for transcendental parameters.
5. Rational multiples and finite descent: the field-pair theorem constructs the actual denominator-cleared sequence and exact power saving. The finite-descent proof chooses `Fintype.card K` for a finite intermediate field, though its exported existential statement only explicitly asserts 1 < q. The proof witness is the intended cardinality.
6. Higher-degree constructions: residual-degree identities, the doubled-score bootstrap, and the shared-square, common-factor and common-numerator product formulas are represented. The formal common-multiple formulation allows the LCM choice; certain equivalent norm-power rewritings are elementary consequences rather than separately audited declarations.
7. Geometric genus: `genus_zero_constant_field_dichotomy` takes `hRH : TameQuadraticGenusFormula geometricGenus` as an explicit premise. The development proves square-class reduction, equality of generated fields, even degree, square leading coefficient and the consequences of the tame genus formula. It does not formalize actual smooth projective curves or Riemann–Hurwitz. This is a genuine scope distinction, not a hidden axiom. The central finite-field approximation and escape theorems have no such premise.

All module sources were included in the static scan, and the major theorem interfaces and selected proof chains were inspected. This audit is not a line-by-line independent reconstruction of all 10,373 lines or a substitute for a new kernel run.

## Fresh local numerical replay

The supplied three consolidated Python scripts passed using the local Python environment:

- All reciprocal, recurrence, determinant, elimination and characteristic-three symbolic identities passed.
- All 3,789 certificates across nine finite fields succeeded; 2,825 also passed the independent direct series recurrence.
- 36 nonzero specialized Dickson determinants, five generic-matrix specialization checks, and 48 higher-degree residual and leading-term checks passed.

The separate independent implementation was freshly replayed in 19 of the archived 23 fields, from q=3 through q=81. All 19,365 coprime pairs succeeded, and each complete result record matched the supplied archive after stripping the elapsed-time suffix. The remaining four larger fields (121, 125, 169, 243) were not rerun in this turn. The saved 23-field replay covers 135,279 pairs in total.

An additional local Python transcription of the Lean queue, fixed-fuel, first-hit and index-recovery semantics tested all 3,789 pairs, including 50 proper parameter-subfield cases. Every return respected the reduced-field index bound and outgoing-transition count, and unnormalized Cartier replay certified the first-hit coefficient. Direct recurrence checked 2,825 indices. There were 457 immediate first-section successes and 68,562 duplicate dequeues, exercising the distinction between queue entries and expanded states. The maximum observed outgoing-transition count was 343 and maximum digit-word length was six. These are regression tests, not proof premises or actual runs of compiled Lean code.

## Release preparation

The release excludes superseded drafts, internal submission materials, duplicated historical ZIP archives and generated build caches. The manuscript now contains the explicit Lean verification disclosure and General Fiber Calculus interpretation. All 69 Lean source files and the pinned toolchain, Lake manifest, and Lake configuration were preserved byte-for-byte from the supplied archive. A new checksum manifest covers the distributed files.

The release preparation also repeated the consolidated symbolic, witness, and higher-degree checks and the Python search-wrapper replay. See `logs/release_replay.txt`. The release was not independently rebuilt in Lean in the local packaging environment; the successful CI checkpoint remains the recorded kernel-verification evidence. A fresh regression build on the release commit is recommended before tagging.

The ordinary Laurent-series result, rather than the real or mixed Littlewood conjectures, is the scope of the work. The manuscript does not assert absolute historical priority over earlier approximation and transference literature.
