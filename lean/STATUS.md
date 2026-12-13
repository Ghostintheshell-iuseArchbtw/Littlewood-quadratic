# Lean verification status

**Verified source checkpoint:** `fa2f953ca57920540154ae5f879e892b93375ae2`, branch `chatgpt-proof-completion`.
[CI run 49120437211](https://github.com/Ghostintheshell-iuseArchbtw/Littlewood-quadratic/actions/runs/49120437211), job 151100276028, completed successfully.

- Lean 4.24.0 (commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`); Mathlib v4.24.0 (commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`).
- Lake build: 7,419 jobs, successful; 459 unique audited declarations (118 more than the original 341).
- The audit source and output contain exactly the same 459 declaration names. Only `propext`, `Classical.choice`, and `Quot.sound` occur in the transitive axiom report. No `sorryAx` was reported.
- The reciprocal theorem, distinguished quartic escape, exact parameter-field bound, first-kind equivalence, transcendental counterexamples and higher-degree algebraic constructions have kernel-checked statements. The geometric genus-zero interface explicitly assumes the tame quadratic genus formula; this is a theorem argument, not a declared Lean axiom.

## Reproduce

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

Install the pinned Lean toolchain via Elan; preserve the committed Lake manifest. The [workflow](../.github/workflows/lean-proof-verification.yml) runs the build and audit and checks for `sorryAx` or errors. [BUILD.log](BUILD.log) and [AXIOMS.log](AXIOMS.log) preserve the successful build summary and the complete saved audit from the supplied archive. The earlier complete CI run is linked above.

To save a fresh transcript without altering the archived evidence, run in `lean/`:

```sh
set -o pipefail
logs=$(mktemp -d)
lean --version | tee "$logs/toolchain.log"
lake --version | tee -a "$logs/toolchain.log"
lake build 2>&1 | tee "$logs/BUILD.log"
lake env lean Audit.lean 2>&1 | tee "$logs/AXIOMS.log"
python ../verification/verify_axioms.py "$logs/AXIOMS.log"
printf 'Verification logs: %s\n' "$logs"
```

## Gates A–H

| Gate | Verified core and assembly | Scope |
|---|---|---|
| A | Quartic, SquareRoot, Cartier, Sections | Squarefree criterion, normalized inverse root, Cartier and initial columns. |
| B | Projective, Sections, Differential | Trapped slopes, mixed ranks, existence of an invertible digit. |
| C | Reciprocity, MatrixReciprocity, DigitReversal, InvariantOrbit, Overlap, FixedPointCount, ProjectiveStabilizer, ProjectiveBaseChange, SemilinearProjective, Compatibility | Exact semilinear identities, stabilizer argument and compatibility. |
| D | Elimination, CharacteristicThree, CoefficientRecurrence, LargeCharacteristic, Escape | Field-parametric escape in odd characteristic, including characteristic three. |
| E | BoundedEscape, SearchBound, ExecutableSearch, SearchCompleteness, QuarticSearch, EscapeIndex, EscapeIndexCorrect, ParameterFieldEscape, ReciprocalWitness, ReciprocalSpecialCases, ReciprocalAffine, ReciprocalTheorem | Exact coefficient bound, certified search and parameter descent; Laurent witness and reciprocal power saving. |
| F | LaurentAmplification, FieldPair, QuadraticFieldPair, GenusClassification, FiniteDescent, FieldPairDescent, GenusPositive, GenusQuadraticModel | Rational multiples, quadratic-element representation and finite-field descent; geometric interface conditional on classical formula. |
| G | FirstKindConverse, DicksonConstraints, DicksonMatrix, DeterminantSpecialization, TranscendentalWitness, ConstantFieldDichotomy, WitnessEquivalence | First-kind criterion in arbitrary odd characteristic, determinant specialization and uniform lower bounds. |
| H | Amplification, HigherDegreeBootstrap, BootstrapIteration, CommonNumerator, HigherDegreeFamilies, GeneralRadical, HigherDegreeConvergence | Exact residual and product identities, bootstrap seed criterion and higher-degree sufficient conditions. |

The formal statement crosswalk and limitations are recorded in [FORMALIZATION.md](../FORMALIZATION.md). See [CLASSICAL_DEPENDENCIES.md](CLASSICAL_DEPENDENCIES.md) for the geometric premise. The release manuscript now states the formalization scope explicitly. No Lean proof source was altered in release preparation.
