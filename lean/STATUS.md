# Lean verification status

The genus-zero dichotomy (`thm:genus`), the reciprocal theorem (`thm:main`), and distinguished quartic escape (`thm:escape`) remain open in Lean. The Lean library contains proved components, including `lem:stabilizer`, the fixed-point count, and the semilinear normalizer step used in characteristic three. The manuscript and Python scripts are outside its imports.

## Reproduce

- Lean 4.24.0, release commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`.
- Mathlib v4.24.0, commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The Lake manifest pins transitive dependencies.
- On a fresh checkout with network access, `lake update` resolves the pinned dependencies and runs Mathlib’s cache hook.

```sh
cd lean
lake update
lake build
lake env lean Audit.lean
```

The build and axiom output are in [BUILD.log](BUILD.log) and [AXIOMS.log](AXIOMS.log). [Audit.lean](Audit.lean) prints the transitive axioms of the public theorems. [MANUSCRIPT_REVIEW.md](../verification/MANUSCRIPT_REVIEW.md) gives the written review and separate numerical replay.

## A–H and mapping to manuscript labels

| Gate | Kernel-checked statements | Outstanding |
|---|---|---|
| A | [Quartic](Littlewood/Quartic.lean) proves `lem:squarefree` over perfect fields, including all finite fields, using the algebraic closure and a cleared derivative identity. [SquareRoot](Littlewood/SquareRoot.lean) recursively constructs the normalized root and proves uniqueness and Frobenius form. [Cartier](Littlewood/Cartier.lean) proves the product and digit-index laws with the inverse Frobenius automorphism. [Sections](Littlewood/Sections.lean) proves `eq:maps`, the distinguished initial columns, (v_{-1}=(0,T_{p-1})), and the initial coefficients (1,2). | The setup used in `thm:escape` is in place. |
| B | [Projective](Littlewood/Projective.lean) proves scaling, finite invariance under injective transitions, `lem:zero` and `lem:mixed` in abstract column form. [Sections](Littlewood/Sections.lean) proves the connection to zero-free series. [Differential](Littlewood/Differential.lean) proves `lem:invertible` and the singular-system case of first-section escape. It uses the equivalent degree contradiction (Δ ∣  V^p ⇒ Δ ∣  V) for squarefree (Δ). | The case of invertible digit matrices uses C–D. |
| C | [Reciprocity](Littlewood/Reciprocity.lean) and [MatrixReciprocity](Littlewood/MatrixReciprocity.lean) prove the in-range coefficient formulas and the exact matrix identity. [FixedPointCount](Littlewood/FixedPointCount.lean) proves the finite incidence count and the rational orbit identity `eq:FP`. [ProjectiveStabilizer](Littlewood/ProjectiveStabilizer.lean) proves `lem:stabilizer`, including the affine kernel and multiplier-image cardinalities, and the shared second geometric fixed point. [ProjectiveBaseChange](Littlewood/ProjectiveBaseChange.lean) transfers that point to a finite matrix subgroup over the base field. [SemilinearProjective](Littlewood/SemilinearProjective.lean) supplies the finite semilinear action, normal kernel, orbit separation for invariant sets, and the second fixed point under the normalizer. | Instantiate these results for the actual digit matrices and initial vectors. Prove that the reachable set from the distinguished first sections is invariant under the reversal, and apply the overlap calculation to obtain `eq:compat` for those columns. |
| D | [Differential](Littlewood/Differential.lean) proves (Dop(T)=0). [Elimination](Littlewood/Elimination.lean) proves `eq:e2`, `eq:e3`, `eq:elim`, `eq:p3first`, `eq:p3resultant` and the ensuing field-parametric contradictions under the displayed low-coefficient or fixed-point conditions. | Derive the (T,V) low coefficients and (E_2=E_3=0) from `eq:rec` and `eq:compat`. Derive the characteristic-three matrices and use the proved semilinear normalizer theorem to obtain the fixed-point condition for the actual digit. The all-invertible proof of `thm:escape` is open. |
| E | [SearchBound](Littlewood/SearchBound.lean) proves a shortest successful word of length at most the number of live states, given existence, and the digit-value bound. [Laurent](Littlewood/Laurent.lean) defines the inverse-variable embedding, polynomial and fractional parts, and degree. [FirstKind](Littlewood/FirstKind.lean) proves the Dickson remainder identity with a polynomial divided difference. [LaurentAmplification](Littlewood/LaurentAmplification.lean) proves the exact error degree in `lem:amp` given the nonzero initial error and radicand data. | The end-to-end bounded escape theorem and BFS test count, the resolvent and generating function, construction and nonrationality of the Laurent radicals, the common-root/equal-center/affine witness proofs, and `thm:main` remain open. |
| F | [LaurentAmplification](Littlewood/LaurentAmplification.lean) gives the exact degree of the fractional error in `lem:multiplier` once its explicit negativity inequality holds. | The denominator-cleared pair theorem `cor:fieldpair`, quantitative descent and square-class reduction are open. I did not find a geometric genus or tame Riemann–Hurwitz theorem for these smooth projective function-field curves in the pinned Mathlib tree. The classification for `thm:genus` needs that development or a direct geometric-genus proof. |
| G | [FirstKind](Littlewood/FirstKind.lean) proves that the specialized divisibility constraints have trivial kernel. | Formalize the full Dickson coordinate basis and first-kind order formula, determinant base change over the parameter ring, transcendental specialization, the return-map bound in `prop:equiv`, and the product bounds in `thm:transcendental`. |
| H | [Laurent](Littlewood/Laurent.lean) and [Amplification](Littlewood/Amplification.lean) prove the residual factorization degree identity and the three Frobenius residual identities. They also prove the rational recurrence iteration and the implication from the common-numerator threshold to two negative error slopes. | Instantiate the residual identity using matching leading coefficients, prove nonsquareness where needed, build the LCM score inequality with actual fractional parts and its converse, and prove all product identities and saving theorems `thm:bootstrap`, `thm:shared`, `thm:commonfactor`, and `thm:commonnumerator`. |

The separate manuscript review records a proof-side simplification in the common-factor case. The numerical threshold itself implies nonsquareness, whereas the degree restriction alone permits squares. This observation leaves the stated hypotheses of the theorem valid.
