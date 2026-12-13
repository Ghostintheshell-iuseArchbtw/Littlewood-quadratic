# Formalization record and manuscript crosswalk

Verified source: [`fa2f953ca57920540154ae5f879e892b93375ae2`](https://github.com/Ghostintheshell-iuseArchbtw/Littlewood-quadratic/tree/fa2f953ca57920540154ae5f879e892b93375ae2).
CI: [49120437211](https://github.com/Ghostintheshell-iuseArchbtw/Littlewood-quadratic/actions/runs/49120437211), successful. 459 distinct audited declarations, 7,419 successful build jobs, no unexpected axioms. Baseline: 341 audited declarations. The algebraic development adds 118 audited declarations.

## Statement correspondence

The following maps the labeled assertions in the manuscript to principal Lean declarations in the namespace Littlewood. Supporting lemmas are included in the imports and full audit. Equivalent algebraic rewritings and explicitly identified hypotheses are not represented as literal transcription.

| Manuscript label | Principal Lean declarations | Scope / representation |
|---|---|---|
| thm:genus | `genus_zero_constant_field_dichotomy`, `genus_zero_quadratic_pair_power_saving`, `explicit_transcendental_counterexample` | Modeled geometric genus, explicit tame genus formula premise; positive power saving and negative lower bounds. |
| thm:main | `reciprocal_quadratic_power_saving`, `polynomialNorm_power_saving_conversion`, `power_saving_implies_littlewood`, `littlewood_infimum_zero` | Finite fields, arbitrary centers and nonzero parameters, normalized Laurent roots. |
| thm:escape | `distinguished_quartic_bounded_escape`, `quarticEscapeIndex_correct`, `quarticEscapeIndex_subfield`, `distinguished_quartic_parameter_field_bound` | Coefficient index bound and transition count; generated parameter field refinement. |
| lem:squarefree | `quartic_squarefree_iff` | Perfect fields, including finite fields. |
| lem:zero | `zero_not_trapped` | Abstract column formulation of digit transitions. |
| lem:mixed | `no_mixed_rank_invariant` | Finite invariant slope-set formulation. |
| lem:invertible | `at_least_one_invertible_digit` | Squarefree quartic digit system. |
| lem:stabilizer | `projective_stabilizer_cyclic` | Finite projective action and fixed-point counting with base change. |
| lem:amp | `reciprocalOrder_frobenius`, `reciprocal_witness_power_identity` | Exact scaling under nonzero error and nonnegative initial order. |
| lem:multiplier | `scaled_multiplier_from_fractional` | Exact fractional degree under explicit cutoff. |
| cor:fieldpair | `quadratic_fieldpair_power_saving`, `eventual_fieldpair_power_saving_implies_littlewood` | Irrational elements of embedded quadratic fields; exact denominator-cleared product. |
| prop:equiv | `normalized_first_kind_witness_equivalence`, `reciprocal_lower_bound_of_no_witness`, `radical_lower_bound_of_no_witness` | Three-way equivalence in arbitrary odd characteristic and uniform lower bounds. |
| thm:transcendental | `transcendental_no_positive_witness`, `transcendental_constant_field_bounds` | Parameter polynomials with zero constant terms, bounds over entire constant field. |
| lem:residual | `general_radical_residual_degree`, `general_radical_fractional_degree_of_residual` | Nonzero residual and matched leading term; negative error identifies fractional part. |
| thm:bootstrap | `radical_bootstrap_iff_seed`, `radicalBootstrapDenominator_degree`, `radicalBootstrapDenominator_score` | Any nonzero common multiple with specified factors; includes LCM. Doubled scores avoid half-integers. |
| thm:shared | `shared_square_fractional_degree`, `shared_square_tuple_product`, `shared_square_tuple_small_products` | Exact product and arbitrarily small products. |
| thm:commonfactor | `common_factor_fractional_degree`, `common_factor_pair_product`, `common_factor_exists_littlewood` | Exact exponential product equivalent to norm-power form by degree identity. |
| thm:commonnumerator | `common_numerator_fractional_degree`, `common_numerator_pair_product`, `common_numerator_littlewood` | Common multiple with explicit factors and nonzero residuals; includes LCM. |

## Explicit limits

1. **Geometric input:** the interface `TameQuadraticGenusFormula` is an ordinary proposition argument. The formalization proves algebraic square-class reduction, existence of an equivalent polynomial model, its degree and leading-coefficient conditions, and the consequences of the genus formula. It does not construct smooth projective curves or prove Riemann–Hurwitz in Lean. The classical interpretation of geometric genus is external, as documented in [lean/CLASSICAL_DEPENDENCIES.md](lean/CLASSICAL_DEPENDENCIES.md). The headline result is verified relative to that classical geometric input, not a self-contained geometric formalization. An axiom audit does not discharge explicit theorem hypotheses.
2. **Algorithm:** `escapeIndexSearch` is executable with computable transition and initial-section tables. The abstract field instantiation `quarticEscapeIndex` is noncomputable in Lean because of library field/Frobenius definitions. Its correctness and transition-test count are proved; this is not a claim that a compiled finite-field implementation has itself been verified. The count excludes constructing initial columns and matrices and is not a wall-clock complexity claim.
3. **Finite descent:** the proof of `finite_descent_normalized_fieldpair` explicitly chooses `Fintype.card K` for a finite intermediate field; the exported existential power-saving theorem states only `1 < q`, not a separate conjunct identifying q as that cardinality. The proof witness is the intended cardinality. Some displayed norm-power conversions and LCM substitutions are elementary consequences of the checked degree/product identities rather than standalone declarations.
4. **Archive:** the TeX and PDF are the original review snapshot. Their statements about absence of Lean verification are historical. This record supersedes them for formalization status without silently changing the journal manuscript. The previous mathematical and computational review is [verification/MANUSCRIPT_REVIEW.md](verification/MANUSCRIPT_REVIEW.md); its script replay is separate from Lean and was not rerun in this documentation checkpoint. Literature priority, journal submission, and author approval remain outside the Lean result.

## Suggested updated manuscript disclosure (for author approval)

The accompanying Lean 4 development verifies the algebraic escape argument, reciprocal and radical approximation theorems, first-kind criterion, counterexamples, and higher-degree identities, together with the certified finite-state search bounds. The genus-zero dichotomy is proved relative to the explicit classical tame quadratic genus formula (Riemann–Hurwitz), rather than a formalization of geometric genus itself. The pinned verification checkpoint contains 459 distinct audited declarations; its transitive axiom audit reports only propext, Classical.choice and Quot.sound. The generic search is executable with computable input tables, while its abstract field instantiation is noncomputable. The independent computational checks are supplementary and not proof premises.

## Reproduction

See [lean/STATUS.md](lean/STATUS.md), [lean/BUILD.log](lean/BUILD.log), [lean/AXIOMS.log](lean/AXIOMS.log), and the pinned source link above. The documentation records this exact verified source, not an unverified later commit. No journal submission or public deposit is made by this record.
