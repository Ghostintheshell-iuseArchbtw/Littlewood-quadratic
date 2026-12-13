import Littlewood.GenusPositive

namespace Littlewood

noncomputable section

open Polynomial
open scoped LaurentSeries

variable {F : Type*} [Field F]

attribute [local instance] rationalLaurentAlgebra

/-- An algebraic model of the same quadratic function field, not merely a
radical satisfying an unrelated equation. Geometric genus is interpreted
on this model through the documented classical dependency. -/
def QuadraticLaurentModel (θ : F⸨X⸩) (D : F[X]) (γ : F⸨X⸩) : Prop :=
  D.Separable ∧ 0 < D.natDegree ∧ Even D.natDegree ∧ IsSquare D.leadingCoeff ∧
    γ ^ 2 = atInfinity D ∧
    IntermediateField.adjoin (RatFunc F) ({θ} : Set F⸨X⸩) =
      IntermediateField.adjoin (RatFunc F) ({γ} : Set F⸨X⸩)

/-- Completing the square in a monic quadratic relation and reducing its
rational square class produces a separable polynomial model of exactly
the original intermediate field. -/
theorem quadratic_relation_squarefree_model [PerfectField F]
    (h₂ : (2 : F) ≠ 0) (θ : F⸨X⸩) (hirr : ¬ IsLaurentRational θ)
    (b c : RatFunc F)
    (hrel : θ ^ 2 + ratFuncAtInfinity b * θ + ratFuncAtInfinity c = 0) :
    ∃ (D : F[X]) (γ : F⸨X⸩), QuadraticLaurentModel θ D γ := by
  have h₂L : (2 : F⸨X⸩) ≠ 0 := by
    simpa only [map_ofNat] using (HahnSeries.C_ne_zero (Γ := ℤ) h₂)
  let v : F⸨X⸩ := 2 * θ + ratFuncAtInfinity b
  have hθv : θ = (v - ratFuncAtInfinity b) / 2 := by
    dsimp only [v]
    field_simp [h₂L] <;> ring
  have hv : ¬ IsLaurentRational v := by
    intro h
    obtain ⟨r, hr⟩ := (laurentRational_iff_ratFuncAtInfinity v).mp h
    apply hirr
    apply (laurentRational_iff_ratFuncAtInfinity θ).mpr
    refine ⟨(r - b) / 2, ?_⟩
    rw [map_div₀, map_sub, map_ofNat, ← hr]
    exact hθv
  have hvsq : IsLaurentRational (v ^ 2) := by
    apply (laurentRational_iff_ratFuncAtInfinity (v ^ 2)).mpr
    refine ⟨b ^ 2 - 4 * c, ?_⟩
    simp only [map_sub, map_pow, map_mul, map_ofNat]
    dsimp only [v]
    linear_combination 4 * hrel
  obtain ⟨D, S, Q, γ, hD, hpos, heven, hlead, hS, hQ, hγ, hvγ⟩ :=
    squarefree_embedded_model v hv hvsq
  let L := IntermediateField.adjoin (RatFunc F) ({γ} : Set F⸨X⸩)
  let K := IntermediateField.adjoin (RatFunc F) ({θ} : Set F⸨X⸩)
  have hγL : γ ∈ L := IntermediateField.subset_adjoin (RatFunc F) _ (by simp)
  have hθK : θ ∈ K := IntermediateField.subset_adjoin (RatFunc F) _ (by simp)
  have hrat (T : IntermediateField (RatFunc F) F⸨X⸩) (r : RatFunc F) :
      ratFuncAtInfinity r ∈ T := T.algebraMap_mem r
  have hpoly (T : IntermediateField (RatFunc F) F⸨X⸩) (P : F[X]) :
      atInfinity P ∈ T := by
    rw [← ratFuncAtInfinity_polynomial P]
    exact hrat T _
  have htwo (T : IntermediateField (RatFunc F) F⸨X⸩) : (2 : F⸨X⸩) ∈ T := by
    simpa only [map_ofNat] using hrat T 2
  have hvL : v ∈ L := by
    rw [hvγ]
    exact L.div_mem (L.mul_mem (hpoly L S) hγL) (hpoly L Q)
  have hvK : v ∈ K := by
    dsimp only [v]
    exact K.add_mem (K.mul_mem (htwo K) hθK) (hrat K b)
  have hθL : θ ∈ L := by
    rw [hθv]
    exact L.div_mem (L.sub_mem hvL (hrat L b)) (htwo L)
  have hγv : γ = v * atInfinity Q / atInfinity S := by
    rw [hvγ]
    field_simp [atInfinity_ne_zero hS, atInfinity_ne_zero hQ] <;> ring
  have hγK : γ ∈ K := by
    rw [hγv]
    exact K.div_mem (K.mul_mem hvK (hpoly K Q)) (hpoly K S)
  refine ⟨D, γ, hD, hpos, heven, hlead, hγ, ?_⟩
  change K = L
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    have e : z = θ := Set.mem_singleton_iff.mp hz
    rwa [e]
  · apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    have e : z = γ := Set.mem_singleton_iff.mp hz
    rwa [e]

/-- A degree-two minimal polynomial gives the required monic relation. -/
theorem quadratic_minpoly_relation (θ : F⸨X⸩) (hi : IsIntegral (RatFunc F) θ)
    (hd : (minpoly (RatFunc F) θ).natDegree = 2) :
    ∃ b c : RatFunc F, θ ^ 2 + ratFuncAtInfinity b * θ + ratFuncAtInfinity c = 0 := by
  let P := minpoly (RatFunc F) θ
  have hm : P.Monic := minpoly.monic hi
  have hdeg : P.natDegree = 2 := hd
  have htop : P.coeff 2 = 1 := by rw [← hdeg, coeff_natDegree, hm.leadingCoeff]
  have hP : P = X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow' (show P.natDegree < 3 by omega),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, pow_one, mul_one]
    rw [htop, map_one, one_mul]
    ring
  have e := minpoly.aeval (RatFunc F) θ
  change aeval θ P = 0 at e
  rw [hP] at e
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C] at e
  exact ⟨P.coeff 1, P.coeff 0, e⟩

/-- Existence of a polynomial model from a genuine degree-two algebraic
element. This theorem does not depend on the genus formula. -/
theorem quadratic_minpoly_squarefree_model [PerfectField F]
    (h₂ : (2 : F) ≠ 0) (θ : F⸨X⸩) (hirr : ¬ IsLaurentRational θ)
    (hi : IsIntegral (RatFunc F) θ)
    (hd : (minpoly (RatFunc F) θ).natDegree = 2) :
    ∃ (D : F[X]) (γ : F⸨X⸩), QuadraticLaurentModel θ D γ := by
  obtain ⟨b, c, h⟩ := quadratic_minpoly_relation θ hi hd
  exact quadratic_relation_squarefree_model h₂ θ hirr b c h

/-- The genus-zero condition on an embedded quadratic polynomial model.
This interface does not pretend to define the missing geometric genus API:
the meaning of geometricGenus and the classical formula are external. -/
def HasGenusZeroQuadraticModel (geometricGenus : F[X] → ℕ) (θ : F⸨X⸩) : Prop :=
  ∃ (D : F[X]) (γ : F⸨X⸩), QuadraticLaurentModel θ D γ ∧ geometricGenus D = 0

/-- Positive half of the constant-field dichotomy, with actual equality of
the generated quadratic function fields. -/
theorem genus_zero_quadratic_pair_power_saving {p : ℕ} [Fact p.Prime] [CharP F p]
    [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) F]
    (hp : Odd p) (h₂ : (2 : F) ≠ 0)
    (geometricGenus : F[X] → ℕ) (hRH : TameQuadraticGenusFormula geometricGenus)
    (θ φ : F⸨X⸩) (hθ : HasGenusZeroQuadraticModel geometricGenus θ)
    (hφ : HasGenusZeroQuadraticModel geometricGenus φ)
    (hirr₁ : ¬ IsLaurentRational θ) (hirr₂ : ¬ IsLaurentRational φ) :
    ∃ q : ℕ, 1 < q ∧ ∃ C₀ M : F[X], C₀ ≠ 0 ∧ 0 < M.natDegree ∧ ∃ c L : ℤ, 1 ≤ L ∧
      ∃ cutoff : ℕ, ∀ m ≥ cutoff, ∀ ρ : ℝ, 1 < ρ →
        let N := C₀ * M ^ q ^ m
        N ≠ 0 ∧ N.natDegree = C₀.natDegree + q ^ m * M.natDegree ∧
        littlewoodProduct ρ θ φ N = ρ ^ (c - (q ^ m : ℕ) * L) := by
  obtain ⟨D₁, γ, ⟨hs₁, hpos₁, he₁, hl₁, hγ, eq₁⟩, hg₁⟩ := hθ
  obtain ⟨D₂, δ, ⟨hs₂, hpos₂, he₂, hl₂, hδ, eq₂⟩, hg₂⟩ := hφ
  have hθ' : θ ∈ IntermediateField.adjoin (RatFunc F) ({γ} : Set F⸨X⸩) := by
    rw [← eq₁]
    exact IntermediateField.subset_adjoin (RatFunc F) _ (by simp)
  have hφ' : φ ∈ IntermediateField.adjoin (RatFunc F) ({δ} : Set F⸨X⸩) := by
    rw [← eq₂]
    exact IntermediateField.subset_adjoin (RatFunc F) _ (by simp)
  exact genus_zero_model_pair_power_saving hp h₂ geometricGenus hRH D₁ D₂
    hs₁ hs₂ hpos₁ hpos₂ he₁ he₂ hl₁ hl₂ hg₁ hg₂ γ δ θ φ hγ hδ hθ' hφ' hirr₁ hirr₂

end
end Littlewood
