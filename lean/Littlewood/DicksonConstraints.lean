import Littlewood.DeterminantSpecialization

namespace Littlewood

noncomputable section

open Polynomial
open scoped LaurentSeries

/-- The Dickson polynomial at an arbitrary center, over the universal
parameter ring as well as over its specializations. -/
def shiftedDickson {R : Type*} [CommRing R] (a A : R) (n : ℕ) : R[X] :=
  (universalDickson A n).comp (X - C a)

theorem shiftedDickson_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a A : R) (n : ℕ) :
    (shiftedDickson a A n).map f = shiftedDickson (f a) (f A) n := by
  simp only [shiftedDickson, Polynomial.map_comp, universalDickson_map,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]

theorem shiftedDickson_zero_parameter {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    shiftedDickson a 0 n = C (2 ^ (n - 1) : R) * (X - C a) ^ n := by
  rw [shiftedDickson, universalDickson_zero, mul_comp, C_comp, pow_comp, X_comp]

variable {F : Type*} [Field F]

theorem shiftedDickson_degree_leading (a A : F) (h₂ : (2 : F) ≠ 0) (n : ℕ) :
    (shiftedDickson a A n).natDegree = n ∧
      (shiftedDickson a A n).leadingCoeff = 2 ^ (n - 1) := by
  obtain ⟨hd, hl⟩ := dickson_degree_leadingCoeff A h₂ n
  unfold shiftedDickson
  rw [universalDickson_eq_dickson]
  constructor
  · rw [natDegree_comp, natDegree_X_sub_C, hd, mul_one]
  · rw [leadingCoeff_comp (by simp : (X - C a).natDegree ≠ 0),
      leadingCoeff_X_sub_C, one_pow, mul_one, hl]

/-- For a degree-one radical, the reciprocal of a nonzero constant
polynomial has order zero. -/
theorem reciprocalOrder_constant_degree (M : F[X]) (hM : M ≠ 0)
    (hMd : M.natDegree = 0) (γ : F⸨X⸩) (hγ : γ ≠ 0)
    (hγd : laurentDegree γ = 1) : reciprocalOrder γ M = 0 := by
  have hd : laurentDegree (atInfinity M / γ) = -1 := by
    rw [laurentDegree_div _ _ (atInfinity_ne_zero hM) hγ,
      atInfinity_degree M hM, hMd]
    simp [hγd]
  have hp : polynomialPart (atInfinity M / γ) = 0 :=
    polynomialPart_eq_of_negative_error _ _ (by simpa only [map_zero, sub_zero, hd] using (show (-1 : ℤ) < 0 by decide))
  unfold reciprocalOrder fractionalPart
  rw [hp, map_zero, sub_zero, hd]
  decide

/-- Every shifted Dickson basis element has exactly its index as
first-kind reciprocal approximation order. -/
theorem shiftedDickson_reciprocalOrder (a A : F) (hA : A ≠ 0) (h₂ : (2 : F) ≠ 0)
    (γ : F⸨X⸩) (hγ : γ ^ 2 = atInfinity ((X - C a) ^ 2 + C A))
    (hγ₀ : γ.coeff (-1) = 1) (hγb : ∀ i < -1, γ.coeff i = 0) (n : ℕ) :
    reciprocalOrder γ (shiftedDickson a A n) = n := by
  obtain ⟨hγd, hγl⟩ := laurent_leadingCoeff_of_normalized γ hγ₀ hγb
  have hγn : γ ≠ 0 := by intro h; simp [h] at hγ₀
  by_cases hn : n = 0
  · subst n
    have he : shiftedDickson a A 0 = 1 := by simp [shiftedDickson, universalDickson]
    rw [he]
    exact reciprocalOrder_constant_degree 1 one_ne_zero natDegree_one γ hγn hγd
  · obtain ⟨γ₀, hγ₀sq, hγ₀c, hγ₀b⟩ := exists_normalized_quadratic_radical 0 A h₂
    obtain ⟨hγ₀d, hγ₀l⟩ := laurent_leadingCoeff_of_normalized γ₀ hγ₀c hγ₀b
    let M := (dicksonPair A n).1
    let D : F[X] := (X - C (0 : F)) ^ 2 + C A
    let D' : F[X] := (X - C a) ^ 2 + C A
    let Z : F[X] := X - C a
    have hMd : 0 < M.natDegree := by
      rw [(dickson_degree_leadingCoeff A h₂ n).1]
      exact Nat.pos_of_ne_zero hn
    have hκ : reciprocalOrder γ₀ M = n := by
      have e := (dickson_normalized_radical_fractional_degree A hA h₂ γ₀
        (by simpa only [map_zero, sub_zero] using hγ₀sq) hγ₀c hγ₀b n).2
      unfold reciprocalOrder
      change -laurentDegree (fractionalPart (atInfinity M / γ₀)) - 1 = _
      change laurentDegree (fractionalPart (atInfinity M / γ₀)) = _ at e
      rw [e]
      ring
    have hZ : Z.natDegree = 1 := natDegree_X_sub_C a
    have hZl : Z.leadingCoeff = (1 : F)⁻¹ := by simp [Z]
    have hD' : D' = C (1 : F) ^ 2 * D.comp Z := by
      simp only [D', D, Z, map_one, one_pow, one_mul, map_zero, sub_zero,
        add_comp, pow_comp, X_comp, C_comp]
    have e := reciprocalOrder_affine (1 : F) one_ne_zero h₂ Z D D' M hZ hZl
      (quadratic_radicand_degree 0 A) (quadratic_radicand_separable 0 A h₂ hA).squarefree
      hD' hMd γ₀ γ hγ₀sq hγ hγ₀d hγ₀l hγd hγl (by omega)
    rw [shiftedDickson, universalDickson_eq_dickson]
    change reciprocalOrder γ (M.comp Z) = _
    exact e.trans hκ

/-- Nonzero first-kind fractional parts give an exact coefficient
description of all the lower-order vanishing constraints. -/
theorem reciprocalOrder_ge_iff_coeff (γ : F⸨X⸩) (M : F[X])
    (hE : fractionalPart (atInfinity M / γ) ≠ 0) (a : ℕ) :
    (a : ℤ) ≤ reciprocalOrder γ M ↔
      ∀ i : ℤ, 0 < i → i ≤ (a : ℤ) → (atInfinity M / γ).coeff i = 0 := by
  let x := atInfinity M / γ
  let E := fractionalPart x
  have hdeg := fractional_degree_le_neg_one x hE
  change laurentDegree E ≤ -1 at hdeg
  have ho : 0 < E.order := by unfold laurentDegree at hdeg; omega
  change (a : ℤ) ≤ -laurentDegree E - 1 ↔ _
  constructor
  · intro h i hi hia
    rw [← fractionalPart_coeff_pos x hi]
    apply HahnSeries.coeff_eq_zero_of_lt_order
    change i < E.order
    unfold laurentDegree at h
    omega
  · intro h
    by_contra! hn
    have hia : E.order ≤ (a : ℤ) := by unfold laurentDegree at hn; omega
    have hc := h E.order ho hia
    change x.coeff E.order = 0 at hc
    have he : E.coeff E.order = 0 := by
      change (fractionalPart x).coeff E.order = 0
      rw [fractionalPart_coeff_pos x ho, hc]
    exact HahnSeries.coeff_order_ne_zero hE he

/-- For a squarefree normalized quadratic radical, the first-kind
approximation order of any nonzero polynomial is at most its degree.
This is the degree bound used in the witness-to-square-system reduction. -/
theorem reciprocalOrder_le_natDegree (D M : F[X]) (hM : M ≠ 0)
    (hD : D.natDegree = 2) (hDs : Squarefree D) (h₂ : (2 : F) ≠ 0)
    (γ : F⸨X⸩) (hγ : γ ^ 2 = atInfinity D)
    (hγd : laurentDegree γ = 1) (hγl : γ.leadingCoeff = 1) :
    reciprocalOrder γ M ≤ (M.natDegree : ℤ) := by
  have hγn : γ ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mp (hγl ▸ one_ne_zero)
  by_cases hMd : M.natDegree = 0
  · rw [reciprocalOrder_constant_degree M hM hMd γ hγn hγd, hMd]
    norm_num
  · let P := polynomialPart (atInfinity M / γ)
    have hd : laurentDegree (atInfinity M / γ) = (M.natDegree : ℤ) - 1 := by
      rw [laurentDegree_div _ _ (atInfinity_ne_zero hM) hγn, atInfinity_degree M hM, hγd]
    obtain ⟨_, hPd, hPl⟩ := polynomialPart_degree_and_leading _
      (div_ne_zero (atInfinity_ne_zero hM) hγn) (by rw [hd]; omega)
    change (P.natDegree : ℤ) = _ at hPd
    change P.leadingCoeff = _ at hPl
    rw [hd] at hPd
    rw [laurent_leadingCoeff_div _ _ hγn, hγl, div_one, atInfinity_leadingCoeff _ hM] at hPl
    have hPMd : P.natDegree + 1 = M.natDegree := by omega
    have hR : M ^ 2 - D * P ^ 2 ≠ 0 :=
      sub_ne_zero.mpr (squarefree_not_ratio_square D hDs (by omega) M P hM)
    have e := reciprocal_error_degree_from_residual M P D hM h₂ hD γ hγ hγd hγl hPMd hPl hR
    unfold reciprocalOrder fractionalPart
    change -laurentDegree (atInfinity M / γ - atInfinity P) - 1 ≤ _
    rw [e]
    omega

end
end Littlewood
