import Littlewood.ReciprocalSpecialCases
import Littlewood.LaurentAmplification

namespace Littlewood

noncomputable section

open Polynomial
open scoped LaurentSeries

variable {F : Type*} [Field F]

theorem polynomialPart_degree_and_leading (x : F⸨X⸩) (hx : x ≠ 0)
    (hd : 0 ≤ laurentDegree x) :
    polynomialPart x ≠ 0 ∧ ((polynomialPart x).natDegree : ℤ) = laurentDegree x ∧
      (polynomialPart x).leadingCoeff = x.leadingCoeff := by
  let n := (laurentDegree x).toNat
  have hn : (n : ℤ) = laurentDegree x := Int.toNat_of_nonneg hd
  have hcoeff : (polynomialPart x).coeff n = x.leadingCoeff := by
    rw [polynomialPart_coeff, hn, laurentDegree, neg_neg, laurent_coeff_order _ hx]
  have hcoeff₀ : (polynomialPart x).coeff n ≠ 0 := hcoeff.trans_ne (HahnSeries.leadingCoeff_ne_zero.mpr hx)
  have hP : polynomialPart x ≠ 0 := by intro e; simp [e] at hcoeff₀
  have hnd : (polynomialPart x).natDegree = n := by
    apply le_antisymm _ (le_natDegree_of_ne_zero hcoeff₀)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [polynomialPart_coeff]
    apply HahnSeries.coeff_eq_zero_of_lt_order
    unfold laurentDegree at hn
    omega
  exact ⟨hP, (congrArg (fun k : ℕ => (k : ℤ)) hnd).trans hn,
    by rw [leadingCoeff, hnd, hcoeff]⟩

theorem reciprocal_error_degree_from_residual (M P D : F[X]) (hM : M ≠ 0) (h₂ : (2 : F) ≠ 0)
    (hD : D.natDegree = 2) (γ : F⸨X⸩) (hγ : γ ^ 2 = atInfinity D)
    (hγdeg : laurentDegree γ = 1) (hγlead : γ.leadingCoeff = 1)
    (hPdeg : P.natDegree + 1 = M.natDegree) (hPlead : P.leadingCoeff = M.leadingCoeff)
    (hR : M ^ 2 - D * P ^ 2 ≠ 0) :
    laurentDegree (atInfinity M / γ - atInfinity P) =
      ((M ^ 2 - D * P ^ 2).natDegree : ℤ) - (M.natDegree + 1) := by
  let x := atInfinity M / γ
  let y := atInfinity P
  let R := M ^ 2 - D * P ^ 2
  have hγn : γ ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mp (hγlead ▸ one_ne_zero)
  have hP : P ≠ 0 := leadingCoeff_ne_zero.mp (hPlead.trans_ne (leadingCoeff_ne_zero.mpr hM))
  have hD₀ : D ≠ 0 := by intro e; rw [e, natDegree_zero] at hD; omega
  have hxn : x ≠ 0 := div_ne_zero (atInfinity_ne_zero hM) hγn
  have hyn : y ≠ 0 := atInfinity_ne_zero hP
  have hxd : laurentDegree x = (M.natDegree : ℤ) - 1 := by
    rw [laurentDegree_div _ _ (atInfinity_ne_zero hM) hγn, atInfinity_degree M hM, hγdeg]
  have hyd : laurentDegree y = P.natDegree := atInfinity_degree P hP
  have hxy : laurentDegree x = laurentDegree y := by rw [hxd, hyd]; omega
  have hxl : x.leadingCoeff = M.leadingCoeff := by
    rw [laurent_leadingCoeff_div _ _ hγn, atInfinity_leadingCoeff _ hM, hγlead, div_one]
  have hyl : y.leadingCoeff = M.leadingCoeff := (atInfinity_leadingCoeff _ hP).trans hPlead
  have hl : x.leadingCoeff + y.leadingCoeff ≠ 0 := by
    rw [hxl, hyl, ← two_mul]
    exact mul_ne_zero h₂ (leadingCoeff_ne_zero.mpr hM)
  have hs : laurentDegree (x + y) = laurentDegree x := laurentDegree_add_of_matching _ _ hxn hyn hxy hl
  have he : x ^ 2 - y ^ 2 = atInfinity R / atInfinity D := by
    change (atInfinity M / γ) ^ 2 - (atInfinity P) ^ 2 = _
    rw [div_pow, hγ]
    simp only [R, map_sub, map_pow, map_mul]
    rw [sub_div, mul_comm (atInfinity D), mul_div_cancel_right₀ _ (atInfinity_ne_zero hD₀)]
  have hen : x ^ 2 - y ^ 2 ≠ 0 := he.trans_ne (div_ne_zero (atInfinity_ne_zero hR) (atInfinity_ne_zero hD₀))
  have hp : (x - y) * (x + y) ≠ 0 := by
    rw [show (x - y) * (x + y) = x ^ 2 - y ^ 2 by ring]
    exact hen
  change laurentDegree (x - y) = _
  rw [polynomial_residual_degree _ _ (mul_ne_zero_iff.mp hp).1 (mul_ne_zero_iff.mp hp).2,
    hs, hxd, he, laurentDegree_div _ _ (atInfinity_ne_zero hR) (atInfinity_ne_zero hD₀),
    atInfinity_degree R hR, atInfinity_degree D hD₀, hD]
  change ((M ^ 2 - D * P ^ 2).natDegree : ℤ) - 2 - (M.natDegree - 1) = _
  ring

/-- Affine transport via the polynomial residual. The transformed
approximation polynomial has an extra factor `c⁻¹` because the normalized
radicand is scaled by `c²`. -/
theorem reciprocalOrder_affine (c : F) (hc : c ≠ 0) (h₂ : (2 : F) ≠ 0)
    (Z D D' M : F[X]) (hZ : Z.natDegree = 1) (hZlead : Z.leadingCoeff = c⁻¹)
    (hD : D.natDegree = 2) (hDs : Squarefree D) (hD' : D' = C c ^ 2 * D.comp Z)
    (hM : 0 < M.natDegree) (γ γ' : F⸨X⸩)
    (hγ : γ ^ 2 = atInfinity D) (hγ' : γ' ^ 2 = atInfinity D')
    (hγd : laurentDegree γ = 1) (hγl : γ.leadingCoeff = 1)
    (hγ'd : laurentDegree γ' = 1) (hγ'l : γ'.leadingCoeff = 1)
    (hk : 0 ≤ reciprocalOrder γ M) :
    reciprocalOrder γ' (M.comp Z) = reciprocalOrder γ M := by
  let P := polynomialPart (atInfinity M / γ)
  let P' := C c⁻¹ * P.comp Z
  let M' := M.comp Z
  let R := M ^ 2 - D * P ^ 2
  let R' := M' ^ 2 - D' * P' ^ 2
  have hM₀ : M ≠ 0 := by intro e; rw [e, natDegree_zero] at hM; omega
  have hc' : c⁻¹ ≠ 0 := inv_ne_zero hc
  have hγ₀ : γ ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mp (hγl ▸ one_ne_zero)
  have hM'd : M'.natDegree = M.natDegree := by simp [M', natDegree_comp, hZ]
  have hM'₀ : M' ≠ 0 := by intro e; rw [e, natDegree_zero] at hM'd; omega
  have hMd : 0 ≤ laurentDegree (atInfinity M / γ) := by
    rw [laurentDegree_div _ _ (atInfinity_ne_zero hM₀) hγ₀, atInfinity_degree M hM₀, hγd]
    omega
  obtain ⟨_, hPd, hPl⟩ := polynomialPart_degree_and_leading _ (div_ne_zero (atInfinity_ne_zero hM₀) hγ₀) hMd
  change (P.natDegree : ℤ) = _ at hPd
  rw [laurentDegree_div _ _ (atInfinity_ne_zero hM₀) hγ₀, atInfinity_degree M hM₀, hγd] at hPd
  have hPMd : P.natDegree + 1 = M.natDegree := by omega
  change P.leadingCoeff = _ at hPl
  rw [laurent_leadingCoeff_div _ _ hγ₀, hγl, div_one, atInfinity_leadingCoeff _ hM₀] at hPl
  have hP'd : P'.natDegree + 1 = M'.natDegree := by
    simpa only [P', natDegree_C_mul hc', natDegree_comp, hZ, mul_one, hM'd] using hPMd
  have hP'l : P'.leadingCoeff = M'.leadingCoeff := by
    have hz : Z.natDegree ≠ 0 := by simp [hZ]
    simp only [P', M', leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp hz, hPl, hZlead]
    rw [← hPMd, pow_succ]
    ring
  have hD'd : D'.natDegree = 2 := by
    rw [hD', ← map_pow, natDegree_C_mul (pow_ne_zero 2 hc), natDegree_comp, hZ, mul_one, hD]
  have hR₀ : R ≠ 0 := sub_ne_zero.mpr (squarefree_not_ratio_square D hDs (by omega) M P hM₀)
  have hRcomp : R' = R.comp Z := by
    have he : (C c : F[X]) ^ 2 * (C c⁻¹) ^ 2 = 1 := by
      rw [← mul_pow, ← map_mul, mul_inv_cancel₀ hc, map_one, one_pow]
    simp only [R', M', P', R, hD', sub_comp, pow_comp, mul_comp, mul_pow]
    have e : C c ^ 2 * D.comp Z * ((C c⁻¹) ^ 2 * (P.comp Z) ^ 2) = D.comp Z * (P.comp Z) ^ 2 := by
      calc
        _ = (C c ^ 2 * (C c⁻¹) ^ 2) * (D.comp Z * (P.comp Z) ^ 2) := by ring
        _ = _ := by rw [he, one_mul]
    rw [e]
  have hR'd : R'.natDegree = R.natDegree := by rw [hRcomp, natDegree_comp, hZ, mul_one]
  have hR'₀ : R' ≠ 0 := by
    rw [hRcomp]
    intro h
    rcases comp_eq_zero_iff.mp h with h | ⟨_, e⟩
    · exact hR₀ h
    · have e' : Z.natDegree = 0 := by rw [e, natDegree_C]
      omega
  have he := reciprocal_error_degree_from_residual M P D hM₀ h₂ hD γ hγ hγd hγl hPMd hPl hR₀
  have he' := reciprocal_error_degree_from_residual M' P' D' hM'₀ h₂ hD'd γ' hγ' hγ'd hγ'l hP'd hP'l hR'₀
  change laurentDegree (atInfinity M / γ - atInfinity P) = (R.natDegree : ℤ) - (M.natDegree + 1) at he
  change laurentDegree (atInfinity M' / γ' - atInfinity P') = (R'.natDegree : ℤ) - (M'.natDegree + 1) at he'
  rw [hR'd, hM'd, ← he] at he'
  have hneg : laurentDegree (atInfinity M' / γ' - atInfinity P') < 0 := by
    unfold reciprocalOrder at hk
    rw [he']
    change 0 ≤ -laurentDegree (atInfinity M / γ - atInfinity P) - 1 at hk
    omega
  have hPart : polynomialPart (atInfinity M' / γ') = P' := polynomialPart_eq_of_negative_error _ _ hneg
  change reciprocalOrder γ' M' = reciprocalOrder γ M
  unfold reciprocalOrder
  rw [fractionalPart, hPart, he']
  rfl

theorem affine_radicand_identity (a c center A : F) (hc : c ≠ 0) :
    let Z : F[X] := C c⁻¹ * (X - C a)
    (X - C (a + c * center)) ^ 2 + C A =
      C c ^ 2 * (((X - C center) ^ 2 + C (A / c ^ 2)).comp Z) := by
  dsimp only
  let Z : F[X] := C c⁻¹ * (X - C a)
  have he : (C c : F[X]) * C c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  have hcent : C c * (Z - C center) = X - C (a + c * center) := by
    rw [mul_sub, show C c * Z = (C c * C c⁻¹) * (X - C a) by dsimp [Z]; ring,
      he, one_mul, map_add, map_mul]
    ring
  have hA : (C c : F[X]) ^ 2 * C (A / c ^ 2) = C A := by
    rw [← map_pow, ← map_mul]
    congr 1
    field_simp
  rw [add_comp, pow_comp, sub_comp, X_comp, C_comp, C_comp, mul_add, ← mul_pow, hcent, hA]

theorem reciprocal_witness [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp : Odd p) (h₂ : (2 : F) ≠ 0) (a b A B : F) (hA : A ≠ 0) (hB : B ≠ 0)
    (α β : F⸨X⸩) (hα : α ^ 2 = atInfinity ((X - C a) ^ 2 + C A))
    (hβ : β ^ 2 = atInfinity ((X - C b) ^ 2 + C B))
    (hα₀ : α.coeff (-1) = 1) (hβ₀ : β.coeff (-1) = 1)
    (hαb : ∀ i < -1, α.coeff i = 0) (hβb : ∀ i < -1, β.coeff i = 0) :
    ∃ M : F[X], 0 < M.natDegree ∧
      1 ≤ reciprocalOrder α M ∧ 1 ≤ reciprocalOrder β M ∧ 1 ≤ reciprocalScore α β M := by
  by_cases he : a = b
  · subst b
    exact equal_centers_reciprocal_witness a A B hA hB h₂ α β hα hβ hα₀ hβ₀ hαb hβb
  · let c := b - a
    have hc : c ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
    let A₀ := A / c ^ 2
    let B₀ := B / c ^ 2
    have hA₀ : A₀ ≠ 0 := div_ne_zero hA (pow_ne_zero 2 hc)
    have hB₀ : B₀ ≠ 0 := div_ne_zero hB (pow_ne_zero 2 hc)
    obtain ⟨α₀, hα₀sq, hα₀c, hα₀b⟩ := exists_normalized_quadratic_radical 0 A₀ h₂
    obtain ⟨β₀, hβ₀sq, hβ₀c, hβ₀b⟩ := exists_normalized_quadratic_radical 1 B₀ h₂
    obtain ⟨M, hM, hMa, hMb, hMs⟩ := normalized_reciprocal_witness hp h₂ A₀ B₀ hA₀ hB₀ α₀ β₀
      (by simpa only [map_zero, sub_zero] using hα₀sq) (by simpa only [map_one] using hβ₀sq)
      hα₀c hβ₀c hα₀b hβ₀b
    let Z : F[X] := C c⁻¹ * (X - C a)
    have hZ : Z.natDegree = 1 := by rw [natDegree_C_mul (inv_ne_zero hc), natDegree_X_sub_C]
    have hZlead : Z.leadingCoeff = c⁻¹ := by rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_sub_C, mul_one]
    have hcb : a + c = b := by dsimp [c]; ring
    have ha : (X - C a) ^ 2 + C A = C c ^ 2 * (((X - C (0 : F)) ^ 2 + C A₀).comp Z) := by
      simpa only [mul_zero, add_zero] using affine_radicand_identity a c 0 A hc
    have hb : (X - C b) ^ 2 + C B = C c ^ 2 * (((X - C (1 : F)) ^ 2 + C B₀).comp Z) := by
      simpa only [mul_one, hcb] using affine_radicand_identity a c 1 B hc
    obtain ⟨hαd, hαl⟩ := laurent_leadingCoeff_of_normalized α hα₀ hαb
    obtain ⟨hβd, hβl⟩ := laurent_leadingCoeff_of_normalized β hβ₀ hβb
    obtain ⟨hαd', hαl'⟩ := laurent_leadingCoeff_of_normalized α₀ hα₀c hα₀b
    obtain ⟨hβd', hβl'⟩ := laurent_leadingCoeff_of_normalized β₀ hβ₀c hβ₀b
    have ea := reciprocalOrder_affine c hc h₂ Z _ _ M hZ hZlead (quadratic_radicand_degree 0 A₀)
      (quadratic_radicand_separable 0 A₀ h₂ hA₀).squarefree ha hM
      α₀ α hα₀sq hα hαd' hαl' hαd hαl (by omega)
    have eb := reciprocalOrder_affine c hc h₂ Z _ _ M hZ hZlead (quadratic_radicand_degree 1 B₀)
      (quadratic_radicand_separable 1 B₀ h₂ hB₀).squarefree hb hM
      β₀ β hβ₀sq hβ hβd' hβl' hβd hβl (by omega)
    have hdeg : (M.comp Z).natDegree = M.natDegree := by rw [natDegree_comp, hZ, mul_one]
    refine ⟨M.comp Z, by rwa [hdeg], by rwa [ea], by rwa [eb], ?_⟩
    unfold reciprocalScore at hMs ⊢
    rwa [ea, eb, hdeg]

end
end Littlewood
