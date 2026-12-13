import Littlewood.ReciprocalWitness
import Littlewood.LaurentLeading

namespace Littlewood

noncomputable section

open Polynomial
open scoped LaurentSeries

variable {F : Type*} [Field F]

theorem equal_center_reciprocal_order (a A : F) (hA : A ≠ 0) (h₂ : (2 : F) ≠ 0)
    (γ : F⸨X⸩) (hγ : γ ^ 2 = atInfinity ((X - C a) ^ 2 + C A))
    (hγ₀ : γ.coeff (-1) = 1) (hbelow : ∀ i < -1, γ.coeff i = 0) :
    reciprocalOrder γ (X - C a) = 1 := by
  let y := atInfinity (X - C a)
  have hy : y ≠ 0 := fun h => X_sub_C_ne_zero a (atInfinity_injective (h.trans (map_zero atInfinity).symm))
  have hγn : γ ≠ 0 := by intro e; simp [e] at hγ₀
  obtain ⟨hyd, hyl⟩ := shifted_variable_leading a
  obtain ⟨hγd, hγl⟩ := laurent_leadingCoeff_of_normalized γ hγ₀ hbelow
  have hplus : laurentDegree (y + γ) = 1 := by
    rw [← hyd]
    apply laurentDegree_add_of_matching y γ hy hγn (hyd.trans hγd.symm)
    rwa [hyl, hγl, one_add_one_eq_two]
  have hconst : -(HahnSeries.C (Γ := ℤ) A) ≠ 0 := neg_ne_zero.mpr (HahnSeries.C_ne_zero hA)
  have hprod : (y - γ) * (y + γ) = -HahnSeries.C A := by
    rw [map_add, map_pow, atInfinity_C] at hγ
    change γ ^ 2 = y ^ 2 + _ at hγ
    linear_combination -hγ
  have hprod₀ := hprod.trans_ne hconst
  have hym : y - γ ≠ 0 := (mul_ne_zero_iff.mp hprod₀).1
  have hyp : y + γ ≠ 0 := (mul_ne_zero_iff.mp hprod₀).2
  have hconstd : laurentDegree (-(HahnSeries.C (Γ := ℤ) A)) = 0 := by
    have e := atInfinity_degree (C (-A)) (C_ne_zero.mpr (neg_ne_zero.mpr hA))
    rw [natDegree_C, Nat.cast_zero] at e
    simpa only [atInfinity_C, map_neg] using e
  have hdiff : laurentDegree (y - γ) = -1 := by
    have e := laurentDegree_mul _ _ hym hyp
    rw [hprod, hconstd, hplus] at e
    omega
  have he : y / γ - atInfinity 1 = (y - γ) / γ := by rw [map_one, sub_div, div_self hγn]
  have hed : laurentDegree (y / γ - atInfinity 1) = -2 := by
    rw [he, laurentDegree_div _ _ hym hγn, hdiff, hγd]
    decide
  have hpart : polynomialPart (y / γ) = 1 := polynomialPart_eq_of_negative_error _ _ (by rw [hed]; decide)
  unfold reciprocalOrder
  change -laurentDegree (fractionalPart (y / γ)) - 1 = _
  rw [fractionalPart, hpart, hed]
  decide

/-- Exact order of the common-root witness after writing the radicand as
`(t-c)(t-c+d)`. The numerator exponent is `k+1` for `p^m=2k+1`. -/
theorem common_root_reciprocal_order {p : ℕ} [ExpChar F p] (m k : ℕ)
    (hQ : p ^ m = 2 * k + 1) (c d : F) (hd : d ≠ 0) (h₂ : (2 : F) ≠ 0)
    (γ : F⸨X⸩) (hγ : γ ^ 2 = atInfinity ((X - C c) * (X - C (c - d))))
    (hγ₀ : γ.coeff (-1) = 1) (hbelow : ∀ i < -1, γ.coeff i = 0) :
    reciprocalOrder γ ((X - C c) ^ (k + 1)) = k := by
  haveI : ExpChar F⸨X⸩ p := expChar_of_injective_ringHom (HahnSeries.C_injective (Γ := ℤ)) p
  let y := atInfinity (X - C c)
  let z := atInfinity (X - C (c - d))
  let e : F⸨X⸩ := HahnSeries.C d
  let x := y ^ (k + 1) / γ
  let P := (X - C (c - d)) ^ k
  have hγn : γ ≠ 0 := by intro h; simp [h] at hγ₀
  obtain ⟨hyd, hyl⟩ := shifted_variable_leading c
  obtain ⟨hzd, hzl⟩ := shifted_variable_leading (c - d)
  obtain ⟨hγd, hγl⟩ := laurent_leadingCoeff_of_normalized γ hγ₀ hbelow
  have hy : y ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mp (hyl ▸ one_ne_zero)
  have hz : z ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mp (hzl ▸ one_ne_zero)
  have he : e ≠ 0 := HahnSeries.C_ne_zero hd
  have hxn : x ≠ 0 := div_ne_zero (pow_ne_zero _ hy) hγn
  have hPn : z ^ k ≠ 0 := pow_ne_zero _ hz
  have hP : atInfinity P = z ^ k := map_pow _ _ _
  have hγsq : γ ^ 2 = y * z := by rw [hγ, map_mul]
  have hshift : z = y + e := by
    dsimp only [z, y, e]
    simp only [map_sub, atInfinity_C]
    ring
  have hxd : laurentDegree x = k := by
    dsimp only [x]
    rw [laurentDegree_div _ _ (pow_ne_zero _ hy) hγn, laurentDegree_pow, hyd, hγd]
    push_cast
    ring
  have hPd : laurentDegree (z ^ k) = k := by rw [laurentDegree_pow, hzd, mul_one]
  have hxl : x.leadingCoeff = 1 := by
    dsimp only [x]
    rw [laurent_leadingCoeff_div _ _ hγn, laurent_leadingCoeff_pow, hyl, hγl, one_pow, div_one]
  have hPl : (z ^ k).leadingCoeff = 1 := by rw [laurent_leadingCoeff_pow, hzl, one_pow]
  have hplus : laurentDegree (x + z ^ k) = k := by
    rw [← hxd]
    apply laurentDegree_add_of_matching _ _ hxn hPn (hxd.trans hPd.symm)
    rwa [hxl, hPl, one_add_one_eq_two]
  have hpower : (y ^ (k + 1)) ^ 2 = y ^ (p ^ m) * y := by
    rw [← pow_mul, ← pow_succ, hQ]
    congr 1
    omega
  have hxsq : x ^ 2 = y ^ (p ^ m) / z := by
    dsimp only [x]
    rw [div_pow, hγsq, hpower, div_eq_div_iff (mul_ne_zero hy hz) hz]
    ring
  have hpoly : (z ^ k) ^ 2 = z ^ (p ^ m) / z := by
    rw [eq_div_iff hz, ← pow_mul, ← pow_succ, hQ]
    congr 1
    omega
  have hres : x ^ 2 - (z ^ k) ^ 2 = -(e ^ (p ^ m)) / z := by
    rw [hxsq, hpoly, ← sub_div]
    have hs : z ^ p ^ m = y ^ p ^ m + e ^ p ^ m := by rw [hshift, add_pow_expChar_pow]
    rw [hs]; ring
  have hresd : laurentDegree (x ^ 2 - (z ^ k) ^ 2) = -1 := by
    have hconst : -(e ^ (p ^ m)) = atInfinity (C (-(d ^ (p ^ m)))) := by simp [e, atInfinity_C]
    have hconstd := atInfinity_degree (C (-(d ^ (p ^ m)))) (C_ne_zero.mpr (neg_ne_zero.mpr (pow_ne_zero _ hd)))
    rw [hres, laurentDegree_div _ _ (neg_ne_zero.mpr (pow_ne_zero _ he)) hz, hconst, hconstd, natDegree_C, hzd]
    decide
  have hnres : x ^ 2 - (z ^ k) ^ 2 ≠ 0 := by rw [hres]; exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ he)) hz
  have hnprod : (x - z ^ k) * (x + z ^ k) ≠ 0 := by
    rw [show (x - z ^ k) * (x + z ^ k) = x ^ 2 - (z ^ k) ^ 2 by ring]
    exact hnres
  have hed : laurentDegree (x - atInfinity P) = -(k : ℤ) - 1 := by
    rw [hP, polynomial_residual_degree _ _ (mul_ne_zero_iff.mp hnprod).1 (mul_ne_zero_iff.mp hnprod).2,
      hresd, hplus]
    ring
  have hpart : polynomialPart x = P := polynomialPart_eq_of_negative_error _ _ (by rw [hed]; omega)
  unfold reciprocalOrder
  rw [map_pow]
  change -laurentDegree (fractionalPart x) - 1 = _
  rw [fractionalPart, hpart, hed]
  ring

theorem equal_centers_reciprocal_witness (a A B : F)
    (hA : A ≠ 0) (hB : B ≠ 0) (h₂ : (2 : F) ≠ 0)
    (α β : F⸨X⸩) (hα : α ^ 2 = atInfinity ((X - C a) ^ 2 + C A))
    (hβ : β ^ 2 = atInfinity ((X - C a) ^ 2 + C B))
    (hα₀ : α.coeff (-1) = 1) (hβ₀ : β.coeff (-1) = 1)
    (hαb : ∀ i < -1, α.coeff i = 0) (hβb : ∀ i < -1, β.coeff i = 0) :
    ∃ P : F[X], 0 < P.natDegree ∧
      1 ≤ reciprocalOrder α P ∧ 1 ≤ reciprocalOrder β P ∧ 1 ≤ reciprocalScore α β P := by
  have ea := equal_center_reciprocal_order a A hA h₂ α hα hα₀ hαb
  have eb := equal_center_reciprocal_order a B hB h₂ β hβ hβ₀ hβb
  refine ⟨X - C a, by simp, by rw [ea], by rw [eb], ?_⟩
  simp [reciprocalScore, ea, eb]

theorem normalized_reciprocal_witness [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp : Odd p) (h₂ : (2 : F) ≠ 0) (A B : F) (hA : A ≠ 0) (hB : B ≠ 0)
    (α β : F⸨X⸩) (hα : α ^ 2 = atInfinity (X ^ 2 + C A))
    (hβ : β ^ 2 = atInfinity ((X - 1) ^ 2 + C B))
    (hα₀ : α.coeff (-1) = 1) (hβ₀ : β.coeff (-1) = 1)
    (hαb : ∀ i < -1, α.coeff i = 0) (hβb : ∀ i < -1, β.coeff i = 0) :
    ∃ P : F[X], 0 < P.natDegree ∧
      1 ≤ reciprocalOrder α P ∧ 1 ≤ reciprocalOrder β P ∧ 1 ≤ reciprocalScore α β P := by
  by_cases hR : resultant A B = 0
  · obtain ⟨c, hc, hc'⟩ := (resultant_eq_zero_iff A B h₂).mp hR
    have hc₀ : c ≠ 0 := by intro e; simp [e, hA] at hc
    have hc₁ : c - 1 ≠ 0 := by intro e; simp [e, hB] at hc'
    obtain ⟨k, hk⟩ := hp.pow (n := 2)
    have hpk : 3 ≤ p := by
      have := (Fact.out : p.Prime).two_le
      obtain ⟨j, hj⟩ := hp
      omega
    have hk₂ : 2 ≤ k := by nlinarith [sq_nonneg ((p : ℤ) - 3)]
    have ha : α ^ 2 = atInfinity ((X - C c) * (X - C (c - 2 * c))) := by
      rw [hα]
      congr 1
      have e : C (c ^ 2 + A) = (0 : F[X]) := by rw [hc, map_zero]
      rw [map_add, map_pow] at e
      simp only [map_sub, map_mul, map_ofNat]
      linear_combination e
    have hb : β ^ 2 = atInfinity ((X - C c) * (X - C (c - 2 * (c - 1)))) := by
      rw [hβ]
      congr 1
      have e : C ((c - 1) ^ 2 + B) = (0 : F[X]) := by rw [hc', map_zero]
      rw [map_add, map_pow, map_sub, map_one] at e
      simp only [map_sub, map_mul, map_ofNat, map_one]
      linear_combination e
    have ea := common_root_reciprocal_order 2 k hk c (2 * c) (mul_ne_zero h₂ hc₀) h₂ α ha hα₀ hαb
    have eb := common_root_reciprocal_order 2 k hk c (2 * (c - 1)) (mul_ne_zero h₂ hc₁) h₂ β hb hβ₀ hβb
    let P := (X - C c) ^ (k + 1)
    have eP : P.natDegree = k + 1 := by simp [P, natDegree_pow]
    refine ⟨P, by omega, ?_, ?_, ?_⟩
    · change 1 ≤ reciprocalOrder α ((X - C c) ^ (k + 1))
      rw [ea]; omega
    · change 1 ≤ reciprocalOrder β ((X - C c) ^ (k + 1))
      rw [eb]; omega
    · unfold reciprocalScore
      rw [eP]
      change 1 ≤ reciprocalOrder α ((X - C c) ^ (k + 1)) + reciprocalOrder β ((X - C c) ^ (k + 1)) - _
      rw [ea, eb]
      omega
  · exact coprime_reciprocal_witness hp h₂ A B hA hB hR α β hα hβ hα₀ hαb hβ₀

end
end Littlewood
