import Mathlib

namespace Littlewood

open Polynomial

variable {F : Type*} [Field F]

noncomputable def quartic (A B : F) : F[X] :=
  (1 - C 2 * X - C A * X ^ 2) ^ 2 + C (4 * B) * X ^ 2

def resultant (A B : F) : F := 1 + 2 * (A + B) + (A - B) ^ 2

theorem resultant_eq_zero_iff (A B : F) (h₂ : (2 : F) ≠ 0) :
    resultant A B = 0 ↔ ∃ z : F, z ^ 2 + A = 0 ∧ (z - 1) ^ 2 + B = 0 := by
  have id₁ : resultant A B = (1 + B - A) ^ 2 + 4 * A := by
    unfold resultant
    ring
  rw [id₁]
  constructor
  · intro h
    refine ⟨(1 + B - A) / 2, ?_, ?_⟩
    · field_simp
      linear_combination h
    · field_simp
      linear_combination h
  · rintro ⟨z, hz, hz'⟩
    have e : 1 + B - A = 2 * z := by linear_combination hz' - hz
    rw [e]
    linear_combination 4 * hz

theorem eval_quartic (A B x : F) :
    (quartic A B).eval x = (1 - 2 * x - A * x ^ 2) ^ 2 + 4 * B * x ^ 2 := by
  simp [quartic]

theorem quartic_change (A B x : F) (h₂ : (2 : F) ≠ 0) (hx : x ≠ 0) :
    (quartic A B).eval x = 4 * x ^ 2 * ((((1 - A * x ^ 2) / (2 * x)) - 1) ^ 2 + B) := by
  rw [eval_quartic]
  field_simp
  ring

theorem quartic_derivative_identity (A B x : F) :
    x * (quartic A B).derivative.eval x - 2 * (quartic A B).eval x =
      -2 * (1 - 2 * x - A * x ^ 2) * (1 + A * x ^ 2) := by
  rw [eval_quartic]
  simp [quartic, derivative_pow]
  ring

theorem repeated_quartic_root_iff (A B : F) (h₂ : (2 : F) ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) :
    (∃ x : F, (quartic A B).eval x = 0 ∧ (quartic A B).derivative.eval x = 0) ↔
      resultant A B = 0 := by
  rw [resultant_eq_zero_iff A B h₂]
  constructor
  · rintro ⟨x, hx, hx'⟩
    have hx₀ : x ≠ 0 := by
      rintro rfl
      simp [eval_quartic] at hx
    have h4 : (4 : F) ≠ 0 := by
      rw [show (4 : F) = 2 * 2 by ring]
      exact mul_ne_zero h₂ h₂
    have hq : 1 - 2 * x - A * x ^ 2 ≠ 0 := by
      intro e
      rw [eval_quartic, e, zero_pow (by decide : 2 ≠ 0), zero_add] at hx
      exact mul_ne_zero (mul_ne_zero h4 hB) (pow_ne_zero _ hx₀) hx
    have he : 1 + A * x ^ 2 = 0 := by
      have h := quartic_derivative_identity A B x
      rw [hx, hx', mul_zero, mul_zero, sub_zero, eq_comm] at h
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (neg_ne_zero.mpr h₂) hq)
    have hAx : A * x ^ 2 = -1 := by linear_combination he
    have hz : (1 - A * x ^ 2) / (2 * x) = x⁻¹ := by
      rw [hAx]
      field_simp
      ring
    refine ⟨x⁻¹, ?_, ?_⟩
    · field_simp
      linear_combination he
    · rw [quartic_change A B x h₂ hx₀, hz] at hx
      exact (mul_eq_zero.mp hx).resolve_left (mul_ne_zero h4 (pow_ne_zero _ hx₀))
  · rintro ⟨z, hz, hz'⟩
    have hz₀ : z ≠ 0 := by
      rintro rfl
      exact hA (by simpa using hz)
    have he : 1 + A * (z⁻¹) ^ 2 = 0 := by
      field_simp
      linear_combination hz
    have hz₁ : (1 - A * (z⁻¹) ^ 2) / (2 * z⁻¹) = z := by
      field_simp
      linear_combination -hz
    have hx : (quartic A B).eval z⁻¹ = 0 := by
      rw [quartic_change A B _ h₂ (inv_ne_zero hz₀), hz₁, hz', mul_zero]
    refine ⟨z⁻¹, hx, ?_⟩
    have h := quartic_derivative_identity A B z⁻¹
    rw [hx, he, mul_zero, sub_zero, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hz₀)

theorem quartic_separable_iff (A B : F) (h₂ : (2 : F) ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) :
    (quartic A B).Separable ↔ resultant A B ≠ 0 := by
  classical
  let i := algebraMap F (AlgebraicClosure F)
  have hn : quartic A B ≠ 0 := by
    intro e
    have h := congrArg (Polynomial.eval 0) e
    simp [eval_quartic] at h
  rw [← nodup_aroots_iff_of_splits (K := AlgebraicClosure F) hn (IsAlgClosed.splits_codomain _)]
  change ((quartic A B).map i).roots.Nodup ↔ _
  have hm : (quartic A B).map i = quartic (i A) (i B) := by
    simp only [quartic, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_one, Polynomial.map_C, Polynomial.map_X,
      map_ofNat, map_mul]
    rw [show (2 : F[X]) = (2 : ℕ) by rfl, Polynomial.map_natCast,
      show (4 : F[X]) = (4 : ℕ) by rfl, Polynomial.map_natCast]
    norm_num
  have hn' : (quartic A B).map i ≠ 0 := map_ne_zero hn
  rw [hm] at hn' ⊢
  simp only [Multiset.nodup_iff_count_le_one, count_roots, ← not_lt]
  have hiR : (resultant (i A) (i B) ≠ 0) ↔ resultant A B ≠ 0 := by
    have h : resultant (i A) (i B) = i (resultant A B) := by simp only [resultant, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
    rw [h, ← map_zero i, i.injective.ne_iff]
  have hi₂ : (2 : AlgebraicClosure F) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using i.injective.ne h₂
  have hiA : i A ≠ 0 := by rw [← map_zero i]; exact i.injective.ne hA
  have hiB : i B ≠ 0 := by rw [← map_zero i]; exact i.injective.ne hB
  rw [← not_exists]
  simp only [one_lt_rootMultiplicity_iff_isRoot hn', IsRoot.def]
  exact (not_congr (repeated_quartic_root_iff (i A) (i B) hi₂ hiA hiB)).trans hiR

theorem quartic_squarefree_iff [PerfectField F] (A B : F) (h₂ : (2 : F) ≠ 0)
    (hA : A ≠ 0) (hB : B ≠ 0) :
    Squarefree (quartic A B) ↔ resultant A B ≠ 0 :=
  PerfectField.separable_iff_squarefree.symm.trans (quartic_separable_iff A B h₂ hA hB)

theorem quartic_expand (A B : F) :
    quartic A B = 1 + C (-4) * X + C (4 - 2 * A + 4 * B) * X ^ 2 +
      C (4 * A) * X ^ 3 + C (A ^ 2) * X ^ 4 := by
  simp only [quartic, map_add, map_mul, map_sub, map_neg, map_pow, map_ofNat]
  ring

theorem quartic_natDegree_le (A B : F) : (quartic A B).natDegree ≤ 4 := by
  rw [quartic_expand]
  have h₀ : (1 : F[X]).natDegree ≤ 4 := by simp
  have h₁ : (C (-4 : F) * X).natDegree ≤ 4 := by
    simpa using (natDegree_C_mul_X_pow_le (-4 : F) 1).trans (by decide : 1 ≤ 4)
  have h₂ := (natDegree_C_mul_X_pow_le (4 - 2 * A + 4 * B) 2).trans (by decide : 2 ≤ 4)
  have h₃ := (natDegree_C_mul_X_pow_le (4 * A) 3).trans (by decide : 3 ≤ 4)
  have h₄ := natDegree_C_mul_X_pow_le (A ^ 2) 4
  simpa only [max_self] using
    natDegree_add_le_of_le (natDegree_add_le_of_le (natDegree_add_le_of_le
      (natDegree_add_le_of_le h₀ h₁) h₂) h₃) h₄

theorem quartic_natDegree (A B : F) (hA : A ≠ 0) : (quartic A B).natDegree = 4 := by
  apply le_antisymm (quartic_natDegree_le A B)
  apply le_natDegree_of_ne_zero
  simpa only [quartic_expand, Polynomial.coeff_add, Polynomial.coeff_one, coeff_C_mul_X_pow,
    coeff_C_mul_X, if_neg (by decide : (4 : ℕ) ≠ 0), if_neg (by decide : (4 : ℕ) ≠ 1),
    if_neg (by decide : (4 : ℕ) ≠ 2), if_neg (by decide : (4 : ℕ) ≠ 3),
    if_pos rfl, zero_add] using pow_ne_zero 2 hA

theorem quartic_coeff_zero (A B : F) : (quartic A B).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_quartic]; simp

end Littlewood
