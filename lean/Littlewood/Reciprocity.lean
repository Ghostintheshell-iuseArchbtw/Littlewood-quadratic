import Littlewood.Quartic

namespace Littlewood

open Polynomial

noncomputable section

variable {F : Type*} [Field F]

def rescaleVariable (a : F) : F[X] →+* F[X] := Polynomial.compRingHom (C a * X)

theorem rescaleVariable_monomial (a b : F) (n : ℕ) :
    rescaleVariable a (C b * X ^ n) = C (b * a ^ n) * X ^ n := by
  rw [rescaleVariable]
  change (C b * X ^ n).comp (C a * X) = _
  simp only [mul_comp, pow_comp, C_comp, X_comp, mul_pow, ← map_pow]
  rw [← mul_assoc, ← map_mul]

theorem coeff_rescaleVariable (a : F) (T : F[X]) (n : ℕ) :
    (rescaleVariable a T).coeff n = T.coeff n * a ^ n := by
  induction T using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, coeff_add, hP, hQ, coeff_add, add_mul]
  | monomial i b =>
    rw [← C_mul_X_pow_eq_monomial, rescaleVariable_monomial,
      coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with hi
    · rw [hi]
    · rw [zero_mul]

theorem quartic_reflect (A B : F) (hA : A ≠ 0) :
    reflect 4 (quartic A B) = C (A ^ 2) * rescaleVariable ((-A)⁻¹) (quartic A B) := by
  let b₂ := 4 - 2 * A + 4 * B
  have hD : quartic A B = 1 + C (-4) * X + C b₂ * X ^ 2 +
      C (4 * A) * X ^ 3 + C (A ^ 2) * X ^ 4 := quartic_expand A B
  have hr₀ : reflect 4 (1 : F[X]) = X ^ 4 := by
    simpa only [C_1, one_mul] using (reflect_C (1 : F) 4)
  have hr₁ : reflect 4 (C (-4 : F) * X) = C (-4) * X ^ 3 := by
    simpa only [pow_one] using (reflect_C_mul_X_pow (R := F) 4 1 (c := -4))
  have hr₂ : rescaleVariable ((-A)⁻¹) (C (-4 : F) * X) =
      C (-4 * (-A)⁻¹) * X := by
    simpa only [pow_one] using rescaleVariable_monomial ((-A)⁻¹) (-4) 1
  rw [hD]
  simp only [reflect_add, hr₀, hr₁, reflect_C_mul_X_pow,
    show revAt 4 2 = 2 from rfl, show revAt 4 3 = 1 from rfl,
    show revAt 4 4 = 0 from rfl, pow_zero, pow_one, mul_one,
    map_add, map_one, hr₂, rescaleVariable_monomial, mul_add, ← mul_assoc, ← map_mul]
  have e₁ : A ^ 2 * -4 * (-A)⁻¹ = 4 * A := by field_simp
  have e₂ : A ^ 2 * (b₂ * ((-A)⁻¹) ^ 2) = b₂ := by field_simp
  have e₃ : A ^ 2 * (4 * (A * ((-A)⁻¹) ^ 3)) = -4 := by field_simp
  have e₄ : A ^ 2 * (A ^ 2 * ((-A)⁻¹) ^ 4) = 1 := by field_simp
  simp only [mul_assoc] at e₁
  simp only [mul_assoc, e₁, e₂, e₃, e₄, C_1, one_mul]
  ring

theorem reflect_pow_of_le {T : F[X]} {d : ℕ} (h : T.natDegree ≤ d) (k : ℕ) :
    reflect (k * d) (T ^ k) = (reflect d T) ^ k := by
  induction k with
  | zero =>
    rw [Nat.zero_mul, pow_zero, pow_zero, ← C_1, reflect_C]
    simp
  | succ k ih =>
    rw [Nat.succ_mul, pow_succ, reflect_mul _ _ (natDegree_pow_le_of_le k h) h, ih, pow_succ]

theorem quartic_power_reciprocity (A B : F) (hA : A ≠ 0) (k i : ℕ) (hi : i ≤ k * 4) :
    ((quartic A B) ^ k).coeff (k * 4 - i) =
      A ^ (2 * k) * ((-A)⁻¹) ^ i * ((quartic A B) ^ k).coeff i := by
  rw [← revAt_le hi, ← coeff_reflect, reflect_pow_of_le (quartic_natDegree_le A B),
    quartic_reflect A B hA, mul_pow, ← map_pow, ← pow_mul, ← map_pow,
    coeff_C_mul, coeff_rescaleVariable]
  ring

theorem weighted_power_reciprocity (A B : F) (hA : A ≠ 0) (k i : ℕ)
    (hi : i ≤ k * 4 + 2) :
    ((1 + C A * X ^ 2) * (quartic A B) ^ k).coeff (k * 4 + 2 - i) =
      A ^ (2 * k + 1) * ((-A)⁻¹) ^ i *
        ((1 + C A * X ^ 2) * (quartic A B) ^ k).coeff i := by
  have hn : (1 + C A * X ^ 2).natDegree ≤ 2 := by
    have he : (1 : F[X]).natDegree ≤ 2 := by simp
    simpa using natDegree_add_le_of_le he (natDegree_C_mul_X_pow_le A 2)
  have hn' : reflect 2 (1 + C A * X ^ 2) =
      C A * rescaleVariable ((-A)⁻¹) (1 + C A * X ^ 2) := by
    have e : reflect 2 (1 : F[X]) = X ^ 2 := by
      simpa only [C_1, one_mul] using reflect_C (1 : F) 2
    have hf : A * (A * ((-A)⁻¹) ^ 2) = 1 := by field_simp
    simp only [reflect_add, e, reflect_C_mul_X_pow, show revAt 2 2 = 0 from rfl,
      pow_zero, mul_one, map_add, map_one, rescaleVariable_monomial, mul_add,
      ← mul_assoc, ← map_mul]
    rw [mul_assoc A A, hf, C_1, one_mul, add_comm]
  conv_lhs =>
    rw [mul_comm (1 + C A * X ^ 2), ← revAt_le hi, ← coeff_reflect,
      reflect_mul _ _ (natDegree_pow_le_of_le k (quartic_natDegree_le A B)) hn,
      reflect_pow_of_le (quartic_natDegree_le A B), quartic_reflect A B hA, hn']
  rw [mul_pow, ← map_pow, ← pow_mul, ← map_pow]
  have e :
      (C (A ^ (2 * k)) * rescaleVariable ((-A)⁻¹) (quartic A B ^ k)) *
          (C A * rescaleVariable ((-A)⁻¹) (1 + C A * X ^ 2)) =
        C (A ^ (2 * k + 1)) *
           rescaleVariable ((-A)⁻¹) ((1 + C A * X ^ 2) * quartic A B ^ k) := by
    simp only [pow_succ, map_mul]
    ring
  rw [e, coeff_C_mul, coeff_rescaleVariable]
  ring

end

end Littlewood
