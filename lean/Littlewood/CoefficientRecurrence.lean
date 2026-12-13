import Littlewood.Differential

namespace Littlewood

noncomputable section

open Polynomial

variable {F : Type*} [Field F]

theorem dop_add_radicand (D E f : F[X]) : dop (D + E) f = dop D f + dop E f := by
  simp only [dop, derivative_add]
  ring

theorem coeff_dop_monomial (f : F[X]) (d : F) (j n : ℕ) :
    (dop (C d * X ^ j) f).coeff n = (2 * ((n : F) + 1) - (j : F)) * d *
      intCoeff f ((n : ℤ) + 1 - j) := by
  unfold dop
  rw [derivative_C_mul_X_pow]
  have e₁ : C (2 : F) * (C d * X ^ j) * derivative f =
      C (2 * d) * (X ^ j * derivative f) := by simp only [map_mul]; ring
  rw [e₁, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul']
  rcases j with _ | j
  · have e : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by omega
    simp only [Nat.zero_le, if_true, tsub_zero, coeff_derivative, Nat.cast_zero, mul_zero,
      sub_zero, e, intCoeff_natCast]
    ring
  · have e : ((n : ℤ) + 1 - (j + 1 : ℕ)) = (n : ℤ) - j := by omega
    rw [e]
    by_cases hj : j + 1 ≤ n
    · have hj' : j ≤ n := by omega
      have ee : (n : ℤ) - j = ((n - j : ℕ) : ℤ) := by omega
      have eₙ : n - (j + 1) + 1 = n - j := by omega
      have ec : ((n - j : ℕ) : F) = (n : F) - j := Nat.cast_sub hj'
      have ec' : ((n - (j + 1) : ℕ) : F) + 1 = (n : F) - j := by
        rw [← Nat.cast_succ, show (n - (j + 1)).succ = n - j by omega, ec]
      rw [if_pos hj, Nat.add_sub_cancel, if_pos hj', coeff_derivative, eₙ, ee, intCoeff_natCast, ec']
      simp only [Nat.cast_succ]
      ring
    · by_cases h : j ≤ n
      · have eq : j = n := by omega
        subst j
        simp only [if_neg hj, Nat.add_sub_cancel, le_refl, if_true, tsub_self, sub_self,
          mul_zero, zero_add, intCoeff, Int.toNat_zero, Nat.cast_succ]
        ring
      · have hh : ¬0 ≤ (n : ℤ) - j := by omega
        simp only [if_neg hj, Nat.add_sub_cancel, if_neg h, intCoeff, if_neg hh, mul_zero, add_zero]

/-- The coefficient of the differential operator at degree `r - 1`, written
with zero coefficients at negative indices. -/
def quarticRecurrence (A B : F) (r : ℤ) (f : ℤ → F) : F :=
  (2 * (r : F)) * f r + (2 * (r : F) - 1) * (-4) * f (r - 1) +
    (2 * (r : F) - 2) * (4 - 2 * A + 4 * B) * f (r - 2) +
    (2 * (r : F) - 3) * (4 * A) * f (r - 3) +
    (2 * (r : F) - 4) * (A ^ 2) * f (r - 4)

theorem coeff_dop_quartic (A B : F) (f : F[X]) (n : ℕ) :
    (dop (quartic A B) f).coeff n = quarticRecurrence A B ((n : ℤ) + 1) (intCoeff f) := by
  rw [quartic_expand]
  nth_rw 1 [show (X : F[X]) = X ^ (1 : ℕ) by simp]
  nth_rw 1 [show (1 : F[X]) = C (1 : F) * X ^ (0 : ℕ) by simp]
  simp only [dop_add_radicand, coeff_add, coeff_dop_monomial, quarticRecurrence, Int.cast_add,
    Int.cast_natCast, Int.cast_one]
  norm_num

theorem digit_coefficient_recurrence {p : ℕ} [CharP F p] (hp : Odd p) (A B : F)
    (r : ℤ) (hr : 0 < r) : quarticRecurrence A B r (intCoeff (digitPolynomial p A B)) = 0 := by
  let n := (r - 1).toNat
  have e : r = (n : ℤ) + 1 := by dsimp [n]; omega
  rw [e, ← coeff_dop_quartic, dop_digitPolynomial hp, coeff_zero]

def normalizedColumnCoeff (p : ℕ) (T : F[X]) (i : ℤ) : F :=
  (intCoeff T ((p : ℤ) + i) - intCoeff T p * intCoeff T i) / intCoeff T ((p : ℤ) - 1)

theorem normalized_coefficient_recurrence {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp : Odd p) (A B : F) (r : ℤ) (hr : 0 < r)
    (hH : intCoeff (digitPolynomial p A B) ((p : ℤ) - 1) ≠ 0) :
    quarticRecurrence A B r (normalizedColumnCoeff p (digitPolynomial p A B)) = 0 := by
  have hT := digit_coefficient_recurrence hp A B r hr
  have hU := digit_coefficient_recurrence hp A B ((p : ℤ) + r) (by omega)
  have hcast : (((p : ℤ) + r : ℤ) : F) = (r : F) := by simp
  unfold quarticRecurrence at hT hU ⊢
  rw [hcast] at hU
  simp only [add_sub_assoc] at hU
  simp only [normalizedColumnCoeff]
  field_simp [hH]
  linear_combination hU - intCoeff (digitPolynomial p A B) p * hT

theorem normalized_compatibility_determinant (p : ℕ) (T : F[X]) (A a s : F) (r : ℤ)
    (hH : intCoeff T ((p : ℤ) - 1) ≠ 0)
    (h : initialColumn p T A r =
      scale a (columnMap (column p T (r - 1)) (column p T (r - 2)) (1, s))) :
    let t := intCoeff T
    let V := normalizedColumnCoeff p T
    (t r + A * t (r - 2)) * (V (r - 1) + s * V (r - 2)) -
      (t (r - 1) + s * t (r - 2)) * (V r + A * V (r - 2)) = 0 := by
  dsimp only
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [initialColumn, scale, columnMap, column, one_mul] at h₁ h₂
  have hV : normalizedColumnCoeff p T r + A * normalizedColumnCoeff p T (r - 2) =
      a * (normalizedColumnCoeff p T (r - 1) + s * normalizedColumnCoeff p T (r - 2)) := by
    simp only [normalizedColumnCoeff]
    field_simp [hH]
    linear_combination h₂ - intCoeff T p * h₁
  rw [h₁, hV]
  ring

end
end Littlewood
