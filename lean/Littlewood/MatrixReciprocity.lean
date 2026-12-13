import Littlewood.Sections
import Littlewood.Reciprocity

namespace Littlewood

open Matrix

noncomputable section

variable {F : Type*} [Field F]

def digitMatrix (p : ℤ) (T : ℤ → F) (r : ℤ) : Matrix (Fin 2) (Fin 2) F :=
  !![T r, T (r - 1); T (p + r), T (p + (r - 1))]

def reversalMatrix (c : F) : Matrix (Fin 2) (Fin 2) F := !![0, 1; c, 0]

theorem digit_matrix_reciprocity (p r : ℤ) (c : F) (hc : c ≠ 0) (T : ℤ → F)
    (hT : ∀ i : ℤ, T (2 * p - 2 - i) = c ^ (p - 1 - i) * T i) :
    digitMatrix p T (p - 1 - r) =
      c ^ (-r - 1) • (reversalMatrix (c ^ p) * digitMatrix p T r * reversalMatrix c) := by
  have e (a b : ℤ) (x : F) :
      c ^ a * (c ^ b * x) = c ^ (a + b) * x := by
    rw [← mul_assoc, ← zpow_add₀ hc]
  have ec (a : ℤ) (x : F) : c ^ a * (c * x) = c ^ (a + 1) * x := by
    simpa only [zpow_one] using e a 1 x
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [digitMatrix, reversalMatrix, smul_eq_mul]
  · rw [show p - 1 - r = 2 * p - 2 - (p + (r - 1)) by omega, hT]
    rw [mul_comm (T (p + (r - 1))) c, ec]
    congr 2
    omega
  · rw [show p - 1 - r - 1 = 2 * p - 2 - (p + r) by omega, hT]
    congr 2
    omega
  · rw [show p + (p - 1 - r) = 2 * p - 2 - (r - 1) by omega, hT]
    rw [mul_assoc, mul_comm (T (r - 1)) c, ec, e]
    congr 2
    omega
  · rw [show p + (p - 1 - r - 1) = 2 * p - 2 - r by omega, hT, e]
    congr 2
    omega

theorem digit_int_reciprocity (p : ℕ) (hp : Odd p) (A B : F) (hA : A ≠ 0) (i : ℤ) :
    intCoeff (digitPolynomial p A B) (2 * (p : ℤ) - 2 - i) =
      (-A) ^ ((p : ℤ) - 1 - i) * intCoeff (digitPolynomial p A B) i := by
  let T := digitPolynomial p A B
  change intCoeff T (2 * (p : ℤ) - 2 - i) = (-A) ^ ((p : ℤ) - 1 - i) * intCoeff T i
  have hdeg : T.natDegree = 2 * p - 2 := digitPolynomial_natDegree p hp A B hA
  have hp₀ : 1 ≤ p := hp.pos
  by_cases hi : 0 ≤ i
  · by_cases hi' : i ≤ 2 * (p : ℤ) - 2
    · obtain ⟨k, hk⟩ := hp
      have hn : ((p - 1) / 2) = k := by omega
      have ei := Int.toNat_of_nonneg hi
      have ej : 2 * (p : ℤ) - 2 - i = ((k * 4 - i.toNat : ℕ) : ℤ) := by omega
      have er : i.toNat ≤ k * 4 := by omega
      have hT : T = quartic A B ^ k := by simp only [T, digitPolynomial, hn]
      have hc : -A ≠ 0 := neg_ne_zero.mpr hA
      have e₀ : (-A) ^ ((p : ℤ) - 1) = A ^ (2 * k) := by
        rw [show (p : ℤ) - 1 = ((2 * k : ℕ) : ℤ) by omega, zpow_natCast,
          pow_mul, pow_mul, show (-A) ^ 2 = A ^ 2 by ring]
      rw [ej, ← ei, Int.toNat_natCast, intCoeff_natCast, intCoeff_natCast, hT,
        quartic_power_reciprocity A B hA k i.toNat er, zpow_sub₀ hc, e₀,
        zpow_natCast, inv_pow, div_eq_mul_inv]
    · rw [intCoeff_above_degree T i (by omega), mul_zero, intCoeff, if_neg (by omega)]
  · rw [intCoeff_above_degree T _ (by omega), intCoeff, if_neg hi, mul_zero]

theorem quartic_digit_matrix_reciprocity (p : ℕ) (hp : Odd p) (A B : F)
    (hA : A ≠ 0) (r : ℤ) :
    digitMatrix p (intCoeff (digitPolynomial p A B)) ((p : ℤ) - 1 - r) =
      (-A) ^ (-r - 1) •
        (reversalMatrix ((-A) ^ p) * digitMatrix p (intCoeff (digitPolynomial p A B)) r *
          reversalMatrix (-A)) := by
  rw [← zpow_natCast]
  exact digit_matrix_reciprocity p r (-A) (neg_ne_zero.mpr hA) _
    (digit_int_reciprocity p hp A B hA)

end

end Littlewood
