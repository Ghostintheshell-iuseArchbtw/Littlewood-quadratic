import Mathlib

namespace Littlewood

open Polynomial

noncomputable section

variable {F : Type*} [Field F]

/-- Divisibility constraints at the two centers in the specialization
(A=B=0) have trivial kernel on polynomials of degree below (a+b). -/
theorem specialized_constraints_kernel (P : F[X]) (a b : ℕ)
    (hn : P.natDegree < a + b) (ha : X ^ a ∣ P) (hb : (X - 1) ^ b ∣ P) : P = 0 := by
  by_contra hP
  have hc : IsCoprime (X : F[X]) (X - 1) :=
    ⟨1, -1, by ring⟩
  have hd : X ^ a * (X - 1) ^ b ∣ P := hc.pow.mul_dvd ha hb
  have h := natDegree_le_of_dvd hd hP
  have hn₁ : (X - 1 : F[X]) ≠ 0 := by simpa only [C_1] using (X_sub_C_ne_zero (1 : F))
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hn₁),
    natDegree_pow, natDegree_pow, natDegree_X, show (X - 1 : F[X]).natDegree = 1 by exact natDegree_X_sub_C (1 : F),
    mul_one, mul_one] at h
  exact (not_le_of_gt hn) h

/-- The two sequences satisfy the same Dickson recurrence. The first is
the normalized symmetric power and the second is its divided difference. -/
def dicksonPair (A : F) : ℕ → F[X] × F[X]
  | 0 => (1, 0)
  | 1 => (X, 1)
  | n + 2 =>
    (2 * X * (dicksonPair A (n + 1)).1 + C A * (dicksonPair A n).1,
     2 * X * (dicksonPair A (n + 1)).2 + C A * (dicksonPair A n).2)

theorem dickson_remainder {E : Type*} [Field E] (i : F →+* E) (t γ A : E) (a : F)
    (ha : i a = A) (hγ : γ ^ 2 = t ^ 2 + A) (n : ℕ) :
    (dicksonPair a n).1.eval₂ i t - γ * (dicksonPair a n).2.eval₂ i t = (t - γ) ^ n := by
  have hquadratic : (t - γ) ^ 2 = 2 * t * (t - γ) + A := by
    linear_combination hγ
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | (_ | n)
    · simp [dicksonPair]
    · simp [dicksonPair]
    · have hn := ih n (by omega)
      have hn' := ih (n + 1) (by omega)
      simp only [dicksonPair, eval₂_add, eval₂_mul, eval₂_X, eval₂_C,
        eval₂_ofNat, ha]
      linear_combination 2 * t * hn' + A * hn - (t - γ) ^ n * hquadratic

end

end Littlewood
