import Mathlib

namespace Littlewood

section PolynomialIdentities

variable {R : Type*} [CommRing R] {p : ℕ} [ExpChar R p]

theorem reciprocal_frobenius_decomposition (M γ D P E : R) (m k : ℕ)
    (hQ : p ^ m = 2 * k + 1) (hγ : γ ^ 2 = D) (hM : M = γ * (P + E)) :
    M ^ p ^ m = γ * (D ^ k * P ^ p ^ m + D ^ k * E ^ p ^ m) := by
  rw [hM, mul_pow, add_pow_expChar_pow, mul_add]
  have hpow : γ ^ p ^ m = γ * D ^ k := by
    rw [hQ, pow_succ, pow_mul, hγ, mul_comm]
  rw [hpow]
  ring

theorem radical_frobenius_decomposition (M γ D P E : R) (m k : ℕ)
    (hQ : p ^ m = 2 * k + 1) (hγ : γ ^ 2 = D) (hM : M = γ * (P + E)) :
    M ^ p ^ m * γ = D ^ (k + 1) * P ^ p ^ m + D ^ (k + 1) * E ^ p ^ m := by
  rw [reciprocal_frobenius_decomposition M γ D P E m k hQ hγ hM,
    show γ * (D ^ k * P ^ p ^ m + D ^ k * E ^ p ^ m) * γ =
      γ ^ 2 * (D ^ k * P ^ p ^ m + D ^ k * E ^ p ^ m) by ring,
    hγ, pow_succ]
  ring

theorem shared_square_residual (S H : R) (m k : ℕ) (hQ : p ^ m = 2 * k + 1) :
    (((S ^ 2 + H) ^ (k + 1)) ^ 2 - (S ^ 2 + H) * (S ^ p ^ m) ^ 2) =
      (S ^ 2 + H) * H ^ p ^ m := by
  have hpow : ((S ^ 2 + H) ^ (k + 1)) ^ 2 = (S ^ 2 + H) * (S ^ 2 + H) ^ p ^ m := by
    rw [← pow_mul, ← pow_succ', hQ]
    congr 1
    omega
  have hpw : (S ^ 2) ^ p ^ m = (S ^ p ^ m) ^ 2 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [hpow, add_pow_expChar_pow, hpw]
  ring

theorem common_factor_residual (S H : R) (m k : ℕ) (hQ : p ^ m = 2 * k + 1) :
    ((S + H) ^ (k + 1)) ^ 2 - (S * (S + H)) * (S ^ k) ^ 2 =
      (S + H) * H ^ p ^ m := by
  have e (x : R) : ((x ^ (k + 1)) ^ 2) = x * x ^ p ^ m := by
    rw [← pow_mul, ← pow_succ', hQ]
    congr 1
    omega
  have hs : S * (S ^ k) ^ 2 = S ^ p ^ m := by
    rw [← pow_mul, ← pow_succ', hQ]
    congr 1
    omega
  rw [e, add_pow_expChar_pow, show S * (S + H) * (S ^ k) ^ 2 =
    (S + H) * (S * (S ^ k) ^ 2) by ring, hs]
  ring

theorem common_numerator_residual (D U V C W : R) (m k : ℕ)
    (hC : C = W * U) (hQ : p ^ m = 2 * k + 1) :
    ((W ^ p ^ m * D ^ (k + 1) * V ^ p ^ m) ^ 2) - D * (C ^ p ^ m) ^ 2 =
      D * (W ^ p ^ m) ^ 2 * (D * V ^ 2 - U ^ 2) ^ p ^ m := by
  have e : (D ^ (k + 1)) ^ 2 = D * D ^ p ^ m := by
    rw [← pow_mul, ← pow_succ', hQ]
    congr 1
    omega
  have hpw (x : R) : (x ^ 2) ^ p ^ m = (x ^ p ^ m) ^ 2 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  simp only [hC, mul_pow, e, sub_pow_expChar_pow, hpw]
  ring

end PolynomialIdentities

/-- The score recurrence uses rationals because the LCM can have odd degree. -/
theorem bootstrap_recurrence {p c₀ : ℚ} (hp : 0 ≤ p) (L : ℕ → ℚ)
    (hstep : ∀ k, L (k + 1) ≤ p * L k + (p - 1) * c₀) (k : ℕ) :
    L k + c₀ ≤ p ^ k * (L 0 + c₀) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_left ih hp
    rw [pow_succ]
    linarith [hstep k]

theorem bootstrap_degrees {p d : ℚ} (n : ℕ → ℚ)
    (hstep : ∀ k, n (k + 1) = p * n k + (p - 1) * d / 2) (k : ℕ) :
    n k = (n 0 + d / 2) * p ^ k - d / 2 := by
  induction k with
  | zero => ring
  | succ k ih => rw [hstep, ih, pow_succ]; ring

theorem gamma_individual_threshold (h₁ h₂ r₁ r₂ ell : ℤ)
    (hh₁ : h₁ ≤ ell) (hh₂ : h₂ ≤ ell) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hGamma : 0 < 2 * h₁ + 2 * h₂ - r₁ - r₂ - 3 * ell) :
    ell - 2 * h₁ + r₁ < 0 ∧ ell - 2 * h₂ + r₂ < 0 := by omega

end Littlewood
