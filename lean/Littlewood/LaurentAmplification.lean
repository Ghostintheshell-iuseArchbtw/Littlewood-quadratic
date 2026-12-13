import Littlewood.Amplification
import Littlewood.Laurent

namespace Littlewood

open scoped Polynomial LaurentSeries

noncomputable section

variable {F : Type*} [Field F] {p : ℕ} [ExpChar F p]

theorem atInfinity_ne_zero {P : F[X]} (hP : P ≠ 0) : atInfinity P ≠ 0 := by
  intro e
  have hc := congrArg (fun x : F⸨X⸩ => x.coeff (-(P.natDegree : ℤ))) e
  change (atInfinity P).coeff (-(P.natDegree : ℤ)) = 0 at hc
  rw [atInfinity_coeff, if_pos (neg_nonpos.mpr (Int.natCast_nonneg _)), neg_neg,
    Int.toNat_natCast, Polynomial.coeff_natDegree] at hc
  exact Polynomial.leadingCoeff_ne_zero.mpr hP hc

theorem fractionalPart_add_polynomial (P : F[X]) (E : F⸨X⸩)
    (hE : laurentDegree E < 0) : fractionalPart (atInfinity P + E) = E := by
  have hP : polynomialPart (atInfinity P + E) = P := by
    apply polynomialPart_eq_of_negative_error
    rwa [add_sub_cancel_left]
  rw [fractionalPart, hP, add_sub_cancel_left]

theorem reciprocal_scaled_error (M P D : F[X]) (γ E : F⸨X⸩) (m k : ℕ)
    (hQ : p ^ m = 2 * k + 1) (hD : D.natDegree = 2) (hD₀ : D ≠ 0)
    (hγ : γ ^ 2 = atInfinity D) (hγ₀ : γ ≠ 0) (hE₀ : E ≠ 0)
    (hM : atInfinity M / γ = atInfinity P + E)
    (κ : ℤ) (hκ₀ : 0 ≤ κ) (hκ : laurentDegree E = -κ - 1) :
    laurentDegree (fractionalPart (atInfinity (M ^ p ^ m) / γ)) = -(p ^ m : ℕ) * κ - 1 := by
  haveI : ExpChar F⸨X⸩ p := expChar_of_injective_ringHom HahnSeries.C_injective p
  have e := reciprocal_frobenius_decomposition (atInfinity M) γ (atInfinity D)
    (atInfinity P) E m k hQ hγ (by
      rw [← hM, mul_div_cancel₀ _ hγ₀])
  have ef := (div_eq_iff hγ₀).mpr (e.trans (mul_comm _ _))
  rw [← map_pow atInfinity] at ef
  have ep : laurentDegree (atInfinity D ^ k * E ^ p ^ m) = -(p ^ m : ℕ) * κ - 1 := by
    rw [laurentDegree_mul _ _ (pow_ne_zero _ (atInfinity_ne_zero hD₀)) (pow_ne_zero _ hE₀),
      laurentDegree_pow, laurentDegree_pow, atInfinity_degree D hD₀, hD, hκ]
    have hqi : ((p ^ m : ℕ) : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hQ
    rw [hqi]
    ring
  have hneg : laurentDegree (atInfinity D ^ k * E ^ p ^ m) < 0 := by
    rw [ep]
    have hq : (0 : ℤ) ≤ p ^ m := by positivity
    nlinarith [mul_nonneg hq hκ₀]
  have hpoly : atInfinity (D ^ k * P ^ p ^ m) = atInfinity D ^ k * atInfinity P ^ p ^ m := by
    simp only [map_mul, map_pow]
  rw [ef, ← hpoly, fractionalPart_add_polynomial _ _ hneg, ep]

theorem multiplier_scaled_error (M P D R : F[X]) (γ E : F⸨X⸩) (m k : ℕ)
    (hQ : p ^ m = 2 * k + 1) (hD : D.natDegree = 2)
    (hD₀ : D ≠ 0) (hR : R ≠ 0) (hγ : γ ^ 2 = atInfinity D)
    (hγ₀ : γ ≠ 0) (hE₀ : E ≠ 0)
    (hM : atInfinity M / γ = atInfinity P + E)
    (κ : ℤ) (hκ : laurentDegree E = -κ - 1)
    (hneg : (R.natDegree : ℤ) + 1 < (p ^ m : ℕ) * κ) :
    laurentDegree (fractionalPart (atInfinity (R * M ^ p ^ m) * γ)) =
      (R.natDegree : ℤ) + 1 - (p ^ m : ℕ) * κ := by
  haveI : ExpChar F⸨X⸩ p := expChar_of_injective_ringHom HahnSeries.C_injective p
  have e := radical_frobenius_decomposition (atInfinity M) γ (atInfinity D)
    (atInfinity P) E m k hQ hγ (by rw [← hM, mul_div_cancel₀ _ hγ₀])
  have eD := atInfinity_ne_zero hD₀
  have eR := atInfinity_ne_zero hR
  have ep : laurentDegree (atInfinity R * (atInfinity D ^ (k + 1) * E ^ p ^ m)) =
      (R.natDegree : ℤ) + 1 - (p ^ m : ℕ) * κ := by
    rw [laurentDegree_mul _ _ eR
      (mul_ne_zero (pow_ne_zero _ eD) (pow_ne_zero _ hE₀)),
      laurentDegree_mul _ _ (pow_ne_zero _ eD) (pow_ne_zero _ hE₀),
      laurentDegree_pow, laurentDegree_pow, atInfinity_degree R hR, atInfinity_degree D hD₀,
      hD, hκ]
    have hqi : ((p ^ m : ℕ) : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hQ
    rw [hqi]
    push_cast
    ring
  have hpoly : atInfinity (R * (D ^ (k + 1) * P ^ p ^ m)) =
      atInfinity R * (atInfinity D ^ (k + 1) * atInfinity P ^ p ^ m) := by
    simp only [map_mul, map_pow]
  rw [map_mul, map_pow, mul_assoc, e, mul_add, ← hpoly,
    fractionalPart_add_polynomial _ _ (by rw [ep]; linarith), ep]

end

end Littlewood
