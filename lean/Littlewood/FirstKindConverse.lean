import Littlewood.FieldPair
import Littlewood.GenusPositive

namespace Littlewood

noncomputable section

open Polynomial
open scoped LaurentSeries

variable {F : Type*} [Field F]

/-- A nonzero fractional part has strictly negative Laurent degree. -/
theorem fractional_degree_le_neg_one (x : F⸨X⸩) (hx : fractionalPart x ≠ 0) :
    laurentDegree (fractionalPart x) ≤ -1 := by
  have hc := HahnSeries.coeff_order_ne_zero hx
  have ho : 0 < (fractionalPart x).order := by
    by_contra! hn
    exact hc (fractionalPart_coeff_nonpos x hn)
  unfold laurentDegree
  omega

/-- Taking a nonzero fractional part cannot increase degree. -/
theorem fractional_degree_le_original (x : F⸨X⸩) (hx : fractionalPart x ≠ 0) :
    laurentDegree (fractionalPart x) ≤ laurentDegree x := by
  by_cases h : laurentDegree x < 0
  · have hp : polynomialPart x = 0 := polynomialPart_eq_of_negative_error x 0 (by simpa using h)
    simp [fractionalPart, hp]
  · have he := fractional_degree_le_neg_one x hx
    omega

/-- The radical error is nonzero for every nonzero polynomial denominator
when the positive-degree radicand is squarefree. -/
theorem radical_fractionalPart_ne_zero (D N : F[X]) (hD : Squarefree D)
    (hd : 0 < D.natDegree) (hN : N ≠ 0) (γ : F⸨X⸩) (hγ : γ ≠ 0)
    (hsq : γ ^ 2 = atInfinity D) : fractionalPart (atInfinity N * γ) ≠ 0 := by
  intro h
  let P := polynomialPart (atInfinity N * γ)
  change atInfinity N * γ - atInfinity P = 0 at h
  have he := sub_eq_zero.mp h
  have hP : P ≠ 0 := by
    intro e
    rw [e, map_zero] at he
    exact (mul_ne_zero (atInfinity_ne_zero hN) hγ) he
  have hsq' : atInfinity (P ^ 2) = atInfinity (D * N ^ 2) := by
    simp only [map_mul, map_pow]
    rw [← he, mul_pow, hsq]
    ring
  exact squarefree_not_ratio_square D hD hd P N hP (atInfinity_injective hsq')

def radicalScore (α β : F⸨X⸩) (N : F[X]) : ℤ :=
  (N.natDegree : ℤ) + laurentDegree (fractionalPart (atInfinity N * α)) +
    laurentDegree (fractionalPart (atInfinity N * β))

theorem radical_product_exponent (ρ : ℝ) (hρ : ρ ≠ 0)
    (α β : F⸨X⸩) (N : F[X]) (hN : N ≠ 0)
    (ha : fractionalPart (atInfinity N * α) ≠ 0)
    (hb : fractionalPart (atInfinity N * β) ≠ 0) :
    littlewoodProduct ρ α β N = ρ ^ radicalScore α β N := by
  unfold littlewoodProduct polynomialNorm fractionalNorm radicalScore
  simp only [if_neg hN, if_neg ha, if_neg hb, ← zpow_add₀ hρ]

/-- The first-kind return map of Proposition equiv. Multiply a Frobenius
power of a radical denominator by both radicands and recover a lower bound
on reciprocal approximation order. This uses no finiteness hypothesis. -/
theorem radical_return_order_bound {p : ℕ} [ExpChar F p] (m k : ℕ)
    (hQ : p ^ m = 2 * k + 1) (D D' N : F[X]) (hD : Squarefree D)
    (hd : D.natDegree = 2) (hd' : D'.natDegree = 2) (hN : N ≠ 0)
    (γ : F⸨X⸩) (hγ : γ ≠ 0) (hsq : γ ^ 2 = atInfinity D) :
    -((p ^ m : ℕ) : ℤ) * laurentDegree (fractionalPart (atInfinity N * γ)) -
      (p ^ m : ℕ) - 2 ≤ reciprocalOrder γ (N ^ p ^ m * (D * D') ^ (k + 1)) := by
  haveI : ExpChar F⸨X⸩ p := expChar_of_injective_ringHom (HahnSeries.C_injective (Γ := ℤ)) p
  let M := N ^ p ^ m * (D * D') ^ (k + 1)
  let P := polynomialPart (atInfinity N * γ)
  let E := fractionalPart (atInfinity N * γ)
  have hD' : D' ≠ 0 := by intro h; rw [h, natDegree_zero] at hd'; omega
  have hM : M ≠ 0 := mul_ne_zero (pow_ne_zero _ hN)
    (pow_ne_zero _ (mul_ne_zero hD.ne_zero hD'))
  have hE : E ≠ 0 := radical_fractionalPart_ne_zero D N hD (by omega) hN γ hγ hsq
  have hsplit : atInfinity N * γ = atInfinity P + E := by
    dsimp only [E, P, fractionalPart]
    ring
  have hγpow : γ ^ p ^ m * γ = atInfinity D ^ (k + 1) := by
    rw [← pow_succ, hQ, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, hsq]
  have hdecomp : atInfinity M = atInfinity D' ^ (k + 1) * (atInfinity N * γ) ^ p ^ m * γ := by
    dsimp only [M]
    simp only [map_mul, map_pow, mul_pow]
    rw [← hγpow]
    ring
  have he : atInfinity M / γ =
      atInfinity (D' ^ (k + 1) * P ^ p ^ m) + atInfinity D' ^ (k + 1) * E ^ p ^ m := by
    rw [hdecomp, mul_div_cancel_right₀ _ hγ, hsplit, add_pow_expChar_pow, mul_add]
    simp only [map_mul, map_pow]
  have hf := reciprocal_fractionalPart_ne_zero D M hD (by omega) hM γ hγ hsq
  rw [he, fractionalPart_add_atInfinity] at hf
  have hb := fractional_degree_le_original (atInfinity D' ^ (k + 1) * E ^ p ^ m) hf
  have hQi : ((p ^ m : ℕ) : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hQ
  have hdE : laurentDegree (atInfinity D' ^ (k + 1) * E ^ p ^ m) =
      (p ^ m : ℕ) * laurentDegree E + (p ^ m : ℕ) + 1 := by
    rw [laurentDegree_mul _ _ (pow_ne_zero _ (atInfinity_ne_zero hD')) (pow_ne_zero _ hE),
      laurentDegree_pow, laurentDegree_pow, atInfinity_degree D' hD', hd']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [hQi]
    ring
  rw [hdE] at hb
  change -((p ^ m : ℕ) : ℤ) * laurentDegree E - (p ^ m : ℕ) - 2 ≤ reciprocalOrder γ M
  unfold reciprocalOrder
  rw [he, fractionalPart_add_atInfinity]
  nlinarith only [hb]

/-- A sufficiently small radical product forces a positive first-kind
certificate, with the manuscript's explicit return-map denominator. -/
theorem first_kind_return_map {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp : Odd p) (D₁ D₂ N : F[X]) (hs₁ : Squarefree D₁) (hs₂ : Squarefree D₂)
    (hd₁ : D₁.natDegree = 2) (hd₂ : D₂.natDegree = 2) (hN : N ≠ 0)
    (α β : F⸨X⸩) (hα : α ≠ 0) (hβ : β ≠ 0)
    (ha : α ^ 2 = atInfinity D₁) (hb : β ^ 2 = atInfinity D₂)
    (hsmall : radicalScore α β N ≤ -5) :
    ∃ M : F[X], M ≠ 0 ∧ 1 ≤ reciprocalScore α β M := by
  obtain ⟨k, hk⟩ := hp.pow (n := 7)
  let M := N ^ p ^ 7 * (D₁ * D₂) ^ (k + 1)
  have hM : M ≠ 0 := mul_ne_zero (pow_ne_zero _ hN)
    (pow_ne_zero _ (mul_ne_zero hs₁.ne_zero hs₂.ne_zero))
  have ea := radical_return_order_bound 7 k hk D₁ D₂ N hs₁ hd₁ hd₂ hN α hα ha
  have eb := radical_return_order_bound 7 k hk D₂ D₁ N hs₂ hd₂ hd₁ hN β hβ hb
  rw [mul_comm D₂ D₁] at eb
  change _ ≤ reciprocalOrder α M at ea
  change _ ≤ reciprocalOrder β M at eb
  have hMd : M.natDegree = p ^ 7 * N.natDegree + 2 * p ^ 7 + 2 := by
    dsimp only [M]
    rw [natDegree_mul (pow_ne_zero _ hN) (pow_ne_zero _ (mul_ne_zero hs₁.ne_zero hs₂.ne_zero)),
      natDegree_pow, natDegree_pow, natDegree_mul hs₁.ne_zero hs₂.ne_zero, hd₁, hd₂]
    omega
  have hMdi := congrArg (fun n : ℕ => (n : ℤ)) hMd
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hMdi
  have hp₁ : 1 < p := (Fact.out : p.Prime).one_lt
  have hq : (7 : ℤ) ≤ (p ^ 7 : ℕ) := by
    exact_mod_cast (Nat.le_of_lt (Nat.lt_pow_self hp₁) : 7 ≤ p ^ 7)
  have hprod : 0 ≤ ((p ^ 7 : ℕ) : ℤ) * (-5 - radicalScore α β N) :=
    mul_nonneg (by positivity) (by omega)
  unfold radicalScore at hprod
  refine ⟨M, hM, ?_⟩
  unfold reciprocalScore
  nlinarith only [ea, eb, hMdi, hq, hprod]

/-- The reciprocal half of the uniform lower bounds in Proposition equiv. -/
theorem reciprocal_lower_bound_of_no_witness (ρ : ℝ) (hρ : 1 < ρ)
    (D₁ D₂ N : F[X]) (hs₁ : Squarefree D₁) (hs₂ : Squarefree D₂)
    (hd₁ : 0 < D₁.natDegree) (hd₂ : 0 < D₂.natDegree) (hN : N ≠ 0)
    (α β : F⸨X⸩) (hα : α ≠ 0) (hβ : β ≠ 0)
    (ha : α ^ 2 = atInfinity D₁) (hb : β ^ 2 = atInfinity D₂)
    (hno : ∀ M : F[X], M ≠ 0 → ¬ 1 ≤ reciprocalScore α β M) :
    ρ ^ (-2 : ℤ) ≤ littlewoodProduct ρ α⁻¹ β⁻¹ N := by
  have ea := reciprocal_fractionalPart_ne_zero D₁ N hs₁ hd₁ hN α hα ha
  have eb := reciprocal_fractionalPart_ne_zero D₂ N hs₂ hd₂ hN β hβ hb
  rw [reciprocal_product_exponent ρ (by positivity) α β N hN ea eb]
  apply zpow_le_zpow_right₀ hρ.le
  have hn := hno N hN
  omega

/-- The radical half: the return map turns the absence of first-kind
certificates into the exact uniform lower bound rho^(-4). -/
theorem radical_lower_bound_of_no_witness {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp : Odd p) (ρ : ℝ) (hρ : 1 < ρ) (D₁ D₂ N : F[X])
    (hs₁ : Squarefree D₁) (hs₂ : Squarefree D₂)
    (hd₁ : D₁.natDegree = 2) (hd₂ : D₂.natDegree = 2) (hN : N ≠ 0)
    (α β : F⸨X⸩) (hα : α ≠ 0) (hβ : β ≠ 0)
    (ha : α ^ 2 = atInfinity D₁) (hb : β ^ 2 = atInfinity D₂)
    (hno : ∀ M : F[X], M ≠ 0 → ¬ 1 ≤ reciprocalScore α β M) :
    ρ ^ (-4 : ℤ) ≤ littlewoodProduct ρ α β N := by
  have ea := radical_fractionalPart_ne_zero D₁ N hs₁ (by omega) hN α hα ha
  have eb := radical_fractionalPart_ne_zero D₂ N hs₂ (by omega) hN β hβ hb
  have hs : -4 ≤ radicalScore α β N := by
    by_contra! h
    obtain ⟨M, hM, hL⟩ := first_kind_return_map hp D₁ D₂ N hs₁ hs₂ hd₁ hd₂ hN
      α β hα hβ ha hb (by omega)
    exact hno M hM hL
  rw [radical_product_exponent ρ (by positivity) α β N hN ea eb]
  exact zpow_le_zpow_right₀ hρ.le hs

end
end Littlewood
