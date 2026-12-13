import Littlewood.BootstrapIteration

namespace Littlewood

noncomputable section

open Polynomial
open scoped LaurentSeries

variable {F : Type*} [Field F]

/-- The square of a nonzero radical determines its degree and leading
coefficient, without any squarefree assumption on the radicand. -/
theorem radical_square_degree_leading (D : F[X]) (hD : D ≠ 0)
    (γ : F⸨X⸩) (hγ : γ ^ 2 = atInfinity D) :
    (D.natDegree : ℤ) = 2 * laurentDegree γ ∧
      D.leadingCoeff = γ.leadingCoeff ^ 2 := by
  constructor
  · have e := congrArg laurentDegree hγ
    rw [laurentDegree_pow, atInfinity_degree D hD] at e
    norm_num at e
    exact e.symm
  · have e := congrArg HahnSeries.leadingCoeff hγ
    rw [laurent_leadingCoeff_pow, atInfinity_leadingCoeff D hD] at e
    exact e.symm

/-- Exact individual error in the common numerator construction.
The denominator is C₀^Q, where C₀ = W*U and U matches V*γ at infinity.
The only cutoff needed here is negativity of the resulting error degree. -/
theorem common_numerator_fractional_degree {p : ℕ} [ExpChar F p]
    (m k : ℕ) (hQ : p ^ m = 2 * k + 1)
    (D U V C₀ W : F[X]) (hD : D ≠ 0) (hU : U ≠ 0) (hV : V ≠ 0)
    (hW : W ≠ 0) (hC : C₀ = W * U) (h₂ : (2 : F) ≠ 0)
    (γ : F⸨X⸩) (hγ : γ ^ 2 = atInfinity D)
    (hUd : (U.natDegree : ℤ) = (V.natDegree : ℤ) + laurentDegree γ)
    (hUl : U.leadingCoeff = V.leadingCoeff * γ.leadingCoeff)
    (hH : D * V ^ 2 - U ^ 2 ≠ 0)
    (hneg : laurentDegree γ + (p ^ m : ℕ) *
      ((C₀.natDegree : ℤ) - 2 * U.natDegree + (D * V ^ 2 - U ^ 2).natDegree) < 0) :
    laurentDegree (fractionalPart (atInfinity (C₀ ^ p ^ m) * γ)) =
      laurentDegree γ + (p ^ m : ℕ) *
        ((C₀.natDegree : ℤ) - 2 * U.natDegree + (D * V ^ 2 - U ^ 2).natDegree) := by
  haveI : ExpChar F[X] p := expChar_of_injective_ringHom Polynomial.C_injective p
  let H := D * V ^ 2 - U ^ 2
  let N := C₀ ^ p ^ m
  let P := W ^ p ^ m * D ^ (k + 1) * V ^ p ^ m
  have hCn : C₀ ≠ 0 := hC.trans_ne (mul_ne_zero hW hU)
  have hN : N ≠ 0 := pow_ne_zero _ hCn
  have hP : P ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ hW) (pow_ne_zero _ hD))
    (pow_ne_zero _ hV)
  have hγn : γ ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hγ
    exact atInfinity_ne_zero hD hγ.symm
  obtain ⟨hDd, hDl⟩ := radical_square_degree_leading D hD γ hγ
  have hQi : ((p ^ m : ℕ) : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hQ
  have hCd : (C₀.natDegree : ℤ) = (W.natDegree : ℤ) + U.natDegree := by
    rw [hC, natDegree_mul hW hU, Nat.cast_add]
  have hNd : (N.natDegree : ℤ) = (p ^ m : ℕ) * (C₀.natDegree : ℤ) := by
    dsimp only [N]
    rw [natDegree_pow, Nat.cast_mul]
  have hPd : (P.natDegree : ℤ) = (N.natDegree : ℤ) + laurentDegree γ := by
    dsimp only [P]
    rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ hW) (pow_ne_zero _ hD)) (pow_ne_zero _ hV),
      natDegree_mul (pow_ne_zero _ hW) (pow_ne_zero _ hD),
      natDegree_pow, natDegree_pow, natDegree_pow, hNd]
    push_cast
    push_cast at hQi
    rw [hCd, hUd, hDd, hQi]
    ring
  have hpow : D.leadingCoeff ^ (k + 1) =
      γ.leadingCoeff ^ (p ^ m) * γ.leadingCoeff := by
    rw [hDl, ← pow_mul, ← pow_succ, hQ]
    congr 1
  have hCl : C₀.leadingCoeff = W.leadingCoeff * U.leadingCoeff := by
    rw [hC, leadingCoeff_mul]
  have hPl : P.leadingCoeff = N.leadingCoeff * γ.leadingCoeff := by
    dsimp only [P, N]
    simp only [leadingCoeff_mul, leadingCoeff_pow]
    rw [hpow, hCl, hUl, mul_pow, mul_pow]
    ring
  have hres : P ^ 2 - D * N ^ 2 = D * (W ^ p ^ m) ^ 2 * H ^ p ^ m :=
    common_numerator_residual D U V C₀ W m k hC hQ
  have hR : P ^ 2 - D * N ^ 2 ≠ 0 := hres.trans_ne
    (mul_ne_zero (mul_ne_zero hD (pow_ne_zero _ (pow_ne_zero _ hW))) (pow_ne_zero _ hH))
  have hRd : ((P ^ 2 - D * N ^ 2).natDegree : ℤ) - N.natDegree - laurentDegree γ =
      laurentDegree γ + (p ^ m : ℕ) *
        ((C₀.natDegree : ℤ) - 2 * U.natDegree + H.natDegree) := by
    rw [hres, natDegree_mul (mul_ne_zero hD (pow_ne_zero _ (pow_ne_zero _ hW))) (pow_ne_zero _ hH),
      natDegree_mul hD (pow_ne_zero _ (pow_ne_zero _ hW)),
      natDegree_pow, natDegree_pow, natDegree_pow, hNd]
    push_cast
    rw [hDd, hCd]
    ring
  have hneg' : ((P ^ 2 - D * N ^ 2).natDegree : ℤ) - N.natDegree - laurentDegree γ < 0 := by
    rw [hRd]
    exact hneg
  have e := general_radical_fractional_degree_of_residual N P D hN hP h₂ γ hγn hγ hPd hPl hR hneg'
  rw [hRd] at e
  exact e

/-- Both individual error degrees are negative once the power Q is
larger than the two radical degrees and the common-numerator saving
condition holds. This gives an explicit sufficient cutoff. -/
theorem common_numerator_cutoff (h₁ h₂ r₁ r₂ ell e₁ e₂ Q : ℤ)
    (hh₁ : h₁ ≤ ell) (hh₂ : h₂ ≤ ell) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hGamma : 0 < 2 * h₁ + 2 * h₂ - r₁ - r₂ - 3 * ell)
    (hQ : 0 ≤ Q) (he₁ : e₁ < Q) (he₂ : e₂ < Q) :
    e₁ + Q * (ell - 2 * h₁ + r₁) < 0 ∧
      e₂ + Q * (ell - 2 * h₂ + r₂) < 0 := by
  obtain ⟨ha, hb⟩ := gamma_individual_threshold h₁ h₂ r₁ r₂ ell hh₁ hh₂ hr₁ hr₂ hGamma
  have h₁' : ell - 2 * h₁ + r₁ ≤ -1 := by omega
  have h₂' : ell - 2 * h₂ + r₂ ≤ -1 := by omega
  have ea := mul_le_mul_of_nonneg_left h₁' hQ
  have eb := mul_le_mul_of_nonneg_left h₂' hQ
  constructor <;> linarith

/-- The exact product formula when the two common-numerator error
degrees are negative. The algebraic hypotheses match the individual
construction, and the score is expressed with the manuscript's Gamma. -/
theorem common_numerator_pair_product {p : ℕ} [ExpChar F p]
    (m k : ℕ) (hQ : p ^ m = 2 * k + 1)
    (D₁ D₂ U₁ U₂ V₁ V₂ C₀ W₁ W₂ : F[X])
    (hD₁ : D₁ ≠ 0) (hD₂ : D₂ ≠ 0) (hU₁ : U₁ ≠ 0) (hU₂ : U₂ ≠ 0)
    (hV₁ : V₁ ≠ 0) (hV₂ : V₂ ≠ 0) (hW₁ : W₁ ≠ 0) (hW₂ : W₂ ≠ 0)
    (hC₁ : C₀ = W₁ * U₁) (hC₂ : C₀ = W₂ * U₂) (h₂ : (2 : F) ≠ 0)
    (α β : F⸨X⸩) (ha : α ^ 2 = atInfinity D₁) (hb : β ^ 2 = atInfinity D₂)
    (hUd₁ : (U₁.natDegree : ℤ) = (V₁.natDegree : ℤ) + laurentDegree α)
    (hUd₂ : (U₂.natDegree : ℤ) = (V₂.natDegree : ℤ) + laurentDegree β)
    (hUl₁ : U₁.leadingCoeff = V₁.leadingCoeff * α.leadingCoeff)
    (hUl₂ : U₂.leadingCoeff = V₂.leadingCoeff * β.leadingCoeff)
    (hH₁ : D₁ * V₁ ^ 2 - U₁ ^ 2 ≠ 0) (hH₂ : D₂ * V₂ ^ 2 - U₂ ^ 2 ≠ 0)
    (hGamma : 0 < 2 * (U₁.natDegree : ℤ) + 2 * U₂.natDegree -
      (D₁ * V₁ ^ 2 - U₁ ^ 2).natDegree - (D₂ * V₂ ^ 2 - U₂ ^ 2).natDegree - 3 * C₀.natDegree)
    (hcut₁ : laurentDegree α < (p ^ m : ℕ))
    (hcut₂ : laurentDegree β < (p ^ m : ℕ))
    (ρ : ℝ) (hρ : 1 < ρ) :
    littlewoodProduct ρ α β (C₀ ^ p ^ m) =
      ρ ^ (laurentDegree α + laurentDegree β -
        (p ^ m : ℕ) * (2 * (U₁.natDegree : ℤ) + 2 * U₂.natDegree -
          (D₁ * V₁ ^ 2 - U₁ ^ 2).natDegree - (D₂ * V₂ ^ 2 - U₂ ^ 2).natDegree - 3 * C₀.natDegree)) := by
  have hCn : C₀ ≠ 0 := hC₁.trans_ne (mul_ne_zero hW₁ hU₁)
  have hle₁ : (U₁.natDegree : ℤ) ≤ C₀.natDegree := by
    rw [hC₁, natDegree_mul hW₁ hU₁, Nat.cast_add]
    omega
  have hle₂ : (U₂.natDegree : ℤ) ≤ C₀.natDegree := by
    rw [hC₂, natDegree_mul hW₂ hU₂, Nat.cast_add]
    omega
  obtain ⟨hn₁, hn₂⟩ := common_numerator_cutoff
    U₁.natDegree U₂.natDegree (D₁ * V₁ ^ 2 - U₁ ^ 2).natDegree
    (D₂ * V₂ ^ 2 - U₂ ^ 2).natDegree C₀.natDegree
    (laurentDegree α) (laurentDegree β) (p ^ m : ℕ)
    hle₁ hle₂ (by positivity) (by positivity) hGamma (by positivity) hcut₁ hcut₂
  have ea := common_numerator_fractional_degree m k hQ D₁ U₁ V₁ C₀ W₁
    hD₁ hU₁ hV₁ hW₁ hC₁ h₂ α ha hUd₁ hUl₁ hH₁ hn₁
  have eb := common_numerator_fractional_degree m k hQ D₂ U₂ V₂ C₀ W₂
    hD₂ hU₂ hV₂ hW₂ hC₂ h₂ β hb hUd₂ hUl₂ hH₂ hn₂
  have hfa : fractionalPart (atInfinity (C₀ ^ p ^ m) * α) ≠ 0 := by
    intro h
    have hh : laurentDegree (fractionalPart (atInfinity (C₀ ^ p ^ m) * α)) < 0 :=
      ea ▸ hn₁
    rw [h] at hh
    simp [laurentDegree] at hh
  have hfb : fractionalPart (atInfinity (C₀ ^ p ^ m) * β) ≠ 0 := by
    intro h
    have hh : laurentDegree (fractionalPart (atInfinity (C₀ ^ p ^ m) * β)) < 0 :=
      eb ▸ hn₂
    rw [h] at hh
    simp [laurentDegree] at hh
  rw [radical_product_exponent ρ (by positivity) α β _ (pow_ne_zero _ hCn) hfa hfb]
  congr 1
  unfold radicalScore
  rw [ea, eb, natDegree_pow, Nat.cast_mul]
  ring

end
end Littlewood
