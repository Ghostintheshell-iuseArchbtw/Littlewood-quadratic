import Littlewood.GeneralRadical

namespace Littlewood

noncomputable section

open Polynomial
open scoped LaurentSeries

variable {F : Type*} [Field F]

/-- Arbitrarily large odd Frobenius powers, beyond any prescribed
integer cutoff. -/
theorem large_odd_frobenius_power (p : ℕ) (hp : Odd p) (hp₁ : 1 < p) (b : ℤ) :
    ∃ m k : ℕ, p ^ m = 2 * k + 1 ∧ b < (p ^ m : ℕ) := by
  let m := b.toNat + 1
  obtain ⟨k, hk⟩ := hp.pow (n := m)
  have hm : m ≤ p ^ m := Nat.le_of_lt (Nat.lt_pow_self hp₁)
  have hm' : (m : ℤ) ≤ (p ^ m : ℕ) := by exact_mod_cast hm
  have hb : b ≤ (b.toNat : ℤ) := by omega
  have e : (m : ℤ) = (b.toNat : ℤ) + 1 := by simp [m]
  exact ⟨m, k, hk, by omega⟩

/-- For a shared-square tuple, construct all roots simultaneously and
obtain arbitrarily small simultaneous products under the saving
condition. No existence of roots is assumed. -/
theorem shared_square_tuple_small_products {p : ℕ} [ExpChar F p]
    (hp : Odd p) (hp₁ : 1 < p)
    {ι : Type*} [Fintype ι] (S : F[X]) (H : ι → F[X])
    (hS : S ≠ 0) (hH : ∀ i, H i ≠ 0)
    (hr : ∀ i, (H i).natDegree < S.natDegree)
    (h₂ : (2 : F) ≠ 0)
    (hs : (∑ i, ((H i).natDegree : ℤ)) <
      ((Fintype.card ι : ℤ) - 1) * S.natDegree) :
    ∃ γ : ι → F⸨X⸩,
      (∀ i, γ i ^ 2 = atInfinity (S ^ 2 + H i)) ∧
      (∀ i, laurentDegree (γ i) = S.natDegree) ∧
      (∀ i, (γ i).leadingCoeff = S.leadingCoeff) ∧
      ∀ ρ : ℝ, 1 < ρ → ∀ ε : ℝ, 0 < ε →
        ∃ m : ℕ, S ^ p ^ m ≠ 0 ∧
          polynomialNorm ρ (S ^ p ^ m) *
            (∏ i, fractionalNorm ρ (atInfinity (S ^ p ^ m) * γ i)) < ε := by
  classical
  have he (i : ι) := (exists_shared_square_and_common_factor_radicals S (H i) hS (hr i) h₂).1
  choose γ hg using he
  have hγ (i : ι) := (hg i).1
  have hγd (i : ι) := (hg i).2.1
  have hγl (i : ι) := (hg i).2.2
  refine ⟨γ, hγ, hγd, hγl, ?_⟩
  intro ρ hρ ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε ((inv_lt_one₀ (show 0 < ρ by linarith)).mpr hρ)
  let c : ℤ := (Fintype.card ι : ℤ) * S.natDegree
  let L : ℤ := ((Fintype.card ι : ℤ) - 1) * S.natDegree -
    (∑ i, ((H i).natDegree : ℤ))
  have hL : 1 ≤ L := by dsimp only [L]; omega
  obtain ⟨m, k, hQ, hlarge⟩ := large_odd_frobenius_power p hp hp₁
    ((S.natDegree : ℤ) + c + n)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hcut : (S.natDegree : ℤ) < (p ^ m : ℕ) := by omega
  have e := shared_square_tuple_product m k hQ S H hS hH hr h₂ γ hγ hγd hγl hcut ρ hρ
  have e' : polynomialNorm ρ (S ^ p ^ m) *
      (∏ i, fractionalNorm ρ (atInfinity (S ^ p ^ m) * γ i)) =
      ρ ^ (c - (p ^ m : ℕ) * L) := by
    rw [e]
    congr 1
    dsimp only [c, L]
    ring
  have hmul : ((p ^ m : ℕ) : ℤ) ≤ (p ^ m : ℕ) * L :=
    le_mul_of_one_le_right (by positivity) hL
  have hexp : c - (p ^ m : ℕ) * L ≤ -(n : ℤ) := by omega
  refine ⟨m, pow_ne_zero _ hS, ?_⟩
  rw [e']
  apply lt_of_le_of_lt (zpow_le_zpow_right₀ hρ.le hexp)
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact hn

/-- Common-factor saving implies the ordinary Littlewood property,
with the roots themselves constructed from the polynomial data. -/
theorem common_factor_exists_littlewood {p : ℕ} [ExpChar F p]
    (hp : Odd p) (hp₁ : 1 < p)
    (S H₁ H₂ : F[X]) (hS : S ≠ 0) (hH₁ : H₁ ≠ 0) (hH₂ : H₂ ≠ 0)
    (hr₁ : H₁.natDegree < S.natDegree) (hr₂ : H₂.natDegree < S.natDegree)
    (h₂ : (2 : F) ≠ 0)
    (hs : 2 * ((H₁.natDegree : ℤ) + H₂.natDegree) < S.natDegree) :
    ∃ α β : F⸨X⸩,
      α ^ 2 = atInfinity (S * (S + H₁)) ∧
      β ^ 2 = atInfinity (S * (S + H₂)) ∧
      laurentDegree α = S.natDegree ∧ laurentDegree β = S.natDegree ∧
      α.leadingCoeff = S.leadingCoeff ∧ β.leadingCoeff = S.leadingCoeff ∧
      ∀ ρ : ℝ, 1 < ρ → LaurentLittlewood ρ α β := by
  obtain ⟨α, ha, had, hal⟩ := (exists_shared_square_and_common_factor_radicals S H₁ hS hr₁ h₂).2
  obtain ⟨β, hb, hbd, hbl⟩ := (exists_shared_square_and_common_factor_radicals S H₂ hS hr₂ h₂).2
  refine ⟨α, β, ha, hb, had, hbd, hal, hbl, ?_⟩
  intro ρ hρ
  unfold LaurentLittlewood
  apply littlewood_infimum_zero ρ (by linarith) α β
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε ((inv_lt_one₀ (show 0 < ρ by linarith)).mpr hρ)
  obtain ⟨m, k, hQ, hlarge⟩ := large_odd_frobenius_power p hp hp₁
    ((S.natDegree : ℤ) + 2 * n)
  have hcut : (S.natDegree : ℤ) < (p ^ m : ℕ) := by omega
  have hQi : ((p ^ m : ℕ) : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hQ
  have hl : 2 * ((H₁.natDegree : ℤ) + H₂.natDegree) - S.natDegree ≤ -1 := by omega
  have hm := mul_le_mul_of_nonneg_left hl (show (0 : ℤ) ≤ (p ^ m : ℕ) by positivity)
  have he := congrArg (fun z : ℤ => z * (S.natDegree : ℤ)) hQi
  have hexp : (p ^ m : ℕ) * ((H₁.natDegree : ℤ) + H₂.natDegree) -
      (k : ℤ) * S.natDegree ≤ -(n : ℤ) := by nlinarith only [hm, he, hlarge]
  refine ⟨S ^ k, pow_ne_zero _ hS, ?_⟩
  rw [common_factor_pair_product m k hQ S H₁ H₂ hS hH₁ hH₂ hr₁ hr₂
    h₂ α β ha hb had hbd hal hbl hs hcut ρ hρ]
  apply lt_of_le_of_lt (zpow_le_zpow_right₀ hρ.le hexp)
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact hn

/-- Common numerator saving yields Littlewood for arbitrary radical
pairs satisfying the matching-leading-term and nonzero residual
conditions. -/
theorem common_numerator_littlewood {p : ℕ} [ExpChar F p]
    (hp : Odd p) (hp₁ : 1 < p)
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
    (ρ : ℝ) (hρ : 1 < ρ) : LaurentLittlewood ρ α β := by
  let L : ℤ := 2 * (U₁.natDegree : ℤ) + 2 * U₂.natDegree -
    (D₁ * V₁ ^ 2 - U₁ ^ 2).natDegree - (D₂ * V₂ ^ 2 - U₂ ^ 2).natDegree - 3 * C₀.natDegree
  have hL : 1 ≤ L := by dsimp only [L]; omega
  have hCn : C₀ ≠ 0 := hC₁.trans_ne (mul_ne_zero hW₁ hU₁)
  unfold LaurentLittlewood
  apply littlewood_infimum_zero ρ (by linarith) α β
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε ((inv_lt_one₀ (show 0 < ρ by linarith)).mpr hρ)
  obtain ⟨m, k, hQ, hlarge⟩ := large_odd_frobenius_power p hp hp₁
    (max 0 (laurentDegree α) + max 0 (laurentDegree β) + n)
  have hcut₁ : laurentDegree α < (p ^ m : ℕ) := by omega
  have hcut₂ : laurentDegree β < (p ^ m : ℕ) := by omega
  have hm : ((p ^ m : ℕ) : ℤ) ≤ (p ^ m : ℕ) * L :=
    le_mul_of_one_le_right (by positivity) hL
  have hexp : laurentDegree α + laurentDegree β - (p ^ m : ℕ) * L ≤ -(n : ℤ) := by omega
  have e := common_numerator_pair_product m k hQ D₁ D₂ U₁ U₂ V₁ V₂ C₀ W₁ W₂
    hD₁ hD₂ hU₁ hU₂ hV₁ hV₂ hW₁ hW₂ hC₁ hC₂ h₂ α β ha hb
    hUd₁ hUd₂ hUl₁ hUl₂ hH₁ hH₂ hGamma hcut₁ hcut₂ ρ hρ
  change littlewoodProduct ρ α β (C₀ ^ p ^ m) =
    ρ ^ (laurentDegree α + laurentDegree β - (p ^ m : ℕ) * L) at e
  refine ⟨C₀ ^ p ^ m, pow_ne_zero _ hCn, ?_⟩
  rw [e]
  apply lt_of_le_of_lt (zpow_le_zpow_right₀ hρ.le hexp)
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact hn

end
end Littlewood
