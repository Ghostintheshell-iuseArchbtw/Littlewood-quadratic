import Littlewood.HigherDegreeBootstrap

namespace Littlewood

noncomputable section

open Polynomial
open scoped LaurentSeries

variable {F : Type*} [Field F]

/-- Explicit iteration of the common-multiple Frobenius bootstrap. -/
def radicalBootstrapDenominator (N G : F[X]) (p k : ℕ) : ℕ → F[X]
  | 0 => N
  | m + 1 => radicalBootstrapDenominator N G p k m ^ p * G ^ k

theorem radicalBootstrapDenominator_ne_zero (N G : F[X]) (hN : N ≠ 0)
    (hG : G ≠ 0) (p k m : ℕ) :
    radicalBootstrapDenominator N G p k m ≠ 0 := by
  induction m with
  | zero => exact hN
  | succ m ih =>
    exact mul_ne_zero (pow_ne_zero _ ih) (pow_ne_zero _ hG)

/-- Exact denominator degree formula, doubled to avoid fractions. -/
theorem radicalBootstrapDenominator_degree (N G : F[X]) (hN : N ≠ 0)
    (hG : G ≠ 0) (p k : ℕ) (hp : p = 2 * k + 1) (m : ℕ) :
    2 * ((radicalBootstrapDenominator N G p k m).natDegree : ℤ) + G.natDegree =
      (2 * (N.natDegree : ℤ) + G.natDegree) * (p : ℤ) ^ m := by
  have hpz : (p : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hp
  induction m with
  | zero => simp [radicalBootstrapDenominator]
  | succ m ih =>
    have hn := radicalBootstrapDenominator_ne_zero N G hN hG p k m
    rw [radicalBootstrapDenominator, natDegree_mul (pow_ne_zero _ hn) (pow_ne_zero _ hG),
      natDegree_pow, natDegree_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, pow_succ]
    calc
      _ = (2 * ((radicalBootstrapDenominator N G p k m).natDegree : ℤ) +
          G.natDegree) * (p : ℤ) := by
        rw [hpz]
        ring
      _ = _ := by rw [ih]; ring

/-- The iterated score inequality holds for every nonzero common
multiple, including the monic LCM and the product of the radicands. -/
theorem radicalBootstrapDenominator_score {p : ℕ} [ExpChar F p]
    (k : ℕ) (hp : p = 2 * k + 1)
    (N D₁ D₂ W₁ W₂ G : F[X]) (hN : N ≠ 0)
    (hD₁ : D₁ ≠ 0) (hD₂ : D₂ ≠ 0) (hW₁ : W₁ ≠ 0) (hW₂ : W₂ ≠ 0)
    (hG₁ : G = D₁ * W₁) (hG₂ : G = D₂ * W₂)
    (α β : F⸨X⸩) (ha : α ^ 2 = atInfinity D₁) (hb : β ^ 2 = atInfinity D₂)
    (hia : ¬ IsLaurentRational α) (hib : ¬ IsLaurentRational β) (m : ℕ) :
    let c : ℤ := 3 * (G.natDegree : ℤ) - D₁.natDegree - D₂.natDegree
    2 * radicalScore α β (radicalBootstrapDenominator N G p k m) + c ≤
      (p : ℤ) ^ m * (2 * radicalScore α β N + c) := by
  let c : ℤ := 3 * (G.natDegree : ℤ) - D₁.natDegree - D₂.natDegree
  have hGn : G ≠ 0 := hG₁.trans_ne (mul_ne_zero hD₁ hW₁)
  change 2 * radicalScore α β (radicalBootstrapDenominator N G p k m) + c ≤ _
  induction m with
  | zero => simp [radicalBootstrapDenominator, c]
  | succ m ih =>
    let M := radicalBootstrapDenominator N G p k m
    have hn : M ≠ 0 := radicalBootstrapDenominator_ne_zero N G hN hGn p k m
    have hs := radical_bootstrap_score_step k hp M D₁ D₂ W₁ W₂ G hn
      hD₁ hD₂ hW₁ hW₂ hG₁ hG₂ α β ha hb hia hib
    change 2 * radicalScore α β (M ^ p * G ^ k) + c ≤
      (p : ℤ) * (2 * radicalScore α β M + c) at hs
    change 2 * radicalScore α β M + c ≤
      (p : ℤ) ^ m * (2 * radicalScore α β N + c) at ih
    change 2 * radicalScore α β (M ^ p * G ^ k) + c ≤ _
    calc
      _ ≤ (p : ℤ) * (2 * radicalScore α β M + c) := hs
      _ ≤ (p : ℤ) * ((p : ℤ) ^ m * (2 * radicalScore α β N + c)) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by rw [pow_succ]; ring

/-- Any negative adjusted seed yields arbitrarily small products,
with the explicit denominator sequence from the bootstrap. -/
theorem radical_bootstrap_seed_suffices {p : ℕ} [ExpChar F p]
    (k : ℕ) (hp : p = 2 * k + 1) (hp₁ : 1 < p)
    (N D₁ D₂ W₁ W₂ G : F[X]) (hN : N ≠ 0)
    (hD₁ : D₁ ≠ 0) (hD₂ : D₂ ≠ 0) (hW₁ : W₁ ≠ 0) (hW₂ : W₂ ≠ 0)
    (hG₁ : G = D₁ * W₁) (hG₂ : G = D₂ * W₂)
    (α β : F⸨X⸩) (ha : α ^ 2 = atInfinity D₁) (hb : β ^ 2 = atInfinity D₂)
    (hia : ¬ IsLaurentRational α) (hib : ¬ IsLaurentRational β)
    (hseed : 2 * radicalScore α β N +
      (3 * (G.natDegree : ℤ) - D₁.natDegree - D₂.natDegree) < 0)
    (ρ : ℝ) (hρ : 1 < ρ) :
    LaurentLittlewood ρ α β := by
  let c : ℤ := 3 * (G.natDegree : ℤ) - D₁.natDegree - D₂.natDegree
  have hc : 2 * radicalScore α β N + c ≤ -1 := by
    change 2 * radicalScore α β N + c < 0 at hseed
    omega
  have hGn : G ≠ 0 := hG₁.trans_ne (mul_ne_zero hD₁ hW₁)
  have hr : 0 < ρ := by linarith
  unfold LaurentLittlewood
  apply littlewood_infimum_zero ρ hr α β
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε ((inv_lt_one₀ hr).mpr hρ)
  let m := 2 * n + (-c).toNat
  let M := radicalBootstrapDenominator N G p k m
  have hM : M ≠ 0 := radicalBootstrapDenominator_ne_zero N G hN hGn p k m
  have hs := radicalBootstrapDenominator_score k hp N D₁ D₂ W₁ W₂ G hN
    hD₁ hD₂ hW₁ hW₂ hG₁ hG₂ α β ha hb hia hib m
  change 2 * radicalScore α β M + c ≤
    (p : ℤ) ^ m * (2 * radicalScore α β N + c) at hs
  have hmul := mul_le_mul_of_nonneg_left hc (show 0 ≤ (p : ℤ) ^ m by positivity)
  have hm : (m : ℤ) ≤ (p : ℤ) ^ m := by
    exact_mod_cast (Nat.le_of_lt (Nat.lt_pow_self hp₁) : m ≤ p ^ m)
  have hmEq : (m : ℤ) = 2 * (n : ℤ) + ((-c).toNat : ℤ) := by
    dsimp [m]
  have hct : -c ≤ ((-c).toNat : ℤ) := by omega
  have he : radicalScore α β M ≤ -(n : ℤ) := by omega
  refine ⟨M, hM, ?_⟩
  rw [radical_product_exponent ρ hr.ne' α β M hM
    (irrational_radical_fractionalPart_ne_zero α hia M hM)
    (irrational_radical_fractionalPart_ne_zero β hib M hM)]
  apply lt_of_le_of_lt (zpow_le_zpow_right₀ hρ.le he)
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact hn

/-- Conversely, infimum zero implies an adjusted negative seed for
every fixed common multiple; this is independent of its minimality. -/
theorem radical_bootstrap_seed_necessary (D₁ D₂ G : F[X])
    (α β : F⸨X⸩) (hia : ¬ IsLaurentRational α) (hib : ¬ IsLaurentRational β)
    (ρ : ℝ) (hρ : 1 < ρ) (hL : LaurentLittlewood ρ α β) :
    ∃ N : F[X], N ≠ 0 ∧ 2 * radicalScore α β N +
      (3 * (G.natDegree : ℤ) - D₁.natDegree - D₂.natDegree) < 0 := by
  let c : ℤ := 3 * (G.natDegree : ℤ) - D₁.natDegree - D₂.natDegree
  by_contra! hn
  have hbound (N : F[X]) (hN : N ≠ 0) :
      ρ ^ (-(c.toNat : ℤ)) ≤ littlewoodProduct ρ α β N := by
    have h := hn N hN
    change 0 ≤ 2 * radicalScore α β N + c at h
    have hc : c ≤ (c.toNat : ℤ) := by omega
    have he : -(c.toNat : ℤ) ≤ radicalScore α β N := by omega
    rw [radical_product_exponent ρ (by positivity) α β N hN
      (irrational_radical_fractionalPart_ne_zero α hia N hN)
      (irrational_radical_fractionalPart_ne_zero β hib N hN)]
    exact zpow_le_zpow_right₀ hρ.le he
  exact not_laurentLittlewood_of_lower_bound ρ _ (by positivity) α β hbound hL

/-- Section 10's one-certificate Frobenius bootstrap criterion, in a
stronger common-multiple form. Choosing the monic LCM gives the
manuscript statement; choosing the product gives its corollary. -/
theorem radical_bootstrap_iff_seed {p : ℕ} [ExpChar F p]
    (k : ℕ) (hp : p = 2 * k + 1) (hp₁ : 1 < p)
    (D₁ D₂ W₁ W₂ G : F[X])
    (hD₁ : D₁ ≠ 0) (hD₂ : D₂ ≠ 0) (hW₁ : W₁ ≠ 0) (hW₂ : W₂ ≠ 0)
    (hG₁ : G = D₁ * W₁) (hG₂ : G = D₂ * W₂)
    (α β : F⸨X⸩) (ha : α ^ 2 = atInfinity D₁) (hb : β ^ 2 = atInfinity D₂)
    (hia : ¬ IsLaurentRational α) (hib : ¬ IsLaurentRational β)
    (ρ : ℝ) (hρ : 1 < ρ) :
    LaurentLittlewood ρ α β ↔
      ∃ N : F[X], N ≠ 0 ∧ 2 * radicalScore α β N +
        (3 * (G.natDegree : ℤ) - D₁.natDegree - D₂.natDegree) < 0 := by
  constructor
  · exact radical_bootstrap_seed_necessary D₁ D₂ G α β hia hib ρ hρ
  · rintro ⟨N, hN, hs⟩
    exact radical_bootstrap_seed_suffices k hp hp₁ N D₁ D₂ W₁ W₂ G hN
      hD₁ hD₂ hW₁ hW₂ hG₁ hG₂ α β ha hb hia hib hs ρ hρ

end
end Littlewood
