import Littlewood.EscapeIndexCorrect
import Littlewood.HigherDegreeConvergence

namespace Littlewood

noncomputable section

open Polynomial
open scoped LaurentSeries

variable {F : Type*} [Field F]

/-- The reciprocal order of a nonzero denominator is nonnegative
when the positive-degree radicand is squarefree. -/
theorem reciprocalOrder_nonnegative (D M : F[X]) (hD : Squarefree D)
    (hd : 0 < D.natDegree) (hM : M ≠ 0) (γ : F⸨X⸩)
    (hγ : γ ≠ 0) (hsq : γ ^ 2 = atInfinity D) :
    0 ≤ reciprocalOrder γ M := by
  have he := reciprocal_fractionalPart_ne_zero D M hD hd hM γ hγ hsq
  have hn := fractional_degree_le_neg_one (atInfinity M / γ) he
  unfold reciprocalOrder
  omega

/-- A positive first-kind score gives a simultaneous power-saving
sequence for the reciprocals over ANY field of odd characteristic,
using powers of the characteristic rather than the field cardinality. -/
theorem reciprocal_witness_prime_power_identity {p : ℕ} [ExpChar F p]
    (hp : Odd p) (M D₁ D₂ : F[X]) (α β : F⸨X⸩)
    (hM : M ≠ 0) (hd₁ : D₁.natDegree = 2) (hd₂ : D₂.natDegree = 2)
    (hs₁ : Squarefree D₁) (hs₂ : Squarefree D₂)
    (ha : α ^ 2 = atInfinity D₁) (hb : β ^ 2 = atInfinity D₂)
    (hα : α ≠ 0) (hβ : β ≠ 0)
    (ρ : ℝ) (hρ : 1 < ρ) (m : ℕ) :
    littlewoodProduct ρ α⁻¹ β⁻¹ (M ^ p ^ m) =
      ρ ^ (-((p ^ m : ℕ) : ℤ) * reciprocalScore α β M - 2) := by
  have hnα (N : F[X]) (hN : N ≠ 0) : fractionalPart (atInfinity N / α) ≠ 0 :=
    reciprocal_fractionalPart_ne_zero D₁ N hs₁ (by omega) hN α hα ha
  have hnβ (N : F[X]) (hN : N ≠ 0) : fractionalPart (atInfinity N / β) ≠ 0 :=
    reciprocal_fractionalPart_ne_zero D₂ N hs₂ (by omega) hN β hβ hb
  have hκ₁ := reciprocalOrder_nonnegative D₁ M hs₁ (by omega) hM α hα ha
  have hκ₂ := reciprocalOrder_nonnegative D₂ M hs₂ (by omega) hM β hβ hb
  rw [reciprocal_product_exponent ρ (by positivity) α β _ (pow_ne_zero _ hM)
    (hnα _ (pow_ne_zero _ hM)) (hnβ _ (pow_ne_zero _ hM))]
  congr 1
  unfold reciprocalScore
  rw [reciprocalOrder_frobenius m hp M D₁ α hd₁ ha hα (hnα M hM) hκ₁,
    reciprocalOrder_frobenius m hp M D₂ β hd₂ hb hβ (hnβ M hM) hκ₂,
    natDegree_pow]
  push_cast
  ring

/-- The same seed gives the radical product formula once both
reciprocal orders are positive and the powers are sufficiently large. -/
theorem radical_witness_prime_power_identity {p : ℕ} [ExpChar F p]
    (hp : Odd p) (M D₁ D₂ : F[X]) (α β : F⸨X⸩)
    (hM : M ≠ 0) (hd₁ : D₁.natDegree = 2) (hd₂ : D₂.natDegree = 2)
    (hs₁ : Squarefree D₁) (hs₂ : Squarefree D₂)
    (ha : α ^ 2 = atInfinity D₁) (hb : β ^ 2 = atInfinity D₂)
    (hα : α ≠ 0) (hβ : β ≠ 0)
    (hκ₁ : 1 ≤ reciprocalOrder α M) (hκ₂ : 1 ≤ reciprocalOrder β M)
    (ρ : ℝ) (hρ : 1 < ρ) (m : ℕ) (hlarge : 1 < p ^ m) :
    littlewoodProduct ρ α β (M ^ p ^ m) =
      ρ ^ (2 - (p ^ m : ℕ) * reciprocalScore α β M) := by
  have hq : (1 : ℤ) < (p ^ m : ℕ) := by exact_mod_cast hlarge
  have hmul₁ : ((p ^ m : ℕ) : ℤ) ≤ (p ^ m : ℕ) * reciprocalOrder α M :=
    le_mul_of_one_le_right (by positivity) hκ₁
  have hmul₂ : ((p ^ m : ℕ) : ℤ) ≤ (p ^ m : ℕ) * reciprocalOrder β M :=
    le_mul_of_one_le_right (by positivity) hκ₂
  have ea := scaled_multiplier_from_fractional m hp M D₁ 1 α hd₁ ha hα one_ne_zero
    (reciprocal_fractionalPart_ne_zero D₁ M hs₁ (by omega) hM α hα ha)
    (by simpa only [natDegree_one, Nat.cast_zero, zero_add] using lt_of_lt_of_le hq hmul₁)
  have eb := scaled_multiplier_from_fractional m hp M D₂ 1 β hd₂ hb hβ one_ne_zero
    (reciprocal_fractionalPart_ne_zero D₂ M hs₂ (by omega) hM β hβ hb)
    (by simpa only [natDegree_one, Nat.cast_zero, zero_add] using lt_of_lt_of_le hq hmul₂)
  simp only [one_mul, natDegree_one, Nat.cast_zero, zero_add] at ea eb
  rw [radical_product_exponent ρ (by positivity) α β _ (pow_ne_zero _ hM)
    (radical_fractionalPart_ne_zero D₁ _ hs₁ (by omega) (pow_ne_zero _ hM) α hα ha)
    (radical_fractionalPart_ne_zero D₂ _ hs₂ (by omega) (pow_ne_zero _ hM) β hβ hb)]
  congr 1
  unfold radicalScore reciprocalScore
  rw [ea, eb, natDegree_pow]
  push_cast
  ring

/-- Proposition equiv: over an arbitrary odd-characteristic field, the
normalized radical Littlewood property, the reciprocal property and
existence of a positive first-kind witness are equivalent. -/
theorem normalized_first_kind_witness_equivalence {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp : Odd p) (h₂ : (2 : F) ≠ 0)
    (D₁ D₂ : F[X]) (hd₁ : D₁.natDegree = 2) (hd₂ : D₂.natDegree = 2)
    (hs₁ : Squarefree D₁) (hs₂ : Squarefree D₂)
    (α β : F⸨X⸩) (ha : α ^ 2 = atInfinity D₁) (hb : β ^ 2 = atInfinity D₂)
    (had : laurentDegree α = 1) (hbd : laurentDegree β = 1)
    (hal : α.leadingCoeff = 1) (hbl : β.leadingCoeff = 1)
    (ρ : ℝ) (hρ : 1 < ρ) :
    (LaurentLittlewood ρ α β ↔ LaurentLittlewood ρ α⁻¹ β⁻¹) ∧
    (LaurentLittlewood ρ α⁻¹ β⁻¹ ↔ ∃ M : F[X], M ≠ 0 ∧ 1 ≤ reciprocalScore α β M) := by
  have hp₁ : 1 < p := (Fact.out : p.Prime).one_lt
  have hα : α ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mp (hal ▸ one_ne_zero)
  have hβ : β ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mp (hbl ▸ one_ne_zero)
  let W : Prop := ∃ M : F[X], M ≠ 0 ∧ 1 ≤ reciprocalScore α β M
  have hrad : LaurentLittlewood ρ α β → W := by
    intro hL
    by_contra hn
    have hn' : ∀ M : F[X], M ≠ 0 → ¬ 1 ≤ reciprocalScore α β M := by
      intro M hM hs
      exact hn ⟨M, hM, hs⟩
    exact (not_laurentLittlewood_of_lower_bound ρ (ρ ^ (-4 : ℤ)) (by positivity) α β
      (fun N hN => radical_lower_bound_of_no_witness hp ρ hρ D₁ D₂ N
        hs₁ hs₂ hd₁ hd₂ hN α β hα hβ ha hb hn')) hL
  have hrec : LaurentLittlewood ρ α⁻¹ β⁻¹ → W := by
    intro hL
    by_contra hn
    have hn' : ∀ M : F[X], M ≠ 0 → ¬ 1 ≤ reciprocalScore α β M := by
      intro M hM hs
      exact hn ⟨M, hM, hs⟩
    exact (not_laurentLittlewood_of_lower_bound ρ (ρ ^ (-2 : ℤ)) (by positivity) α⁻¹ β⁻¹
      (fun N hN => reciprocal_lower_bound_of_no_witness ρ hρ D₁ D₂ N
        hs₁ hs₂ (by omega) (by omega) hN α β hα hβ ha hb hn')) hL
  have hbackRec : W → LaurentLittlewood ρ α⁻¹ β⁻¹ := by
    rintro ⟨M, hM, hscore⟩
    unfold LaurentLittlewood
    apply littlewood_infimum_zero ρ (by linarith) α⁻¹ β⁻¹
    apply power_saving_implies_littlewood hp₁ hρ M hM α⁻¹ β⁻¹ (-2)
      (reciprocalScore α β M) hscore
    intro m
    rw [reciprocal_witness_prime_power_identity hp M D₁ D₂ α β hM hd₁ hd₂
      hs₁ hs₂ ha hb hα hβ ρ hρ m]
    congr 1
    ring
  have hbackRad : W → LaurentLittlewood ρ α β := by
    rintro ⟨M, hM, hscore⟩
    have hle₁ := reciprocalOrder_le_natDegree D₁ M hM hd₁ hs₁ h₂ α ha had hal
    have hle₂ := reciprocalOrder_le_natDegree D₂ M hM hd₂ hs₂ h₂ β hb hbd hbl
    unfold reciprocalScore at hscore
    have hκ₁ : 1 ≤ reciprocalOrder α M := by omega
    have hκ₂ : 1 ≤ reciprocalOrder β M := by omega
    unfold LaurentLittlewood
    apply littlewood_infimum_zero ρ (by linarith) α β
    apply eventual_fieldpair_power_saving_implies_littlewood hp₁ hρ 1 M one_ne_zero hM
      α β 2 (reciprocalScore α β M) (by simpa [reciprocalScore] using hscore) 1
    intro m hm
    rw [one_mul]
    apply radical_witness_prime_power_identity hp M D₁ D₂ α β hM hd₁ hd₂
      hs₁ hs₂ ha hb hα hβ hκ₁ hκ₂ ρ hρ
    exact (Nat.lt_pow_self hp₁ : m < p ^ m).trans_le' hm
  exact ⟨⟨fun h => hbackRec (hrad h), fun h => hbackRad (hrec h)⟩, ⟨hrec, hbackRec⟩⟩

end
end Littlewood
