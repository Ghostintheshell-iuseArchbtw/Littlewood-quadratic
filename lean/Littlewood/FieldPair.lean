import Littlewood.ReciprocalTheorem

namespace Littlewood

noncomputable section

open Polynomial
open scoped LaurentSeries

variable {F : Type*} [Field F]

theorem fractionalPart_add_atInfinity (P : F[X]) (x : F⸨X⸩) :
    fractionalPart (atInfinity P + x) = fractionalPart x := by
  have e : polynomialPart (atInfinity P + x) = P + polynomialPart x := by
    ext n
    rw [polynomialPart_coeff, HahnSeries.coeff_add, atInfinity_coeff, if_pos (by omega),
      neg_neg, Int.toNat_natCast, coeff_add, polynomialPart_coeff]
  rw [fractionalPart, e, map_add, add_sub_add_left_eq_sub]
  rfl

theorem scaled_multiplier_from_fractional {p : ℕ} [ExpChar F p] (m : ℕ) (hp : Odd p)
    (M D R : F[X]) (γ : F⸨X⸩) (hD : D.natDegree = 2) (hγ : γ ^ 2 = atInfinity D)
    (hγ₀ : γ ≠ 0) (hR : R ≠ 0) (hE : fractionalPart (atInfinity M / γ) ≠ 0)
    (hneg : (R.natDegree : ℤ) + 1 < (p ^ m : ℕ) * reciprocalOrder γ M) :
    laurentDegree (fractionalPart (atInfinity (R * M ^ p ^ m) * γ)) =
      (R.natDegree : ℤ) + 1 - (p ^ m : ℕ) * reciprocalOrder γ M := by
  obtain ⟨k, hQ⟩ := hp.pow (n := m)
  let x := atInfinity M / γ
  have hD₀ : D ≠ 0 := by intro e; rw [e, natDegree_zero] at hD; omega
  have hsum : x = atInfinity (polynomialPart x) + fractionalPart x := by unfold fractionalPart; ring
  have hdeg : laurentDegree (fractionalPart x) = -reciprocalOrder γ M - 1 := by
    unfold reciprocalOrder
    ring
  exact multiplier_scaled_error M (polynomialPart x) D R γ (fractionalPart x) m k
    hQ hD hD₀ hR hγ hγ₀ hE hsum _ hdeg hneg

/-- The polynomial part of a rational numerator clears exactly. -/
theorem fieldpair_cancel_denominator (M A B C₁ C₂ : F[X]) (γ : F⸨X⸩) (hC₁ : C₁ ≠ 0) :
    fractionalPart (atInfinity (C₁ * C₂ * M) * ((atInfinity A + atInfinity B * γ) / atInfinity C₁)) =
      fractionalPart (atInfinity (C₂ * B * M) * γ) := by
  have he : atInfinity (C₁ * C₂ * M) * ((atInfinity A + atInfinity B * γ) / atInfinity C₁) =
      atInfinity (C₂ * M * A) + atInfinity (C₂ * B * M) * γ := by
    simp only [map_mul]
    field_simp [atInfinity_ne_zero hC₁]
  rw [he, fractionalPart_add_atInfinity]

theorem fieldpair_power_saving_of_witness [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp : Odd p) (M D₁ D₂ A₁ B₁ C₁ A₂ B₂ C₂ : F[X]) (α β : F⸨X⸩)
    (hMd : 0 < M.natDegree) (hD₁ : D₁.natDegree = 2) (hD₂ : D₂.natDegree = 2)
    (hs₁ : Squarefree D₁) (hs₂ : Squarefree D₂)
    (hα : α ^ 2 = atInfinity D₁) (hβ : β ^ 2 = atInfinity D₂) (hα₀ : α ≠ 0) (hβ₀ : β ≠ 0)
    (hB₁ : B₁ ≠ 0) (hB₂ : B₂ ≠ 0) (hC₁ : C₁ ≠ 0) (hC₂ : C₂ ≠ 0)
    (hκ₁ : 1 ≤ reciprocalOrder α M) (hκ₂ : 1 ≤ reciprocalOrder β M) :
    let θ := (atInfinity A₁ + atInfinity B₁ * α) / atInfinity C₁
    let φ := (atInfinity A₂ + atInfinity B₂ * β) / atInfinity C₂
    let C₀ := C₁ * C₂
    let c := (2 : ℤ) + C₀.natDegree + (C₂ * B₁).natDegree + (C₁ * B₂).natDegree
    ∃ cutoff : ℕ, ∀ m ≥ cutoff, ∀ ρ : ℝ, 1 < ρ →
      let N := C₀ * M ^ (Fintype.card F) ^ m
      N ≠ 0 ∧ N.natDegree = C₀.natDegree + Fintype.card F ^ m * M.natDegree ∧
      littlewoodProduct ρ θ φ N = ρ ^ (c - (Fintype.card F ^ m : ℕ) * reciprocalScore α β M) := by
  dsimp only
  let R₁ := C₂ * B₁
  let R₂ := C₁ * B₂
  let C₀ := C₁ * C₂
  let θ := (atInfinity A₁ + atInfinity B₁ * α) / atInfinity C₁
  let φ := (atInfinity A₂ + atInfinity B₂ * β) / atInfinity C₂
  let c := (2 : ℤ) + C₀.natDegree + R₁.natDegree + R₂.natDegree
  have hM : M ≠ 0 := by intro e; rw [e, natDegree_zero] at hMd; omega
  have hC : C₀ ≠ 0 := mul_ne_zero hC₁ hC₂
  have hR₁ : R₁ ≠ 0 := mul_ne_zero hC₂ hB₁
  have hR₂ : R₂ ≠ 0 := mul_ne_zero hC₁ hB₂
  have hE₁ := reciprocal_fractionalPart_ne_zero D₁ M hs₁ (by omega) hM α hα₀ hα
  have hE₂ := reciprocal_fractionalPart_ne_zero D₂ M hs₂ (by omega) hM β hβ₀ hβ
  obtain ⟨s, _, hcard⟩ := FiniteField.card F p
  have hq₀ : 1 < Fintype.card F := Fintype.one_lt_card
  refine ⟨R₁.natDegree + R₂.natDegree + 2, ?_⟩
  intro m hm ρ hρ
  let q := Fintype.card F ^ m
  let N := C₀ * M ^ q
  have hq : q = p ^ ((s : ℕ) * m) := by dsimp [q]; rw [hcard, pow_mul]
  have hN : N ≠ 0 := mul_ne_zero hC (pow_ne_zero _ hM)
  have hNd : N.natDegree = C₀.natDegree + q * M.natDegree := by
    rw [natDegree_mul hC (pow_ne_zero q hM), natDegree_pow]
  have hqm : m ≤ q := Nat.le_of_lt (Nat.lt_pow_self hq₀)
  have hneg₁ : (R₁.natDegree : ℤ) + 1 < q * reciprocalOrder α M := by
    have hh : (m : ℤ) ≤ (q : ℤ) := by exact_mod_cast hqm
    have hqq : (0 : ℤ) ≤ (q : ℤ) := by positivity
    nlinarith [mul_nonneg hqq (show 0 ≤ reciprocalOrder α M - 1 by omega)]
  have hneg₂ : (R₂.natDegree : ℤ) + 1 < q * reciprocalOrder β M := by
    have hh : (m : ℤ) ≤ (q : ℤ) := by exact_mod_cast hqm
    have hqq : (0 : ℤ) ≤ (q : ℤ) := by positivity
    nlinarith [mul_nonneg hqq (show 0 ≤ reciprocalOrder β M - 1 by omega)]
  have he₁ := scaled_multiplier_from_fractional ((s : ℕ) * m) hp M D₁ R₁ α hD₁ hα hα₀ hR₁ hE₁
    (hq ▸ hneg₁)
  have he₂ := scaled_multiplier_from_fractional ((s : ℕ) * m) hp M D₂ R₂ β hD₂ hβ hβ₀ hR₂ hE₂
    (hq ▸ hneg₂)
  rw [← hq] at he₁ he₂
  have eq₁ : fractionalPart (atInfinity N * θ) = fractionalPart (atInfinity (R₁ * M ^ q) * α) :=
    fieldpair_cancel_denominator _ A₁ B₁ C₁ C₂ α hC₁
  have eq₂ : fractionalPart (atInfinity N * φ) = fractionalPart (atInfinity (R₂ * M ^ q) * β) := by
    have e : N = C₂ * C₁ * M ^ q := by dsimp [N, C₀]; ring
    rw [e]
    exact fieldpair_cancel_denominator _ A₂ B₂ C₂ C₁ β hC₂
  have hn₁ : fractionalPart (atInfinity N * θ) ≠ 0 := by
    intro e
    rw [eq₁] at e
    rw [e] at he₁
    simp [laurentDegree] at he₁
    omega
  have hn₂ : fractionalPart (atInfinity N * φ) ≠ 0 := by
    intro e
    rw [eq₂] at e
    rw [e] at he₂
    simp [laurentDegree] at he₂
    omega
  change N ≠ 0 ∧ N.natDegree = C₀.natDegree + q * M.natDegree ∧ littlewoodProduct ρ θ φ N = _
  refine ⟨hN, hNd, ?_⟩
  unfold littlewoodProduct polynomialNorm fractionalNorm
  simp only [if_neg hN, if_neg hn₁, if_neg hn₂, hNd, eq₁, eq₂, he₁, he₂,
    ← zpow_add₀ (show ρ ≠ 0 by positivity)]
  congr 1
  change _ = c - (q : ℤ) * reciprocalScore α β M
  unfold reciprocalScore c
  push_cast
  ring

end
end Littlewood
