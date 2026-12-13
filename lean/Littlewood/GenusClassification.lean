import Littlewood.LaurentLeading
import Littlewood.SquarefreeDenominator

namespace Littlewood

noncomputable section

open Polynomial
open scoped LaurentSeries

variable {F : Type*} [Field F]

/-- External geometric input for the smooth projective model with function
field `F(t)(sqrt(D))`. The argument `geometricGenus D` denotes the genus of
that model after base change to an algebraic closure. The field has
characteristic different from two and `D` is separable of positive even
degree. The degree-two map to the projective line is tame, with one branch
point over each root of `D` and none at infinity. Thus Riemann–Hurwitz gives
`2g - 2 = deg D - 4`. See Stacks Project, Lemmas 53.12.2 and 53.12.4
(`https://stacks.math.columbia.edu/tag/0C1B`).

This is a proposition passed to any theorem that uses the formula. Lean
does not assign a geometric meaning to the function `geometricGenus`. -/
def TameQuadraticGenusFormula (geometricGenus : F[X] → ℕ) : Prop :=
  (2 : F) ≠ 0 → ∀ D : F[X], D.Separable → 0 < D.natDegree → Even D.natDegree →
    2 * (geometricGenus D : ℤ) - 2 = (D.natDegree : ℤ) - 4

theorem tame_quadratic_genus_zero_iff_degree_two (geometricGenus : F[X] → ℕ)
    (hRH : TameQuadraticGenusFormula geometricGenus) (h₂ : (2 : F) ≠ 0)
    (D : F[X]) (hD : D.Separable) (hpos : 0 < D.natDegree) (heven : Even D.natDegree) :
    geometricGenus D = 0 ↔ D.natDegree = 2 := by
  have e := hRH h₂ D hD hpos heven
  omega

theorem perfect_of_algebraic_prime_field {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) F] : PerfectField F :=
  Algebra.IsAlgebraic.perfectField (K := ZMod p)

theorem polynomial_squarefree_part (P : F[X]) (hP : P ≠ 0) :
    ∃ D S : F[X], Squarefree D ∧ P = D * S ^ 2 := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit u hu => exact ⟨u, 1, hu.squarefree, by simp⟩
  | mul P q hP hq ih =>
    obtain ⟨D, S, hD, e⟩ := ih (mul_ne_zero_iff.mp hP).2
    by_cases h : q ∣ D
    · obtain ⟨E, hE⟩ := h
      exact ⟨E, q * S, hD.squarefree_of_dvd ⟨q, by rw [hE, mul_comm]⟩, by rw [e, hE]; ring⟩
    · exact ⟨q * D, S, squarefree_mul_iff.mpr ⟨hq.isRelPrime_iff_not_dvd.mpr h, hq.squarefree, hD⟩,
        by rw [e]; ring⟩

def IsLaurentRational (x : F⸨X⸩) : Prop :=
  ∃ P Q : F[X], Q ≠ 0 ∧ x = atInfinity P / atInfinity Q

/-- Clear the denominator of a rational radicand, remove square factors and
use the Laurent order and leading coefficient to recover the two conditions
at infinity. This algebraic reduction does not use the genus formula. -/
theorem squarefree_embedded_model [PerfectField F] (v : F⸨X⸩) (hv : ¬ IsLaurentRational v)
    (hvsq : IsLaurentRational (v ^ 2)) :
    ∃ (D S Q : F[X]) (γ : F⸨X⸩), D.Separable ∧ 0 < D.natDegree ∧ Even D.natDegree ∧
      IsSquare D.leadingCoeff ∧ S ≠ 0 ∧ Q ≠ 0 ∧ γ ^ 2 = atInfinity D ∧
      v = atInfinity S * γ / atInfinity Q := by
  have hvn : v ≠ 0 := by
    intro e
    exact hv ⟨0, 1, one_ne_zero, by simp [e]⟩
  obtain ⟨P, Q, hQ, e⟩ := hvsq
  have hP : P ≠ 0 := by
    intro h
    rw [h, map_zero, zero_div] at e
    exact pow_ne_zero 2 hvn e
  obtain ⟨D, S, hD, he⟩ := polynomial_squarefree_part (P * Q) (mul_ne_zero hP hQ)
  have hS : S ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0), mul_zero] at he
    exact mul_ne_zero hP hQ he
  have hQ' : atInfinity Q ≠ 0 := fun ee => hQ (atInfinity_injective (ee.trans (map_zero atInfinity).symm))
  have hS' : atInfinity S ≠ 0 := fun ee => hS (atInfinity_injective (ee.trans (map_zero atInfinity).symm))
  let γ := v * atInfinity Q / atInfinity S
  have hγ : γ ^ 2 = atInfinity D := by
    have e₁ : (v * atInfinity Q) ^ 2 = atInfinity D * (atInfinity S) ^ 2 := by
      rw [mul_pow, e, show (atInfinity P / atInfinity Q) * (atInfinity Q)^2 = atInfinity (P * Q) by
        rw [map_mul]; field_simp]
      rw [he, map_mul, map_pow]
    change (v * atInfinity Q / atInfinity S) ^ 2 = _
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hS'), e₁]
  have hvγ : v = atInfinity S * γ / atInfinity Q := by dsimp [γ]; field_simp
  have hγn : γ ≠ 0 := div_ne_zero (mul_ne_zero hvn hQ') hS'
  have heven : Even D.natDegree := by
    have e' := congrArg laurentDegree hγ
    rw [laurentDegree_pow, atInfinity_degree D hD.ne_zero] at e'
    have hd : 0 ≤ laurentDegree γ := by omega
    refine ⟨(laurentDegree γ).toNat, ?_⟩
    omega
  have hl : D.leadingCoeff = γ.leadingCoeff ^ 2 := by
    have e' := congrArg HahnSeries.leadingCoeff hγ
    rwa [laurent_leadingCoeff_pow, atInfinity_leadingCoeff D hD.ne_zero, eq_comm] at e'
  have hd : 0 < D.natDegree := by
    by_contra! h
    have hz : D.natDegree = 0 := by omega
    have hconst : D = C (γ.leadingCoeff ^ 2) := by
      rw [← hl, leadingCoeff, hz]
      exact eq_C_of_natDegree_eq_zero hz
    rw [hconst, atInfinity_C, map_pow] at hγ
    have hfac : (γ - HahnSeries.C γ.leadingCoeff) * (γ + HahnSeries.C γ.leadingCoeff) = 0 := by
      linear_combination hγ
    apply hv
    rcases mul_eq_zero.mp hfac with heq | heq
    · rw [sub_eq_zero.mp heq, ← atInfinity_C, ← map_mul] at hvγ
      exact ⟨_, Q, hQ, hvγ⟩
    · have hn : γ = -HahnSeries.C γ.leadingCoeff := eq_neg_of_add_eq_zero_left heq
      rw [hn, ← map_neg, ← atInfinity_C, ← map_mul] at hvγ
      exact ⟨_, Q, hQ, hvγ⟩
  exact ⟨D, S, Q, γ, PerfectField.separable_iff_squarefree.mpr hD,
    hd, heven, ⟨γ.leadingCoeff, by simpa only [pow_two] using hl⟩, hS, hQ, hγ, hvγ⟩

end
end Littlewood
