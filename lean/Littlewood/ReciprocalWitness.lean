import Littlewood.BoundedEscape
import Littlewood.DicksonDegree
import Littlewood.ResolventSubstitution
import Littlewood.SquarefreeDenominator

namespace Littlewood

noncomputable section

open scoped LaurentSeries Polynomial PowerSeries

variable {F : Type*} [Field F]

/-- The reciprocal approximation order is used when the fractional part is
nonzero, in which case its degree determines the order exactly. -/
def reciprocalOrder (γ : F⸨X⸩) (P : F[X]) : ℤ :=
  -laurentDegree (fractionalPart (atInfinity P / γ)) - 1

def reciprocalScore (α β : F⸨X⸩) (P : F[X]) : ℤ :=
  reciprocalOrder α P + reciprocalOrder β P - P.natDegree

theorem coprime_reciprocal_witness [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp : Odd p) (h₂ : (2 : F) ≠ 0) (A B : F) (hA : A ≠ 0) (hB : B ≠ 0) (hR : resultant A B ≠ 0)
    (α β : F⸨X⸩) (hα : α ^ 2 = atInfinity ((Polynomial.X : F[X]) ^ 2 + Polynomial.C A))
    (hβ : β ^ 2 = atInfinity ((Polynomial.X - 1) ^ 2 + Polynomial.C B))
    (hα₀ : α.coeff (-1) = 1) (hαbelow : ∀ i < -1, α.coeff i = 0) (hβ₀ : β.coeff (-1) = 1) :
    ∃ P : F[X], 0 < P.natDegree ∧
      1 ≤ reciprocalOrder α P ∧ 1 ≤ reciprocalOrder β P ∧ 1 ≤ reciprocalScore α β P := by
  obtain ⟨h, ⟨h₀, hd⟩, _⟩ := quartic_normalized_series A B h₂
  obtain ⟨n, hn, _, hzero⟩ := distinguished_quartic_bounded_escape hp A B hA hB hR h h₀ hd
  let P := (dicksonPair A n).1
  have hPdeg : P.natDegree = n := (dickson_degree_leadingCoeff A h₂ n).1
  have hP : P ≠ 0 := by intro e; rw [e, Polynomial.natDegree_zero] at hPdeg; omega
  have hbn : β ≠ 0 := by intro e; simp [e] at hβ₀
  let D := ((Polynomial.X : F[X]) - 1) ^ 2 + Polynomial.C B
  have hD : Squarefree D := by
    simpa only [Polynomial.C_1] using (quadratic_radicand_separable (1 : F) B h₂ hB).squarefree
  have hDdeg : 0 < D.natDegree := by
    have e : D.natDegree = 2 := by simpa only [Polynomial.C_1] using quadratic_radicand_degree (1 : F) B
    omega
  have ee := distinguished_coeff_resolvent_moment A B h₂ β hβ hβ₀ h h₀ hd n (by omega)
  rw [hzero] at ee
  have hm : (atInfinity P / β).coeff 1 = 0 := (mul_eq_zero.mp ee.symm).resolve_left h₂
  have hfrac := reciprocal_fractionalPart_ne_zero D P hD hDdeg hP β hbn hβ
  have hbdeg := fractionalDegree_le_neg_two _ hfrac hm
  have hbOrder : 1 ≤ reciprocalOrder β P := by unfold reciprocalOrder; omega
  have haOrder : reciprocalOrder α P = n := by
    have e := (dickson_normalized_radical_fractional_degree A hA h₂ α hα hα₀ hαbelow n).2
    unfold reciprocalOrder
    change -laurentDegree (fractionalPart (atInfinity (dicksonPair A n).1 / α)) - 1 = _
    rw [e]
    ring
  refine ⟨P, by omega, by omega, hbOrder, ?_⟩
  unfold reciprocalScore
  rw [haOrder, hPdeg]
  omega

end
end Littlewood
