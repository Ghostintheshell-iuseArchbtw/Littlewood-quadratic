import Littlewood.FirstKind
import Littlewood.Laurent

namespace Littlewood

noncomputable section

open scoped LaurentSeries Polynomial PowerSeries

variable {F : Type*} [Field F]

def dicksonGenerating (A : F) : F[X]⟦X⟧ :=
  PowerSeries.mk (fun n => if n = 0 then 1 else 2 * (dicksonPair A n).1)

/-- The generating function in `F[t][[x]]`, with its denominator cleared. -/
theorem dickson_generating_identity (A : F) :
    (1 - PowerSeries.C (2 * (Polynomial.X : F[X])) * PowerSeries.X -
      PowerSeries.C (Polynomial.C A) * PowerSeries.X ^ 2) * dicksonGenerating A =
      1 + PowerSeries.C (Polynomial.C A) * PowerSeries.X ^ 2 := by
  have he : (1 - PowerSeries.C (2 * (Polynomial.X : F[X])) * PowerSeries.X -
      PowerSeries.C (Polynomial.C A) * PowerSeries.X ^ 2) * dicksonGenerating A =
      dicksonGenerating A - PowerSeries.C (2 * (Polynomial.X : F[X])) *
        (PowerSeries.X ^ 1 * dicksonGenerating A) -
          PowerSeries.C (Polynomial.C A) * (PowerSeries.X ^ 2 * dicksonGenerating A) := by
    rw [pow_one]
    ring
  rw [he]
  apply PowerSeries.ext
  intro n
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    dicksonGenerating, PowerSeries.coeff_mk, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  rcases n with _ | (_ | (_ | n))
  · simp
  · simp [dicksonPair]
  · norm_num [dicksonPair]
    ring
  · have h₁ : n + 3 - 1 = n + 2 := by omega
    have h₂ : n + 3 - 2 = n + 1 := by omega
    change (if n + 3 = 0 then _ else _) - _ * (if 1 ≤ n + 3 then _ else _) -
      _ * (if 2 ≤ n + 3 then _ else _) = _
    rw [if_neg (by omega : n + 3 ≠ 0), if_pos (by omega : 1 ≤ n + 3), if_pos (by omega : 2 ≤ n + 3), h₁, h₂]
    simp only [show n + 2 ≠ 0 by omega, show n + 1 ≠ 0 by omega, show n + 3 ≠ 2 by omega,
      show n + 3 ≠ 0 by omega, if_false]
    rw [show n + 3 = (n + 1) + 2 by omega]
    simp only [dicksonPair]
    ring

def resolventMoment (β : F⸨X⸩) (P : F[X]) : F := ((atInfinity P) / β).coeff 1

/-- The moment of `t^j` is the coefficient of `t^(-j-1)` in the
reciprocal Laurent radical. -/
theorem resolvent_monomial_moment (β : F⸨X⸩) (j : ℕ) :
    resolventMoment β (Polynomial.X ^ j) = (β⁻¹).coeff ((j : ℤ) + 1) := by
  have e : atInfinity (Polynomial.X : F[X]) = HahnSeries.single (-1 : ℤ) 1 := by simp [atInfinity]
  unfold resolventMoment
  rw [map_pow, e, HahnSeries.single_pow, one_pow, div_eq_mul_inv,
    show j • (-1 : ℤ) = -(j : ℤ) by simp,
    show (1 : ℤ) = ((j : ℤ) + 1) + -(j : ℤ) by omega,
    HahnSeries.coeff_single_mul_add, one_mul]
  congr 1
  omega

end
end Littlewood
