import Littlewood.CoefficientRecurrence
import Littlewood.Compatibility
import Littlewood.Elimination

namespace Littlewood

noncomputable section

open Polynomial PowerSeries

variable {F : Type*} [Field F]

theorem large_characteristic_quartic_contradiction [Finite F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp : Odd p) (hp₅ : 5 ≤ p) (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0)
    (A B : F) (hA : A ≠ 0) (hB : B ≠ 0) (hR : resultant A B ≠ 0)
    (h : F⟦X⟧) (hfix : h = (digitPolynomial p A B : F⟦X⟧) * h ^ p)
    (hfree : ∀ r : ℕ, 0 < r → r < p →
      zeroFree (cartier (frobeniusEquiv F p) p r (distinguishedNumerator A * h)))
    (hdet : ∀ r : ℤ, 0 ≤ r → r < p → det (column p (digitPolynomial p A B) r)
      (column p (digitPolynomial p A B) (r - 1)) ≠ 0) : False := by
  let T := digitPolynomial p A B
  let v := column p T
  let t := intCoeff T
  let V := normalizedColumnCoeff p T
  have ht₀ : t 0 = 1 := by
    change (digitPolynomial p A B).coeff 0 = 1
    rw [digitPolynomial, coeff_zero_eq_eval_zero, eval_pow, eval_quartic]
    simp
  have htₘ : t (-1) = 0 := by simp [t, intCoeff]
  have htₘ₂ : t (-2) = 0 := by simp [t, intCoeff]
  have htₘ₃ : t (-3) = 0 := by simp [t, intCoeff]
  have e₁ := digit_coefficient_recurrence hp A B 1 (by decide)
  change quarticRecurrence A B 1 t = 0 at e₁
  norm_num [quarticRecurrence, ht₀, htₘ₂, htₘ₃] at e₁
  have ht₁ : t 1 = 2 := by
    have e : 2 * (t 1 - 2) = 0 := by linear_combination e₁
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left h₂)
  have e₂ := digit_coefficient_recurrence hp A B 2 (by decide)
  change quarticRecurrence A B 2 t = 0 at e₂
  norm_num [quarticRecurrence, ht₁, ht₀, htₘ] at e₂
  have h₄ : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h₂ h₂
  have ht₂ : t 2 = A - 2 * B + 4 := by
    have e : 4 * (t 2 - (A - 2 * B + 4)) = 0 := by linear_combination e₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left h₄)
  have e₃ := digit_coefficient_recurrence hp A B 3 (by decide)
  change quarticRecurrence A B 3 t = 0 at e₃
  norm_num [quarticRecurrence, ht₂, ht₁, ht₀, htₘ] at e₃
  have h₆ : (6 : F) ≠ 0 := by rw [show (6 : F) = 2 * 3 by ring]; exact mul_ne_zero h₂ h₃
  have ht₃ : t 3 = 4 * (A - 3 * B + 2) := by
    have e : 6 * (t 3 - 4 * (A - 3 * B + 2)) = 0 := by linear_combination e₃
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left h₆)
  have hH : t ((p : ℤ) - 1) ≠ 0 := by
    have e := hdet 0 (by omega) (by omega)
    change det (t 0, t ((p : ℤ) + 0)) (t (-1), t ((p : ℤ) + -1)) ≠ 0 at e
    simpa [det, ht₀, htₘ, sub_eq_add_neg] using e
  have hVm : V (-1) = 1 := by
    change (t ((p : ℤ) + -1) - t p * t (-1)) / t ((p : ℤ) - 1) = 1
    rw [htₘ, mul_zero, sub_zero, ← sub_eq_add_neg, div_self hH]
  have hV₀ : V 0 = 0 := by
    change (t ((p : ℤ) + 0) - t p * t 0) / t ((p : ℤ) - 1) = 0
    simp [ht₀]
  obtain ⟨s, hs, hcomp, _⟩ := quartic_compatibility hp h₂ A B hA h hfix hfree hdet
  let a := det (v 1) (v (-1)) / det (v 0) (v (-1))
  let b := det (v 0) (v 1) / det (v 0) (v (-1))
  have hdet₀ : det (v 0) (v (-1)) ≠ 0 := hdet 0 (by omega) (by omega)
  have e := overlap_coordinates (v 0) (v (-1)) (v 1) hdet₀
  change columnMap (v 0) (v (-1)) (a,b) = v 1 at e
  have ea := congrArg Prod.fst e
  change a * t 0 + b * t (-1) = t 1 at ea
  have ha : a = 2 := by simpa [ht₀, htₘ, ht₁] using ea
  have eb := congrArg Prod.snd e
  change a * t ((p : ℤ) + 0) + b * t ((p : ℤ) + -1) = t ((p : ℤ) + 1) at eb
  rw [add_zero, ← sub_eq_add_neg, ha] at eb
  have hbs := (hcomp 1 (by omega) (by omega)).2.1
  change b + A = a * s at hbs
  rw [ha] at hbs
  have hV₁ : V 1 = -A + 2 * s := by
    change (t ((p : ℤ) + 1) - t p * t 1) / t ((p : ℤ) - 1) = _
    rw [div_eq_iff hH, ht₁]
    linear_combination -eb + t ((p : ℤ) - 1) * hbs
  have f₂ := normalized_coefficient_recurrence hp A B 2 (by decide) hH
  change quarticRecurrence A B 2 V = 0 at f₂
  norm_num [quarticRecurrence, hVm, hV₀, hV₁] at f₂
  have hV₂ : V 2 = -4 * A + 6 * s := by
    have e : 4 * (V 2 - (-4 * A + 6 * s)) = 0 := by linear_combination f₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left h₄)
  have f₃ := normalized_coefficient_recurrence hp A B 3 (by decide) hH
  change quarticRecurrence A B 3 V = 0 at f₃
  norm_num [quarticRecurrence, hVm, hV₀, hV₁, hV₂] at f₃
  have hV₃ : 3 * V 3 = -5 * A ^ 2 + 8 * A * B + 8 * A * s - 32 * A - 16 * B * s + 44 * s := by
    have e : 2 * (3 * V 3 - (-5 * A ^ 2 + 8 * A * B + 8 * A * s - 32 * A - 16 * B * s + 44 * s)) = 0 := by
      linear_combination f₃
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left h₂)
  have he₂ := normalized_compatibility_determinant p T A _ s 2 hH ((hcomp 2 (by omega) (by omega)).2.2)
  change (t 2 + A * t 0) * (V 1 + s * V 0) - (t 1 + s * t 0) * (V 2 + A * V 0) = 0 at he₂
  simp only [ht₀, ht₁, ht₂, hV₀, hV₁, hV₂, mul_one, mul_zero, add_zero] at he₂
  have he₃ := normalized_compatibility_determinant p T A _ s 3 hH ((hcomp 3 (by omega) (by omega)).2.2)
  change (t 3 + A * t 1) * (V 2 + s * V 1) - (t 2 + s * t 1) * (V 3 + A * V 1) = 0 at he₃
  rw [ht₁, ht₂, ht₃, hV₁, hV₂, mul_comm A 2, mul_comm s 2] at he₃
  exact large_characteristic_elimination h₂ h₃ hB hs hR hV₃ he₂ he₃

end
end Littlewood
