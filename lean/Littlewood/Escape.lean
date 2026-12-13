import Littlewood.CharacteristicThree
import Littlewood.LargeCharacteristic
import Littlewood.SearchBound

namespace Littlewood

noncomputable section

open Polynomial PowerSeries

variable {F : Type*} [Field F] [Finite F]

theorem quartic_first_section_escape {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp : Odd p) (A B : F) (hA : A ≠ 0) (hB : B ≠ 0) (hR : resultant A B ≠ 0)
    (h : F⟦X⟧) (hD : (quartic A B : F⟦X⟧) * h ^ 2 = 1) :
    ∃ r n : ℕ, 0 < r ∧ r < p ∧ coeff (p * n + r) (distinguishedNumerator A * h) = 0 := by
  have hp₂ := (Fact.out : p.Prime).two_le
  have hp₃ : 3 ≤ p := by obtain ⟨k, hk⟩ := hp; omega
  have h₂ : (2 : F) ≠ 0 := by
    intro e
    exact (show ¬ p ≤ 2 by omega) (Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff F p 2).mp e))
  have hSq : Squarefree (quartic A B) := (quartic_squarefree_iff A B h₂ hA hB).mpr hR
  by_cases hsing : ∃ r : ℤ, 0 ≤ r ∧ r < p ∧
      det (column p (digitPolynomial p A B) r) (column p (digitPolynomial p A B) (r - 1)) = 0
  · obtain ⟨n, hn⟩ := singular_first_section_zero hp₃ hp (r := 1) (by omega) (by omega)
      A B hA hSq hD hsing
    exact ⟨1, n, by omega, by omega, hn⟩
  · have hdet (r : ℤ) (hr₀ : 0 ≤ r) (hr : r < p) :
        det (column p (digitPolynomial p A B) r) (column p (digitPolynomial p A B) (r - 1)) ≠ 0 :=
      fun e => hsing ⟨r, hr₀, hr, e⟩
    have hfix : h = (digitPolynomial p A B : F⟦X⟧) * h ^ p := by
      simpa only [digitPolynomial, Polynomial.coe_pow] using
        inverse_square_root_cartier_form _ h hp hD
    by_contra hn
    have hfree (r : ℕ) (hr₀ : 0 < r) (hr : r < p) :
        zeroFree (cartier (frobeniusEquiv F p) p r (distinguishedNumerator A * h)) := by
      intro i e
      rw [coeff_cartier, ← map_zero (frobeniusEquiv F p).symm,
        (frobeniusEquiv F p).symm.injective.eq_iff] at e
      exact hn ⟨r, i, hr₀, hr, e⟩
    by_cases he : p = 3
    · subst p
      exact char_three_quartic_contradiction A B h₂ hA hB hR h hfix hfree hdet
    · have hp₅ : 5 ≤ p := by obtain ⟨k, hk⟩ := hp; omega
      have h₃ : (3 : F) ≠ 0 := by
        intro e
        exact (show ¬ p ≤ 3 by omega) (Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff F p 3).mp e))
      exact large_characteristic_quartic_contradiction hp hp₅ h₂ h₃ A B hA hB hR h hfix hfree hdet

theorem distinguished_quartic_has_zero {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp : Odd p) (A B : F) (hA : A ≠ 0) (hB : B ≠ 0) (hR : resultant A B ≠ 0)
    (h : F⟦X⟧) (h₀ : constantCoeff h = 1) (hD : (quartic A B : F⟦X⟧) * h ^ 2 = 1) :
    ∃ n : ℕ, 2 ≤ n ∧ coeff n (distinguishedNumerator A * h) = 0 := by
  have hp₂ := (Fact.out : p.Prime).two_le
  have hp₃ : 3 ≤ p := by obtain ⟨k, hk⟩ := hp; omega
  have h₂ : (2 : F) ≠ 0 := by
    intro e
    exact (show ¬ p ≤ 2 by omega) (Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff F p 2).mp e))
  obtain ⟨r, n, hr₀, hr, hn⟩ := quartic_first_section_escape hp A B hA hB hR h hD
  obtain ⟨e₀, e₁⟩ := distinguished_initial_coefficients h₂ h₀ hD
  refine ⟨p * n + r, ?_, hn⟩
  by_contra! e
  rcases (show p * n + r = 0 ∨ p * n + r = 1 by omega) with e' | e'
  · rw [e', e₀] at hn
    exact one_ne_zero hn
  · rw [e', e₁] at hn
    exact h₂ hn

end
end Littlewood
