import Mathlib

namespace Littlewood

open scoped PowerSeries
open PowerSeries

variable {F : Type*} [Field F]

private noncomputable def rootCoeff (f : F⟦X⟧) (n : ℕ) : F :=
  match n with
  | 0 => 1
  | n + 1 =>
    (coeff (n + 1) f - ∑ j ∈ Finset.range n,
      if _h : j + 1 < n + 1 ∧ n - j < n + 1 then
        rootCoeff f (j + 1) * rootCoeff f (n - j)
      else 0) / 2
termination_by n
decreasing_by exact _h.1
              exact _h.2

theorem exists_normalized_series_square_root (f : F⟦X⟧) (h₂ : (2 : F) ≠ 0)
    (hf : constantCoeff f = 1) :
    ∃ g : F⟦X⟧, constantCoeff g = 1 ∧ g ^ 2 = f := by
  let g := PowerSeries.mk (rootCoeff f)
  have hg : coeff 0 g = 1 := by rw [coeff_mk, rootCoeff]
  refine ⟨g, by rwa [← coeff_zero_eq_constantCoeff_apply], ?_⟩
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply g, hg,
      coeff_zero_eq_constantCoeff_apply, hf, one_pow]
  | succ n =>
    rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (fun ij => coeff ij.1 g * coeff ij.2 g)]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have hsum :
        (∑ x ∈ Finset.range n, coeff (x + 1) g * coeff (n + 1 - (x + 1)) g) =
        ∑ j ∈ Finset.range n,
          if _h : j + 1 < n + 1 ∧ n - j < n + 1 then
            rootCoeff f (j + 1) * rootCoeff f (n - j)
          else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      have hn := Finset.mem_range.mp hj
      have hj' : j + 1 < n + 1 ∧ n - j < n + 1 := ⟨by omega, by omega⟩
      rw [dif_pos hj', show n + 1 - (j + 1) = n - j by omega]
      simp [g]
    rw [hsum]
    simp only [Nat.sub_self, Nat.sub_zero, hg, mul_one, one_mul]
    simp only [g, coeff_mk]
    rw [rootCoeff]
    field_simp
    ring

theorem exists_unique_inverse_square_root (D : F⟦X⟧) (h₂ : (2 : F) ≠ 0)
    (hD : constantCoeff D = 1) :
    ∃! h : F⟦X⟧, constantCoeff h = 1 ∧ D * h ^ 2 = 1 := by
  have hinv : constantCoeff D⁻¹ = 1 := by rw [constantCoeff_inv, hD, inv_one]
  obtain ⟨h, h₀, hsq⟩ := exists_normalized_series_square_root _ h₂ hinv
  have hunit : D * D⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (hD ▸ one_ne_zero)
  refine ⟨h, ⟨h₀, hsq ▸ hunit⟩, ?_⟩
  intro j ⟨hj₀, hj⟩
  have hDn : D ≠ 0 := by
    intro e
    rw [e, map_zero] at hD
    exact zero_ne_one hD
  have hs : j ^ 2 = h ^ 2 := mul_left_cancel₀ hDn (hj.trans (hsq ▸ hunit).symm)
  have hz : (j - h) * (j + h) = 0 := by linear_combination hs
  have hn : j + h ≠ 0 := by
    intro e
    have e' := congrArg constantCoeff e
    rw [map_add, hj₀, h₀, map_zero] at e'
    exact h₂ (by simpa [one_add_one_eq_two] using e')
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hn)

theorem inverse_square_root_frobenius (D h : F⟦X⟧) (m : ℕ)
    (e : D * h ^ 2 = 1) :
    h = D ^ m * h ^ (2 * m + 1) := by
  have hm : (D * h ^ 2) ^ m = 1 := by rw [e, one_pow]
  rw [mul_pow, ← pow_mul] at hm
  rw [pow_succ, ← mul_assoc, hm, one_mul]

theorem inverse_square_root_cartier_form (D h : F⟦X⟧) {p : ℕ} (hp : Odd p)
    (e : D * h ^ 2 = 1) :
    h = D ^ ((p - 1) / 2) * h ^ p := by
  obtain ⟨m, hm⟩ := hp
  have he : (p - 1) / 2 = m := by omega
  rw [he, hm]
  exact inverse_square_root_frobenius D h m e

end Littlewood
