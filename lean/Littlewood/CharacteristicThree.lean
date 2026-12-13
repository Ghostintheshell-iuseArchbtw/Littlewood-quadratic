import Littlewood.Compatibility
import Littlewood.Elimination

namespace Littlewood

noncomputable section

open Polynomial PowerSeries
open scoped Matrix

variable {F : Type*} [Field F] [CharP F 3]

theorem char_three_columns (A B : F) :
    let v := column 3 (digitPolynomial 3 A B)
    v (-1) = (0, 1 + A + B) ∧ v 0 = (1, A) ∧
      v 1 = (2, A ^ 2) ∧ v 2 = (1 + A + B, 0) := by
  dsimp only
  have h₃ := CharP.cast_eq_zero F 3
  have e (i : ℕ) : (digitPolynomial 3 A B).coeff i =
      (if i = 0 then 1 else 0) + (if i = 1 then -4 else 0) +
        (if i = 2 then 4 - 2 * A + 4 * B else 0) +
        (if i = 3 then 4 * A else 0) + (if i = 4 then A ^ 2 else 0) := by
    rw [digitPolynomial, show (3 - 1 : ℕ) / 2 = 1 by decide, pow_one, quartic_expand]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_one]
  norm_num [column, intCoeff, e, show Int.toNat (2 : ℤ) = 2 from rfl,
    show Int.toNat (3 : ℤ) = 3 from rfl, show Int.toNat (4 : ℤ) = 4 from rfl,
    show Int.toNat (5 : ℤ) = 5 from rfl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (1 - A + B) * h₃
  · linear_combination A * h₃
  · linear_combination -2 * h₃
  · linear_combination (1 - A + B) * h₃

theorem char_three_raw_matrices (A B : F) :
    let v := intCoeff (digitPolynomial 3 A B)
    let d := 1 + A + B
    digitMatrix 3 v 0 = !![1, 0; A, d] ∧
      digitMatrix 3 v 1 = !![2, 1; A ^ 2, A] ∧
      digitMatrix 3 v 2 = !![d, 2; 0, A ^ 2] := by
  obtain ⟨hm, h₀, h₁, h₂⟩ := char_three_columns A B
  dsimp only at hm h₀ h₁ h₂ ⊢
  change (!![(column 3 (digitPolynomial 3 A B) 0).1, (column 3 (digitPolynomial 3 A B) (-1)).1;
      (column 3 (digitPolynomial 3 A B) 0).2, (column 3 (digitPolynomial 3 A B) (-1)).2] : Matrix (Fin 2) (Fin 2) F) = _ ∧
    (!![(column 3 (digitPolynomial 3 A B) 1).1, (column 3 (digitPolynomial 3 A B) 0).1;
      (column 3 (digitPolynomial 3 A B) 1).2, (column 3 (digitPolynomial 3 A B) 0).2] : Matrix (Fin 2) (Fin 2) F) = _ ∧
    (!![(column 3 (digitPolynomial 3 A B) 2).1, (column 3 (digitPolynomial 3 A B) 1).1;
      (column 3 (digitPolynomial 3 A B) 2).2, (column 3 (digitPolynomial 3 A B) 1).2] : Matrix (Fin 2) (Fin 2) F) = _
  rw [hm, h₀, h₁, h₂]
  exact ⟨rfl, rfl, rfl⟩

theorem char_three_quartic_contradiction [Finite F] [Fact (Nat.Prime 3)]
    (A B : F) (h₂ : (2 : F) ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) (hR : resultant A B ≠ 0)
    (h : F⟦X⟧) (hfix : h = (digitPolynomial 3 A B : F⟦X⟧) * h ^ 3)
    (hfree : ∀ r : ℕ, 0 < r → r < 3 →
      zeroFree (cartier (frobeniusEquiv F 3) 3 r (distinguishedNumerator A * h)))
    (hdet : ∀ r : ℤ, 0 ≤ r → r < 3 → det (column 3 (digitPolynomial 3 A B) r)
      (column 3 (digitPolynomial 3 A B) (r - 1)) ≠ 0) : False := by
  let T := digitPolynomial 3 A B
  let v := column 3 T
  let σ := (frobeniusEquiv F 3).symm
  let d := 1 + A + B
  let l := (2 - A) / d
  have h₃ := CharP.cast_eq_zero F 3
  obtain ⟨hvₘ, hv₀, hv₁, hv₂⟩ := char_three_columns A B
  change v (-1) = (0, d) at hvₘ
  change v 0 = (1, A) at hv₀
  change v 1 = (2, A ^ 2) at hv₁
  change v 2 = (d, 0) at hv₂
  have hd : d ≠ 0 := by
    have e := hdet 0 (by omega) (by omega)
    change det (v 0) (v (-1)) ≠ 0 at e
    simpa [hv₀, hvₘ, det] using e
  have hl : d * l = 2 - A := by
    rw [mul_comm]; exact div_mul_cancel₀ _ hd
  have hl₀ : l ≠ 0 := by
    have e := hdet 1 (by omega) (by omega)
    change det (v 1) (v 0) ≠ 0 at e
    rw [hv₁, hv₀] at e
    have hA₂ : 2 - A ≠ 0 := by
      intro hc
      apply e
      simp only [det, mul_one]
      linear_combination A * hc
    exact div_ne_zero hA₂ hd
  obtain ⟨s, hs₀, hcomp, hnorm⟩ := quartic_compatibility (p := 3) (by decide) h₂ A B hA h hfix hfree hdet
  have hcomp₁ := (hcomp 1 (by omega) (by omega)).2.1
  change det (v 0) (v 1) / det (v 0) (v (-1)) + A =
    (det (v 1) (v (-1)) / det (v 0) (v (-1))) * s at hcomp₁
  simp only [hv₀, hv₁, hvₘ, det, mul_zero, sub_zero, one_mul] at hcomp₁
  have hb : (A ^ 2 - A * 2) / d = -A * l := by
    change (A ^ 2 - A * 2) / d = -A * ((2 - A) / d)
    rw [← mul_div_assoc]
    congr 1
    ring
  rw [hb, mul_div_cancel_right₀ _ hd] at hcomp₁
  have hs : s = A * (l - 1) := by
    have e : 2 * (s - A * (l - 1)) = 0 := by
      linear_combination -hcomp₁ - (A * (l - 1)) * h₃
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left h₂)
  have hk : det (v 2) (v 1) ≠ 0 := hdet 2 (by omega) (by omega)
  let g := postTwistedMatrix σ (matrixOfColumns (v 2) (v 1) hk)
  have hg₀ : semilinearPermutation F g (some 0) = some 0 := by
    apply Option.some.inj
    change some (semilinearPermutation F (postTwistedMatrix σ (matrixOfColumns (v 2) (v 1) hk)) (some 0)) = _
    rw [semilinear_step, step_zero_slope, hv₂]
    simp [state, hd]
  have hgs : semilinearPermutation F g (some s) = some s :=
    hnorm ⟨2, by omega⟩ hg₀
  have e := semilinear_step σ (v 2) (v 1) hk (some s)
  change some (semilinearPermutation F g (some s)) = _ at e
  rw [hgs, hv₂, hv₁] at e
  have e' : state (σ (d + 2 * s), σ (A ^ 2 * s)) = some (some s) := by
    simpa [step, transport, columnMap, representative, mul_comm] using e.symm
  have hden : d + 2 * s ≠ 0 := by
    intro e₀
    rw [e₀, map_zero] at e'
    simp [state] at e'
  have hden' : σ (d + 2 * s) ≠ 0 := fun e => hden (σ.injective (e.trans (map_zero σ).symm))
  have ef : σ (A ^ 2 * s / (d + 2 * s)) = s := by
    simpa only [state, if_neg hden', Option.some.injEq, map_div₀] using e'
  have ec : A ^ 2 * s / (d + 2 * s) = s ^ 3 := by
    have eh := congrArg (frobeniusEquiv F 3) ef
    change (frobeniusEquiv F 3) ((frobeniusEquiv F 3).symm _) = _ at eh
    rwa [RingEquiv.apply_symm_apply, frobeniusEquiv_def] at eh
  have efinal : s ^ 2 * (d + 2 * s) = A ^ 2 := by
    have e₁ := (div_eq_iff hden).mp ec
    have e₂ : (s ^ 2 * (d + 2 * s) - A ^ 2) * s = 0 := by linear_combination -e₁
    exact sub_eq_zero.mp ((mul_eq_zero.mp e₂).resolve_right hs₀)
  exact char_three_elimination hA hB hR hl₀ rfl hl hs efinal

end
end Littlewood
