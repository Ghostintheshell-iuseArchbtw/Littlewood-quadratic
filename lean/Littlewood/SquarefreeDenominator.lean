import Littlewood.QuadraticRadical

namespace Littlewood

noncomputable section

open Polynomial
open scoped LaurentSeries

variable {F : Type*} [Field F]

theorem atInfinity_injective : Function.Injective (atInfinity (F := F)) := by
  intro P Q h
  ext n
  have he := congrArg (fun z : F⸨X⸩ => z.coeff (-(n : ℤ))) h
  simpa [atInfinity_coeff] using he

theorem quadratic_radicand_separable (a A : F) (h₂ : (2 : F) ≠ 0) (hA : A ≠ 0) :
    ((X - C a) ^ 2 + C A).Separable := by
  rw [separable_def']
  refine ⟨C A⁻¹, -(C ((A * 2)⁻¹) * (X - C a)), ?_⟩
  have hd : derivative ((X - C a) ^ 2 + C A) = C 2 * (X - C a) := by
    simp [derivative_pow, pow_one]
  rw [hd]
  have hA' : (C A : F[X]) ≠ 0 := C_ne_zero.mpr hA
  have h₂' : (C (2 : F) : F[X]) ≠ 0 := C_ne_zero.mpr h₂
  have hcancel : C A⁻¹ * (C A : F[X]) = 1 := by rw [← map_mul, inv_mul_cancel₀ hA, map_one]
  have hcancel' : C ((A * 2)⁻¹) * (C (2 : F) : F[X]) = C A⁻¹ := by
    rw [← map_mul, mul_inv_rev, mul_comm (2 : F)⁻¹, mul_assoc, inv_mul_cancel₀ h₂, mul_one]
  calc
    _ = C A⁻¹ * (C A : F[X]) + (C A⁻¹ - C ((A * 2)⁻¹) * C 2) * (X - C a) ^ 2 := by ring
    _ = _ := by rw [hcancel, hcancel', sub_self, zero_mul, add_zero]

theorem quadratic_radicand_degree (a A : F) : ((X - C a) ^ 2 + C A).natDegree = 2 := by
  have e : ((X - C a) ^ 2).natDegree = 2 := by rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  exact (natDegree_add_eq_left_of_natDegree_lt (by simp [e])).trans e

/-- A squarefree polynomial of positive degree cannot be the square of a
ratio of polynomials. The degree of the numerator strictly decreases in the
descent obtained by dividing out the squarefree factor. -/
theorem squarefree_not_ratio_square (D : F[X]) (hD : Squarefree D) (hd : 0 < D.natDegree)
    (P Q : F[X]) (hP : P ≠ 0) : P ^ 2 ≠ D * Q ^ 2 := by
  let prop := fun n : ℕ => ∀ P Q : F[X], P.natDegree = n → P ≠ 0 → P ^ 2 ≠ D * Q ^ 2
  have hp (n : ℕ) : prop n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro P Q hn hP he
      have hQ : Q ≠ 0 := by
        intro h
        rw [h, zero_pow (by decide : 2 ≠ 0), mul_zero] at he
        exact pow_ne_zero 2 hP he
      have neq : Q.natDegree < n := by
        have hdeg := congrArg natDegree he
        rw [natDegree_pow, natDegree_mul hD.ne_zero (pow_ne_zero 2 hQ), natDegree_pow, hn] at hdeg
        omega
      have hdiv : D ∣ P ^ 2 := ⟨Q ^ 2, he⟩
      obtain ⟨T, hT⟩ := hD.isRadical 2 P hdiv
      have hnew : Q ^ 2 = D * T ^ 2 := by
        apply mul_left_cancel₀ hD.ne_zero
        rw [hT] at he
        rw [← he]
        ring
      exact ih Q.natDegree neq Q T rfl hQ hnew
  exact hp P.natDegree P Q rfl hP

theorem reciprocal_fractionalPart_ne_zero (D P : F[X]) (hD : Squarefree D)
    (hd : 0 < D.natDegree) (hP : P ≠ 0) (γ : F⸨X⸩) (hγ : γ ≠ 0)
    (hsq : γ ^ 2 = atInfinity D) : fractionalPart (atInfinity P / γ) ≠ 0 := by
  intro e
  let Q := polynomialPart (atInfinity P / γ)
  change atInfinity P / γ - atInfinity Q = 0 at e
  have e' : atInfinity P = atInfinity Q * γ := (div_eq_iff hγ).mp (sub_eq_zero.mp e)
  have ep := congrArg (fun x : F⸨X⸩ => x ^ 2) e'
  change (atInfinity P)^2 = (atInfinity Q * γ)^2 at ep
  rw [mul_pow, hsq, mul_comm ((atInfinity Q)^2), ← map_pow, ← map_pow, ← map_mul] at ep
  exact squarefree_not_ratio_square D hD hd P Q hP (atInfinity_injective ep)

theorem fractionalDegree_le_neg_two (x : F⸨X⸩) (hx : fractionalPart x ≠ 0)
    (h₁ : x.coeff 1 = 0) : laurentDegree (fractionalPart x) ≤ -2 := by
  have e : (fractionalPart x).coeff (fractionalPart x).order ≠ 0 := HahnSeries.coeff_order_ne_zero hx
  apply le_of_not_gt
  intro h
  have ho : (fractionalPart x).order ≤ 1 := by unfold laurentDegree at h; omega
  by_cases hn : (fractionalPart x).order ≤ 0
  · exact e (fractionalPart_coeff_nonpos x hn)
  · have e₁ : (fractionalPart x).order = 1 := by omega
    rw [e₁, fractionalPart_coeff_pos x (by decide : (0 : ℤ) < 1), h₁] at e
    exact e rfl

end
end Littlewood
