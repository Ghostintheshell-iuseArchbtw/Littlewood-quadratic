import Littlewood.GenusClassification

namespace Littlewood

noncomputable section

open Polynomial
open scoped LaurentSeries

variable {F : Type*} [Field F]

private theorem atInfinity_regular : nonZeroDivisors F[X] ≤ (nonZeroDivisors F⸨X⸩).comap (atInfinity (F := F)) := by
  intro P hP
  change atInfinity P ∈ nonZeroDivisors F⸨X⸩
  rw [mem_nonZeroDivisors_iff_ne_zero] at hP ⊢
  exact fun he => hP (atInfinity_injective (he.trans (map_zero atInfinity).symm))

def ratFuncAtInfinity : RatFunc F →+* F⸨X⸩ := RatFunc.liftRingHom atInfinity atInfinity_regular

theorem ratFuncAtInfinity_formula (r : RatFunc F) :
    ratFuncAtInfinity r = atInfinity r.num / atInfinity r.denom :=
  RatFunc.liftRingHom_apply atInfinity atInfinity_regular r

@[simp] theorem ratFuncAtInfinity_polynomial (P : F[X]) :
    ratFuncAtInfinity (algebraMap F[X] (RatFunc F) P) = atInfinity P := by
  rw [ratFuncAtInfinity_formula, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one, div_one]

theorem laurentRational_iff_ratFuncAtInfinity (x : F⸨X⸩) :
    IsLaurentRational x ↔ ∃ r : RatFunc F, x = ratFuncAtInfinity r := by
  constructor
  · rintro ⟨P, Q, hQ, rfl⟩
    refine ⟨algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) Q, ?_⟩
    rw [map_div₀, ratFuncAtInfinity_polynomial, ratFuncAtInfinity_polynomial]
  · rintro ⟨r, rfl⟩
    exact ⟨r.num, r.denom, r.denom_ne_zero, ratFuncAtInfinity_formula r⟩

/-- The rational-function algebra structure using the inverse Laurent
variable. It is kept local to avoid confusion with the usual embedding of
the rational function variable as a positive-order series. -/
def rationalLaurentAlgebra : Algebra (RatFunc F) F⸨X⸩ := ratFuncAtInfinity.toAlgebra

attribute [local instance] rationalLaurentAlgebra

theorem quadratic_adjoin_linear (D : F[X]) (γ θ : F⸨X⸩) (hγ : γ ^ 2 = atInfinity D)
    (hθ : θ ∈ IntermediateField.adjoin (RatFunc F) ({γ} : Set F⸨X⸩)) :
    ∃ a b : RatFunc F, θ = ratFuncAtInfinity a + ratFuncAtInfinity b * γ := by
  let d : RatFunc F := algebraMap F[X] (RatFunc F) D
  let f : (RatFunc F)[X] := X ^ 2 - C d
  have hf : f.Monic := monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0)
  have hfd : f.natDegree = 2 := natDegree_X_pow_sub_C
  have hfn : f ≠ 1 := by intro e; rw [e, natDegree_one] at hfd; omega
  have hz : aeval γ f = 0 := by
    simp only [f, d, map_sub, map_pow, aeval_X, aeval_C]
    change γ ^ 2 - ratFuncAtInfinity _ = 0
    rw [hγ, ratFuncAtInfinity_polynomial, sub_self]
  have hi : IsIntegral (RatFunc F) γ := ⟨f, hf, hz⟩
  have hm : θ ∈ Algebra.adjoin (RatFunc F) ({γ} : Set F⸨X⸩) := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_integral hi]
    exact hθ
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hm
  obtain ⟨P, hP⟩ := hm
  let Q := P %ₘ f
  have hd : Q.natDegree < 2 := by rw [← hfd]; exact natDegree_modByMonic_lt P hf hfn
  have hQ : aeval γ Q = θ := (aeval_modByMonic_eq_self_of_root hf hz).trans hP
  have hsum : Q = C (Q.coeff 0) + C (Q.coeff 1) * X := by
    conv_lhs => rw [Q.as_sum_range_C_mul_X_pow' hd, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, mul_one]
  refine ⟨Q.coeff 0, Q.coeff 1, ?_⟩
  rw [← hQ]
  nth_rw 1 [hsum]
  rw [map_add, map_mul, aeval_C, aeval_C, aeval_X]
  rfl

theorem quadratic_adjoin_polynomial_representation (D : F[X]) (γ θ : F⸨X⸩)
    (hγ : γ ^ 2 = atInfinity D)
    (hθ : θ ∈ IntermediateField.adjoin (RatFunc F) ({γ} : Set F⸨X⸩))
    (hirr : ¬ IsLaurentRational θ) :
    ∃ A B C₀ : F[X], B ≠ 0 ∧ C₀ ≠ 0 ∧
      θ = (atInfinity A + atInfinity B * γ) / atInfinity C₀ := by
  obtain ⟨a, b, h⟩ := quadratic_adjoin_linear D γ θ hγ hθ
  have hb : b ≠ 0 := by
    intro e
    rw [e, map_zero, zero_mul, add_zero] at h
    exact hirr ((laurentRational_iff_ratFuncAtInfinity θ).mpr ⟨a, h⟩)
  have ha₀ : atInfinity a.denom ≠ 0 := fun e => a.denom_ne_zero (atInfinity_injective (e.trans (map_zero atInfinity).symm))
  have hb₀ : atInfinity b.denom ≠ 0 := fun e => b.denom_ne_zero (atInfinity_injective (e.trans (map_zero atInfinity).symm))
  refine ⟨a.num * b.denom, b.num * a.denom, a.denom * b.denom,
    mul_ne_zero (RatFunc.num_ne_zero hb) a.denom_ne_zero, mul_ne_zero a.denom_ne_zero b.denom_ne_zero, ?_⟩
  rw [h, ratFuncAtInfinity_formula, ratFuncAtInfinity_formula]
  simp only [map_mul]
  field_simp

end
end Littlewood
