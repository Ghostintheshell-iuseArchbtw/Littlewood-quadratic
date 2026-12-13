import Littlewood.QuadraticRadical

namespace Littlewood

noncomputable section

open scoped LaurentSeries Polynomial

variable {F : Type*} [Field F]

theorem laurentDegree_div (x y : F⸨X⸩) (hx : x ≠ 0) (hy : y ≠ 0) :
    laurentDegree (x / y) = laurentDegree x - laurentDegree y := by
  have e := laurentDegree_mul (x / y) y (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ _ hy] at e
  omega

theorem laurent_coeff_order (x : F⸨X⸩) (hx : x ≠ 0) : x.coeff x.order = x.leadingCoeff := by
  have e := HahnSeries.coeff_untop_eq_leadingCoeff (HahnSeries.orderTop_ne_top.mpr hx)
  have he : x.orderTop.untop (HahnSeries.orderTop_ne_top.mpr hx) = x.order :=
    (WithTop.untop_eq_iff _).mpr (HahnSeries.order_eq_orderTop_of_ne_zero hx).symm
  rwa [he] at e

theorem laurent_leadingCoeff_mul (x y : F⸨X⸩) :
    (x * y).leadingCoeff = x.leadingCoeff * y.leadingCoeff := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [← laurent_coeff_order _ (mul_ne_zero hx hy),
    HahnSeries.order_mul hx hy, HahnSeries.coeff_mul_order_add_order]

theorem laurent_leadingCoeff_div (x y : F⸨X⸩) (hy : y ≠ 0) :
    (x / y).leadingCoeff = x.leadingCoeff / y.leadingCoeff := by
  apply (eq_div_iff (HahnSeries.leadingCoeff_ne_zero.mpr hy)).mpr
  rw [← laurent_leadingCoeff_mul, div_mul_cancel₀ _ hy]

theorem laurent_leadingCoeff_pow (x : F⸨X⸩) (n : ℕ) :
    (x ^ n).leadingCoeff = x.leadingCoeff ^ n := by
  induction n with
  | zero => simp [← HahnSeries.single_zero_one]
  | succ n ih => rw [pow_succ, laurent_leadingCoeff_mul, ih, pow_succ]

theorem laurentDegree_add_of_matching (x y : F⸨X⸩) (hx : x ≠ 0) (hy : y ≠ 0)
    (hdeg : laurentDegree x = laurentDegree y) (hlead : x.leadingCoeff + y.leadingCoeff ≠ 0) :
    laurentDegree (x + y) = laurentDegree x := by
  have he : x.order = y.order := by simpa only [laurentDegree, neg_inj] using hdeg
  apply laurentDegree_of_leading_coeff (x + y) x.order _ _
  · rw [HahnSeries.coeff_add, laurent_coeff_order x hx, he, laurent_coeff_order y hy]
    exact hlead
  · intro j hj
    rw [HahnSeries.coeff_add, HahnSeries.coeff_eq_zero_of_lt_order hj,
      HahnSeries.coeff_eq_zero_of_lt_order (he ▸ hj), add_zero]

theorem laurent_leadingCoeff_of_normalized (x : F⸨X⸩) (h₀ : x.coeff (-1) = 1)
    (hl : ∀ i < -1, x.coeff i = 0) : laurentDegree x = 1 ∧ x.leadingCoeff = 1 := by
  have hn : x ≠ 0 := by intro e; simp [e] at h₀
  have hd : laurentDegree x = 1 := by
    simpa using laurentDegree_of_leading_coeff x (-1) (h₀ ▸ one_ne_zero) hl
  have e : x.order = -1 := by unfold laurentDegree at hd; omega
  refine ⟨hd, ?_⟩
  rw [← laurent_coeff_order x hn, e, h₀]

theorem shifted_variable_leading (a : F) :
    laurentDegree (atInfinity (Polynomial.X - Polynomial.C a)) = 1 ∧
    (atInfinity (Polynomial.X - Polynomial.C a)).leadingCoeff = 1 := by
  apply laurent_leadingCoeff_of_normalized
  · rw [map_sub, atInfinity_X, atInfinity_C, HahnSeries.coeff_sub, HahnSeries.coeff_single_same]
    change 1 - (HahnSeries.single (0 : ℤ) a).coeff (-1) = 1
    rw [HahnSeries.coeff_single_of_ne (by decide : (-1 : ℤ) ≠ 0), sub_zero]
  · intro i hi
    rw [map_sub, atInfinity_X, atInfinity_C, HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne hi.ne]
    change 0 - (HahnSeries.single (0 : ℤ) a).coeff i = 0
    rw [HahnSeries.coeff_single_of_ne (by omega : i ≠ 0), sub_zero]

theorem atInfinity_leadingCoeff (P : F[X]) (hP : P ≠ 0) :
    (atInfinity P).leadingCoeff = P.leadingCoeff := by
  have e : (atInfinity P).coeff (-(P.natDegree : ℤ)) = P.leadingCoeff := by
    rw [atInfinity_coeff, if_pos (by omega), neg_neg, Int.toNat_natCast, Polynomial.coeff_natDegree]
  have hn : atInfinity P ≠ 0 := by
    intro h
    rw [h, HahnSeries.coeff_zero] at e
    exact Polynomial.leadingCoeff_ne_zero.mpr hP e.symm
  have hdeg := atInfinity_degree P hP
  have h : (atInfinity P).order = -(P.natDegree : ℤ) := by unfold laurentDegree at hdeg; omega
  rw [← laurent_coeff_order _ hn, h, e]

end
end Littlewood
