import Mathlib

namespace Littlewood

open Polynomial HahnSeries
open scoped LaurentSeries

noncomputable section

variable {F : Type*} [Field F]

/-- The Laurent variable is (t^{-1}), so degree is the negative of order.
The integer degree is used only on nonzero series. -/
def laurentDegree (x : F⸨X⸩) : ℤ := -x.order

def atInfinity : F[X] →+* F⸨X⸩ :=
  Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single (-1) 1)

theorem atInfinity_coeff (P : F[X]) (i : ℤ) :
    (atInfinity P).coeff i = if i ≤ 0 then P.coeff (-i).toNat else 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, HahnSeries.coeff_add, hP, hQ, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial n a =>
    change ((monomial n a).eval₂ HahnSeries.C (HahnSeries.single (-1 : ℤ) 1)).coeff i = _
    rw [Polynomial.eval₂_monomial, HahnSeries.single_pow]
    change (HahnSeries.single (0 : ℤ) a * HahnSeries.single (n • (-1 : ℤ)) ((1 : F) ^ n)).coeff i = _
    rw [one_pow, HahnSeries.single_mul_single, zero_add, mul_one,
      show n • (-1 : ℤ) = -(n : ℤ) by simp, Polynomial.coeff_monomial]
    by_cases hi : i = -(n : ℤ)
    · subst i
      simp
    · rw [HahnSeries.coeff_single_of_ne hi]
      by_cases hs : i ≤ 0
      · rw [if_pos hs, if_neg (by omega)]
      · rw [if_neg hs]

def polynomialPart (x : F⸨X⸩) : F[X] :=
  ∑ n ∈ Finset.range ((-x.order).toNat + 1), Polynomial.monomial n (x.coeff (-(n : ℤ)))

def fractionalPart (x : F⸨X⸩) : F⸨X⸩ :=
  x - atInfinity (polynomialPart x)

theorem polynomialPart_coeff (x : F⸨X⸩) (n : ℕ) :
    (polynomialPart x).coeff n = x.coeff (-(n : ℤ)) := by
  classical
  rw [polynomialPart, Polynomial.finset_sum_coeff]
  by_cases h : n ∈ Finset.range ((-x.order).toNat + 1)
  · rw [Finset.sum_eq_single_of_mem n h]
    · simp
    · intro m hm hmn
      simp [Polynomial.coeff_monomial, hmn]
  · rw [Finset.sum_eq_zero]
    · by_cases hx : x = 0
      · simp [hx]
      · symm
        apply HahnSeries.coeff_eq_zero_of_lt_order
        rw [Finset.mem_range] at h
        omega
    · intro m hm
      have hmn : m ≠ n := by rintro rfl; exact h hm
      simp [Polynomial.coeff_monomial, hmn]

theorem fractionalPart_coeff_nonpos (x : F⸨X⸩) {i : ℤ} (hi : i ≤ 0) :
    (fractionalPart x).coeff i = 0 := by
  rw [fractionalPart, HahnSeries.coeff_sub, atInfinity_coeff, if_pos hi, polynomialPart_coeff]
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ -i), neg_neg, sub_self]

theorem fractionalPart_coeff_pos (x : F⸨X⸩) {i : ℤ} (hi : 0 < i) :
    (fractionalPart x).coeff i = x.coeff i := by
  rw [fractionalPart, HahnSeries.coeff_sub, atInfinity_coeff, if_neg (by omega), sub_zero]

theorem polynomialPart_eq_iff (x : F⸨X⸩) (P : F[X]) :
    polynomialPart x = P ↔ (∀ i : ℤ, i ≤ 0 → (x - atInfinity P).coeff i = 0) := by
  constructor
  · intro h i hi
    rw [← h]
    exact fractionalPart_coeff_nonpos x hi
  · intro h
    ext n
    rw [polynomialPart_coeff]
    have e := h (-(n : ℤ)) (by omega)
    rw [HahnSeries.coeff_sub, atInfinity_coeff, if_pos (by omega), neg_neg,
      Int.toNat_natCast, sub_eq_zero] at e
    exact e

theorem polynomialPart_eq_of_negative_error (x : F⸨X⸩) (P : F[X])
    (h : laurentDegree (x - atInfinity P) < 0) : polynomialPart x = P := by
  apply (polynomialPart_eq_iff x P).2
  intro i hi
  apply HahnSeries.coeff_eq_zero_of_lt_order
  unfold laurentDegree at h
  omega

theorem atInfinity_degree (P : F[X]) (hP : P ≠ 0) :
    laurentDegree (atInfinity P) = P.natDegree := by
  have h : (atInfinity P).orderTop = ((-(P.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
    apply HahnSeries.orderTop_eq_of_le
    · rw [HahnSeries.mem_support, atInfinity_coeff, if_pos (neg_nonpos.mpr (Int.natCast_nonneg _)), neg_neg,
        Int.toNat_natCast, Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hP
    · intro i hi
      rw [HahnSeries.mem_support, atInfinity_coeff] at hi
      by_contra! h
      rw [if_pos (by omega)] at hi
      exact hi (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
  have hne : atInfinity P ≠ 0 := HahnSeries.orderTop_ne_top.mp (h.trans_ne (by simp))
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne, WithTop.coe_inj] at h
  simp [laurentDegree, h]

theorem laurentDegree_mul (x y : F⸨X⸩) (hx : x ≠ 0) (hy : y ≠ 0) :
    laurentDegree (x * y) = laurentDegree x + laurentDegree y := by
  simp [laurentDegree, HahnSeries.order_mul hx hy, add_comm]

theorem laurentDegree_pow (x : F⸨X⸩) (n : ℕ) :
    laurentDegree (x ^ n) = n * laurentDegree x := by
  simp [laurentDegree, HahnSeries.order_pow]

theorem polynomial_residual_degree (P x : F⸨X⸩) (h : P - x ≠ 0) (hs : P + x ≠ 0) :
    laurentDegree (P - x) = laurentDegree (P ^ 2 - x ^ 2) - laurentDegree (P + x) := by
  rw [show P ^ 2 - x ^ 2 = (P - x) * (P + x) by ring, laurentDegree_mul _ _ h hs]
  ring

end

end Littlewood
