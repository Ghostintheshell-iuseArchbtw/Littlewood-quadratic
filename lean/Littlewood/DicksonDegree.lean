import Littlewood.FirstKind
import Littlewood.QuadraticRadical

namespace Littlewood

noncomputable section

open Polynomial
open scoped LaurentSeries

variable {F : Type*} [Field F]

theorem dickson_degree_leadingCoeff (A : F) (h₂ : (2 : F) ≠ 0) (n : ℕ) :
    (dicksonPair A n).1.natDegree = n ∧ (dicksonPair A n).1.leadingCoeff = 2 ^ (n - 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | (_ | n)
    · simp [dicksonPair]
    · simp [dicksonPair]
    · obtain ⟨hn, hln⟩ := ih n (by omega)
      obtain ⟨hn₁, hln₁⟩ := ih (n + 1) (by omega)
      let P := (dicksonPair A (n + 1)).1
      let Q := (dicksonPair A n).1
      have hp : P ≠ 0 := leadingCoeff_ne_zero.mp (hln₁ ▸ pow_ne_zero _ h₂)
      have hprod : (2 * X * P).natDegree = n + 2 := by
        rw [natDegree_mul (mul_ne_zero (show (2 : F[X]) ≠ 0 from C_ne_zero.mpr h₂) X_ne_zero) hp]
        simp [P, hn₁, show (2 : F[X]) * X = C (2 : F) * X from rfl, h₂]
        omega
      have hrest : (C A * Q).natDegree < (2 * X * P).natDegree := by
        rw [hprod]
        calc
          _ ≤ (C A).natDegree + Q.natDegree := natDegree_mul_le
          _ < n + 2 := by simp [Q, hn]
      change (2 * X * P + C A * Q).natDegree = _ ∧ (2 * X * P + C A * Q).leadingCoeff = _
      refine ⟨(natDegree_add_eq_left_of_natDegree_lt hrest).trans hprod, ?_⟩
      rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree hrest)]
      simp only [leadingCoeff_mul, leadingCoeff_X, mul_one, show (2 : F[X]) = C (2 : F) from rfl,
        leadingCoeff_C]
      change 2 * (dicksonPair A (n + 1)).1.leadingCoeff = _
      rw [hln₁, show n + 1 - 1 = n by omega, show n + 2 - 1 = n + 1 by omega, pow_succ']

/-- For the normalized radical at the first center, the divided difference
is the polynomial part and the fractional term has degree `-n-1`. -/
theorem dickson_fractional_degree (A : F) (hA : A ≠ 0) (γ : F⸨X⸩)
    (hγ : γ ^ 2 = (atInfinity (X : F[X])) ^ 2 + HahnSeries.C A)
    (hγd : laurentDegree γ = 1) (hud : laurentDegree (atInfinity (X : F[X]) + γ) = 1)
    (n : ℕ) :
    polynomialPart (atInfinity (dicksonPair A n).1 / γ) = (dicksonPair A n).2 ∧
      laurentDegree (fractionalPart (atInfinity (dicksonPair A n).1 / γ)) = -(n : ℤ) - 1 := by
  let t := atInfinity (X : F[X])
  have hγn : γ ≠ 0 := by intro e; simp [e, laurentDegree] at hγd
  have hC : HahnSeries.C (Γ := ℤ) A ≠ 0 := HahnSeries.C_ne_zero hA
  have hCd : laurentDegree (-(HahnSeries.C (Γ := ℤ) A)) = 0 := by
    have hh := atInfinity_degree (C (-A)) (C_ne_zero.mpr (neg_ne_zero.mpr hA))
    simpa [atInfinity] using hh
  have huv : (t + γ) * (t - γ) = -HahnSeries.C A := by linear_combination -hγ
  have hprod : (t + γ) * (t - γ) ≠ 0 := huv.trans_ne (neg_ne_zero.mpr hC)
  have hn := (mul_ne_zero_iff.mp hprod).2
  have hd : laurentDegree (t - γ) = -1 := by
    have he := laurentDegree_mul (t + γ) (t - γ) (mul_ne_zero_iff.mp hprod).1 hn
    change laurentDegree (t + γ) = 1 at hud
    rw [huv, hCd, hud] at he
    omega
  have e := dickson_remainder HahnSeries.C t γ (HahnSeries.C A) A rfl hγ n
  have heval (P : F[X]) : P.eval₂ HahnSeries.C t = atInfinity P := by
    have ht : t = HahnSeries.single (-1 : ℤ) (1 : F) := by simp [t, atInfinity]
    rw [ht]
    rfl
  simp only [heval] at e
  have he : atInfinity (dicksonPair A n).1 / γ - atInfinity (dicksonPair A n).2 = (t - γ) ^ n / γ := by
    rw [sub_eq_iff_eq_add, div_eq_iff hγn]
    field_simp [hγn]
    linear_combination e
  have hdiv : laurentDegree ((t - γ) ^ n / γ) = -(n : ℤ) - 1 := by
    have h : ((t - γ) ^ n / γ) * γ = (t - γ) ^ n := div_mul_cancel₀ _ hγn
    have := laurentDegree_mul ((t - γ) ^ n / γ) γ (div_ne_zero (pow_ne_zero n hn) hγn) hγn
    rw [h, laurentDegree_pow, hd, hγd] at this
    rw [mul_neg_one] at this
    omega
  have hh := polynomialPart_eq_of_negative_error (atInfinity (dicksonPair A n).1 / γ) (dicksonPair A n).2 (by
    rw [he, hdiv]
    omega)
  exact ⟨hh, by rw [fractionalPart, hh, he, hdiv]⟩

theorem dickson_normalized_radical_fractional_degree (A : F) (hA : A ≠ 0) (h₂ : (2 : F) ≠ 0)
    (γ : F⸨X⸩) (hγ : γ ^ 2 = atInfinity ((X : F[X]) ^ 2 + C A))
    (hγ₀ : γ.coeff (-1) = 1) (hbelow : ∀ i < -1, γ.coeff i = 0) (n : ℕ) :
    polynomialPart (atInfinity (dicksonPair A n).1 / γ) = (dicksonPair A n).2 ∧
      laurentDegree (fractionalPart (atInfinity (dicksonPair A n).1 / γ)) = -(n : ℤ) - 1 := by
  simp only [map_add, map_pow, atInfinity_C] at hγ
  have hγd : laurentDegree γ = 1 := by
    simpa using laurentDegree_of_leading_coeff γ (-1) (hγ₀ ▸ one_ne_zero) hbelow
  have hxd : laurentDegree (atInfinity (X : F[X]) + γ) = 1 := by
    have he : (atInfinity (X : F[X]) + γ).coeff (-1) = 2 := by
      rw [HahnSeries.coeff_add, atInfinity_X, HahnSeries.coeff_single_same, hγ₀, one_add_one_eq_two]
    have hlt (i : ℤ) (hi : i < -1) : (atInfinity (X : F[X]) + γ).coeff i = 0 := by
      rw [HahnSeries.coeff_add, atInfinity_X, HahnSeries.coeff_single_of_ne hi.ne, hbelow i hi, zero_add]
    simpa using laurentDegree_of_leading_coeff _ (-1) (he ▸ h₂) hlt
  exact dickson_fractional_degree A hA γ hγ hγd hxd n

end
end Littlewood
