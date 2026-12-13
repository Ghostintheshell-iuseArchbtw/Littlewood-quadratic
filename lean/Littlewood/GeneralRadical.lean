import Littlewood.HigherDegreeFamilies
import Littlewood.SquareRoot

namespace Littlewood

noncomputable section

open Polynomial
open scoped LaurentSeries PowerSeries

variable {F : Type*} [Field F]

/-- The leading monomial of the Laurent embedding of a polynomial. -/
theorem atInfinity_top_coeff (D : F[X]) :
    (atInfinity D).coeff (-(D.natDegree : ℤ)) = D.leadingCoeff := by
  rw [atInfinity_coeff, if_pos (by omega), neg_neg, Int.toNat_natCast, coeff_natDegree]

/-- A Laurent series with no negative coefficients is the image of
a power series, constructed coefficient by coefficient. -/
theorem laurent_nonnegative_exists_powerSeries (x : F⸨X⸩)
    (hx : ∀ i : ℤ, i < 0 → x.coeff i = 0) :
    ∃ f : F⟦X⟧, (f : F⸨X⸩) = x ∧ PowerSeries.constantCoeff f = x.coeff 0 := by
  let f : F⟦X⟧ := PowerSeries.mk (fun n => x.coeff (n : ℤ))
  refine ⟨f, ?_, ?_⟩
  · ext i
    by_cases hi : i < 0
    · rw [PowerSeries.coeff_coe, if_pos hi, hx i hi]
    · have he : (i.toNat : ℤ) = i := Int.toNat_of_nonneg (by omega)
      rw [← he, LaurentSeries.coeff_coe_powerSeries]
      simp only [f, PowerSeries.coeff_mk, he]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [f, PowerSeries.coeff_mk]

/-- Construct a Laurent square root of every nonzero even-degree
polynomial with a specified nonzero square leading coefficient.
The leading term is c*t^h, including h=0. -/
theorem exists_general_normalized_radical (D : F[X]) (hD : D ≠ 0)
    (h : ℕ) (c : F) (hc : c ≠ 0) (h₂ : (2 : F) ≠ 0)
    (hd : D.natDegree = 2 * h) (hl : D.leadingCoeff = c ^ 2) :
    ∃ γ : F⸨X⸩, γ ^ 2 = atInfinity D ∧
      laurentDegree γ = (h : ℤ) ∧ γ.leadingCoeff = c := by
  let T : F⸨X⸩ := HahnSeries.single (-(h : ℤ)) c
  let Z : F⸨X⸩ := HahnSeries.single (2 * (h : ℤ)) ((c ^ 2)⁻¹)
  let x := Z * atInfinity D
  have hshift (i : ℤ) : x.coeff i =
      (c ^ 2)⁻¹ * (atInfinity D).coeff (i - 2 * (h : ℤ)) := by
    calc
      _ = x.coeff ((i - 2 * (h : ℤ)) + 2 * (h : ℤ)) := congrArg x.coeff (by omega)
      _ = _ := by dsimp only [x, Z]; rw [HahnSeries.coeff_single_mul_add]
  have hxneg (i : ℤ) (hi : i < 0) : x.coeff i = 0 := by
    rw [hshift, atInfinity_coeff, if_pos (by omega),
      coeff_eq_zero_of_natDegree_lt (show D.natDegree < (-(i - 2 * (h : ℤ))).toNat by omega), mul_zero]
  have hx0 : x.coeff 0 = 1 := by
    have e : (0 : ℤ) - 2 * (h : ℤ) = -(D.natDegree : ℤ) := by omega
    rw [hshift, e, atInfinity_top_coeff, hl, inv_mul_cancel₀ (pow_ne_zero _ hc)]
  obtain ⟨f, hf, hf0⟩ := laurent_nonnegative_exists_powerSeries x hxneg
  obtain ⟨g, hg, hgsq⟩ := exists_normalized_series_square_root f h₂ (hf0.trans hx0)
  have hgcast : (g : F⸨X⸩) ^ 2 = x := by
    have e := congrArg (HahnSeries.ofPowerSeries ℤ F) hgsq
    rw [map_pow] at e
    exact e.trans hf
  let γ := T * (g : F⸨X⸩)
  have hTZ : T ^ 2 * Z = 1 := by
    dsimp only [T, Z]
    rw [HahnSeries.single_pow, HahnSeries.single_mul_single]
    have e : (2 : ℕ) • (-(h : ℤ)) + 2 * (h : ℤ) = 0 := by simp; ring
    rw [e, mul_inv_cancel₀ (pow_ne_zero _ hc), HahnSeries.single_zero_one]
  have hγ : γ ^ 2 = atInfinity D := by
    dsimp only [γ]
    rw [mul_pow, hgcast]
    change T ^ 2 * (Z * atInfinity D) = _
    rw [← mul_assoc, hTZ, one_mul]
  have hγshift (i : ℤ) : γ.coeff i = c * (g : F⸨X⸩).coeff (i + (h : ℤ)) := by
    calc
      _ = γ.coeff ((i + (h : ℤ)) + -(h : ℤ)) := congrArg γ.coeff (by omega)
      _ = _ := by dsimp only [γ, T]; rw [HahnSeries.coeff_single_mul_add]
  have hγ0 : γ.coeff (-(h : ℤ)) = c := by
    rw [hγshift, neg_add_cancel]
    have eg : (g : F⸨X⸩).coeff (0 : ℤ) = 1 := by
      simpa only [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl,
        LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply] using hg
    rw [eg, mul_one]
  have hγbelow (i : ℤ) (hi : i < -(h : ℤ)) : γ.coeff i = 0 := by
    rw [hγshift, PowerSeries.coeff_coe, if_pos (by omega), mul_zero]
  have hγd : laurentDegree γ = (h : ℤ) := by
    simpa only [neg_neg] using
      laurentDegree_of_leading_coeff γ (-(h : ℤ)) (hγ0 ▸ hc) hγbelow
  have hγn : γ ≠ 0 := by intro e; rw [e, HahnSeries.coeff_zero] at hγ0; exact hc hγ0.symm
  have ho : γ.order = -(h : ℤ) := by unfold laurentDegree at hγd; omega
  have hγl : γ.leadingCoeff = c := by
    rw [← laurent_coeff_order γ hγn, ho, hγ0]
  exact ⟨γ, hγ, hγd, hγl⟩

/-- Both shared-square and common-factor radicands have Laurent roots
with leading term S, provided H has smaller degree than S. -/
theorem exists_shared_square_and_common_factor_radicals
    (S H : F[X]) (hS : S ≠ 0) (hr : H.natDegree < S.natDegree)
    (h₂ : (2 : F) ≠ 0) :
    (∃ α : F⸨X⸩, α ^ 2 = atInfinity (S ^ 2 + H) ∧
      laurentDegree α = S.natDegree ∧ α.leadingCoeff = S.leadingCoeff) ∧
    (∃ β : F⸨X⸩, β ^ 2 = atInfinity (S * (S + H)) ∧
      laurentDegree β = S.natDegree ∧ β.leadingCoeff = S.leadingCoeff) := by
  have hc : S.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hS
  have hr' : H.natDegree < (S ^ 2).natDegree := by rw [natDegree_pow]; omega
  have hd₁ : (S ^ 2 + H).natDegree = 2 * S.natDegree := by
    rw [natDegree_add_eq_left_of_natDegree_lt hr', natDegree_pow]
  have hl₁ : (S ^ 2 + H).leadingCoeff = S.leadingCoeff ^ 2 := by
    rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree hr'), leadingCoeff_pow]
  have hD₁ : S ^ 2 + H ≠ 0 := leadingCoeff_ne_zero.mp (hl₁.trans_ne (pow_ne_zero _ hc))
  have ht : S + H ≠ 0 := by
    have e : (S + H).leadingCoeff = S.leadingCoeff :=
      leadingCoeff_add_of_degree_lt' (degree_lt_degree hr)
    exact leadingCoeff_ne_zero.mp (e.trans_ne hc)
  have hd₂ : (S * (S + H)).natDegree = 2 * S.natDegree := by
    rw [natDegree_mul hS ht, natDegree_add_eq_left_of_natDegree_lt hr]
    omega
  have hl₂ : (S * (S + H)).leadingCoeff = S.leadingCoeff ^ 2 := by
    rw [leadingCoeff_mul, leadingCoeff_add_of_degree_lt' (degree_lt_degree hr), pow_two]
  exact ⟨exists_general_normalized_radical _ hD₁ _ _ hc h₂ hd₁ hl₁,
    exists_general_normalized_radical _ (mul_ne_zero hS ht) _ _ hc h₂ hd₂ hl₂⟩

end
end Littlewood
