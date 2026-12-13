import Littlewood.Laurent
import Littlewood.SquareRoot

namespace Littlewood

noncomputable section

open scoped LaurentSeries Polynomial PowerSeries

variable {F : Type*} [Field F]

theorem laurentDegree_of_leading_coeff (f : F⸨X⸩) (i : ℤ) (hi : f.coeff i ≠ 0)
    (hbelow : ∀ j < i, f.coeff j = 0) : laurentDegree f = -i := by
  have he : f.orderTop = (i : WithTop ℤ) := by
    apply HahnSeries.orderTop_eq_of_le
    · rwa [HahnSeries.mem_support]
    · intro j hj
      by_contra! e
      rw [HahnSeries.mem_support] at hj
      exact hj (hbelow j e)
  have hne : f ≠ 0 := HahnSeries.orderTop_ne_top.mp (he.trans_ne (by simp))
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne, WithTop.coe_inj] at he
  rw [laurentDegree, he]

theorem atInfinity_X : atInfinity (Polynomial.X : F[X]) = HahnSeries.single (-1 : ℤ) 1 := by
  simp [atInfinity]

theorem atInfinity_C (a : F) : atInfinity (Polynomial.C a) = HahnSeries.C a := by
  simp [atInfinity]

def quadraticUnitSeries (a A : F) : F⟦X⟧ :=
  (1 - PowerSeries.C a * PowerSeries.X) ^ 2 + PowerSeries.C A * PowerSeries.X ^ 2

@[simp] theorem constantCoeff_quadraticUnitSeries (a A : F) :
    PowerSeries.constantCoeff (quadraticUnitSeries a A) = 1 := by
  simp [quadraticUnitSeries]

theorem quadratic_radical_of_series (a A : F) (g : F⟦X⟧) (hg : PowerSeries.constantCoeff g = 1)
    (hgsq : g ^ 2 = quadraticUnitSeries a A) :
    let γ := atInfinity (Polynomial.X : F[X]) * (g : F⸨X⸩)
    γ ^ 2 = atInfinity ((Polynomial.X - Polynomial.C a) ^ 2 + Polynomial.C A) ∧
      γ.coeff (-1) = 1 ∧ ∀ i < -1, γ.coeff i = 0 := by
  dsimp only
  rw [atInfinity_X]
  let t : F⸨X⸩ := HahnSeries.single (-1 : ℤ) 1
  let z : F⸨X⸩ := HahnSeries.single (1 : ℤ) 1
  let γ := t * (g : F⸨X⸩)
  have htz : t * z = 1 := by simp [t, z, HahnSeries.single_mul_single]
  have hgcast : (g : F⸨X⸩) ^ 2 = (1 - HahnSeries.C a * z) ^ 2 + HahnSeries.C A * z ^ 2 := by
    have e := congrArg (HahnSeries.ofPowerSeries ℤ F) hgsq
    simpa only [quadraticUnitSeries, z, map_add, map_sub, map_one, map_pow, map_mul,
      HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X] using e
  have hsq : γ ^ 2 = (t - HahnSeries.C a) ^ 2 + HahnSeries.C A := by
    have he : t * (1 - HahnSeries.C a * z) = t - HahnSeries.C a := by
      calc
        _ = t - HahnSeries.C a * (t * z) := by ring
        _ = _ := by rw [htz, mul_one]
    change (t * (g : F⸨X⸩)) ^ 2 = _
    rw [mul_pow, hgcast, mul_add, ← mul_pow, he]
    congr 1
    calc
      _ = HahnSeries.C A * (t * z) ^ 2 := by ring
      _ = _ := by rw [htz, one_pow, mul_one]
  have hshift (i : ℤ) : γ.coeff i = (g : F⸨X⸩).coeff (i + 1) := by
    let P := HahnSeries.single (-1 : ℤ) (1 : F) * (g : F⸨X⸩)
    change P.coeff i = _
    calc
      _ = P.coeff (i + 1 + -1) := congrArg P.coeff (by omega)
      _ = _ := by dsimp only [P]; rw [HahnSeries.coeff_single_mul_add, one_mul]
  change γ ^ 2 = _ ∧ γ.coeff (-1) = 1 ∧ _
  refine ⟨?_, ?_, ?_⟩
  · simpa only [t, map_add, map_sub, map_pow, atInfinity_X, atInfinity_C] using hsq
  · rw [hshift]
    simpa only [show (-1 : ℤ) + 1 = 0 by decide, show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl,
      LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply] using hg
  · intro i hi
    rw [hshift, PowerSeries.coeff_coe, if_pos (by omega)]

/-- The Laurent square root whose leading term is `t`. -/
theorem exists_normalized_quadratic_radical (a A : F) (h₂ : (2 : F) ≠ 0) :
    ∃ γ : F⸨X⸩, γ ^ 2 = atInfinity ((Polynomial.X - Polynomial.C a) ^ 2 + Polynomial.C A) ∧
      γ.coeff (-1) = 1 ∧ ∀ i < -1, γ.coeff i = 0 := by
  obtain ⟨g, hg, hgsq⟩ := exists_normalized_series_square_root _ h₂ (constantCoeff_quadraticUnitSeries a A)
  exact ⟨_, quadratic_radical_of_series a A g hg hgsq⟩

theorem normalized_quadratic_radical_unique (γ δ : F⸨X⸩) (h₂ : (2 : F) ≠ 0)
    (hγ : γ.coeff (-1) = 1) (hδ : δ.coeff (-1) = 1) (h : γ ^ 2 = δ ^ 2) : γ = δ := by
  have he : (γ - δ) * (γ + δ) = 0 := by linear_combination h
  have hs : γ + δ ≠ 0 := by
    intro e
    have ec := congrArg (fun z : F⸨X⸩ => z.coeff (-1)) e
    exact h₂ (by simpa only [HahnSeries.coeff_add, HahnSeries.coeff_zero, hγ, hδ, one_add_one_eq_two] using ec)
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hs)

end
end Littlewood
