import Littlewood.WitnessEquivalence

namespace Littlewood

noncomputable section

open Polynomial PowerSeries
open scoped Polynomial PowerSeries

variable {K F : Type*} [Field K] [Field F]

/-- The quartic and its resultant are defined over the parameter field. -/
theorem quartic_map_parameters (f : K →+* F) (a b : K) :
    (quartic a b).map f = quartic (f a) (f b) := by
  simp only [quartic, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_one, Polynomial.map_C, Polynomial.map_X,
    map_ofNat, map_mul]
  rw [show (2 : K[X]) = (2 : ℕ) by rfl, Polynomial.map_natCast,
    show (4 : K[X]) = (4 : ℕ) by rfl, Polynomial.map_natCast]
  norm_num

theorem resultant_map_parameters (f : K →+* F) (a b : K) :
    f (resultant a b) = resultant (f a) (f b) := by
  simp only [resultant, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]

/-- Normalized inverse square roots descend exactly: their coefficientwise
image is the normalized inverse square root in the larger field. -/
theorem quartic_normalized_root_map (f : K →+* F) (a b : K) (h₂ : (2 : F) ≠ 0)
    (j : K⟦X⟧) (h : F⟦X⟧)
    (hj₀ : constantCoeff j = 1) (hj : (quartic a b : K⟦X⟧) * j ^ 2 = 1)
    (h₀ : constantCoeff h = 1)
    (hh : (quartic (f a) (f b) : F⟦X⟧) * h ^ 2 = 1) :
    PowerSeries.map f j = h := by
  have hmap₀ : constantCoeff (PowerSeries.map f j) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      coeff_zero_eq_constantCoeff_apply, hj₀, map_one]
  have hmap : (quartic (f a) (f b) : F⟦X⟧) * (PowerSeries.map f j) ^ 2 = 1 := by
    have e := congrArg (PowerSeries.map f) hj
    have hm : PowerSeries.map f (quartic a b : K⟦X⟧) =
        (quartic (f a) (f b) : F⟦X⟧) := by
      ext n
      simp only [PowerSeries.coeff_map, Polynomial.coeff_coe]
      rw [← Polynomial.coeff_map, quartic_map_parameters]
    rw [map_mul, map_pow, map_one, hm] at e
    exact e
  obtain ⟨z, _, huniq⟩ := quartic_normalized_series (f a) (f b) h₂
  exact (huniq _ ⟨hmap₀, hmap⟩).trans (huniq _ ⟨h₀, hh⟩).symm

/-- Any finite field containing the two parameters suffices for the
entire search. The index and the transition count refer to the smaller
field, while the certified vanishing holds in the ambient field. -/
theorem quarticEscapeIndex_subfield {p : ℕ} [Fact p.Prime]
    [CharP K p] [CharP F p] [Fintype K] [DecidableEq K]
    (hp : Odd p) (f : K →+* F) (a b : K)
    (ha : f a ≠ 0) (hb : f b ≠ 0) (hR : resultant (f a) (f b) ≠ 0)
    (h : F⟦X⟧) (h₀ : constantCoeff h = 1)
    (hD : (quartic (f a) (f b) : F⟦X⟧) * h ^ 2 = 1) :
    ∃ n checks : ℕ, quarticEscapeIndex (p := p) a b = some (n, checks) ∧
      checks ≤ Fintype.card K * p ∧ 2 ≤ n ∧ n < p ^ (Fintype.card K + 1) ∧
      coeff n (distinguishedNumerator (f a) * h) = 0 := by
  have h₂K := two_ne_zero_of_odd_prime_char K hp
  have h₂F := two_ne_zero_of_odd_prime_char F hp
  have ha' : a ≠ 0 := by intro e; exact ha (by rw [e, map_zero])
  have hb' : b ≠ 0 := by intro e; exact hb (by rw [e, map_zero])
  have hR' : resultant a b ≠ 0 := by
    intro e
    apply hR
    rw [← resultant_map_parameters, e, map_zero]
  obtain ⟨j, ⟨hj₀, hj⟩, _⟩ := quartic_normalized_series a b h₂K
  obtain ⟨n, checks, hres, hc, hn, hbound, hz⟩ :=
    quarticEscapeIndex_correct hp a b ha' hb' hR' j hj₀ hj
  have hm := quartic_normalized_root_map f a b h₂F j h hj₀ hj h₀ hD
  refine ⟨n, checks, hres, hc, hn, hbound, ?_⟩
  have en : PowerSeries.map f (distinguishedNumerator a) = distinguishedNumerator (f a) := by
    simp [distinguishedNumerator]
  have e := congrArg f hz
  rw [map_zero, ← PowerSeries.coeff_map, map_mul, en, hm] at e
  exact e

/-- The exact generated parameter field F_p(A,B), not the ambient
finite field, controls the coefficient-index bound. The preceding
theorem certifies the search on this very field. -/
theorem distinguished_quartic_parameter_field_bound {p : ℕ} [Fact p.Prime]
    [CharP F p] [Finite F] [Algebra (ZMod p) F]
    (hp : Odd p) (A B : F) (hA : A ≠ 0) (hB : B ≠ 0) (hR : resultant A B ≠ 0)
    (h : F⟦X⟧) (h₀ : constantCoeff h = 1) (hD : (quartic A B : F⟦X⟧) * h ^ 2 = 1) :
    let K := IntermediateField.adjoin (ZMod p) ({A, B} : Set F)
    ∃ n : ℕ, 2 ≤ n ∧ n < p ^ (Nat.card K + 1) ∧
      coeff n (distinguishedNumerator A * h) = 0 := by
  let K := IntermediateField.adjoin (ZMod p) ({A, B} : Set F)
  let a : K := ⟨A, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let b : K := ⟨B, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let f : K →+* F := K.val.toRingHom
  letI : Finite K := Finite.of_injective f f.injective
  letI : Fintype K := Fintype.ofFinite K
  letI : DecidableEq K := Classical.decEq K
  letI : CharP K p := f.charP f.injective p
  have ea : f a = A := rfl
  have eb : f b = B := rfl
  obtain ⟨n, checks, hres, hc, hn, hbound, hz⟩ :=
    quarticEscapeIndex_subfield hp f a b
      (ea.symm ▸ hA) (eb.symm ▸ hB)
      (by rw [ea, eb]; exact hR) h h₀ (by rw [ea, eb]; exact hD)
  change ∃ n : ℕ, 2 ≤ n ∧ n < p ^ (Nat.card K + 1) ∧
    coeff n (distinguishedNumerator A * h) = 0
  rw [Nat.card_eq_fintype_card]
  rw [ea] at hz
  exact ⟨n, hn, hbound, hz⟩

end
end Littlewood
