import Littlewood.GenusClassification

namespace Littlewood

noncomputable section

open scoped LaurentSeries Polynomial

variable {F E : Type*} [Field F] [Field E]

theorem finite_subfield_contains {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    [Algebra.IsAlgebraic (ZMod p) F] (s : Finset F) :
    ∃ K : IntermediateField (ZMod p) F, Finite K ∧ ∀ x ∈ s, x ∈ K := by
  let K := IntermediateField.adjoin (ZMod p) (s : Set F)
  letI : Finite (s : Set F) := s.finite_toSet.to_subtype
  letI : FiniteDimensional (ZMod p) K := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have hK : Finite K := Finite.of_equiv (Module.Basis.ofVectorSpaceIndex (ZMod p) K → ZMod p)
    (Module.Basis.ofVectorSpace (ZMod p) K).equivFun.symm
  exact ⟨K, hK, fun x hx => IntermediateField.subset_adjoin (ZMod p) (s : Set F) hx⟩

def laurentCoefficientMap (f : F →+* E) : F⸨X⸩ →+* E⸨X⸩ where
  toFun x := x.map f
  map_zero' := by ext i; simp
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom

@[simp] theorem coeff_laurentCoefficientMap (f : F →+* E) (x : F⸨X⸩) (i : ℤ) :
    (laurentCoefficientMap f x).coeff i = f (x.coeff i) := rfl

theorem laurentDegree_coefficientMap (f : F →+* E) (x : F⸨X⸩) :
    laurentDegree (laurentCoefficientMap f x) = laurentDegree x := by
  by_cases hx : x = 0
  · simp [hx, laurentDegree]
  apply laurentDegree_of_leading_coeff _ x.order
  · rw [coeff_laurentCoefficientMap]
    exact fun e => HahnSeries.coeff_order_ne_zero hx (f.injective (e.trans (map_zero f).symm))
  · intro j hj
    rw [coeff_laurentCoefficientMap, HahnSeries.coeff_eq_zero_of_lt_order hj, map_zero]

theorem atInfinity_coefficientMap (f : F →+* E) (P : F[X]) :
    laurentCoefficientMap f (atInfinity P) = atInfinity (P.map f) := by
  ext i
  simp only [coeff_laurentCoefficientMap, atInfinity_coeff, Polynomial.coeff_map]
  split_ifs <;> simp

theorem polynomialPart_coefficientMap (f : F →+* E) (x : F⸨X⸩) :
    polynomialPart (laurentCoefficientMap f x) = (polynomialPart x).map f := by
  ext n
  rw [polynomialPart_coeff, Polynomial.coeff_map, polynomialPart_coeff, coeff_laurentCoefficientMap]

theorem fractionalPart_coefficientMap (f : F →+* E) (x : F⸨X⸩) :
    fractionalPart (laurentCoefficientMap f x) = laurentCoefficientMap f (fractionalPart x) := by
  rw [fractionalPart, polynomialPart_coefficientMap, ← atInfinity_coefficientMap, ← map_sub]
  rfl

end
end Littlewood
