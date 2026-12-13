import Littlewood.SemilinearProjective
import Littlewood.DigitReversal

namespace Littlewood

noncomputable section

open Polynomial PowerSeries

variable {F : Type*} [Field F] [Finite F]

/-- If the reversal preserves the seeds and conjugates every digit to another
digit, the digit orbits of the seeds stay inside the trapped set and are also
preserved by the reversal. This uses conjugacy on projective points. -/
theorem exists_invariant_digit_orbit {ι : Type*} (digits : ι → SemilinearMatrices F)
    (j : SemilinearMatrices F) (reverse : ι → ι)
    (hconj : ∀ i,
      semilinearPermutation F j * semilinearPermutation F (digits i) *
        (semilinearPermutation F j)⁻¹ = semilinearPermutation F (digits (reverse i)))
    (seeds trapped : Set (ProjectiveLine F)) (hseeds : seeds ⊆ trapped)
    (hseedrev : Set.MapsTo (semilinearPermutation F j) seeds seeds)
    (htrapped : ∀ i, Set.MapsTo (semilinearPermutation F (digits i)) trapped trapped) :
    ∃ S, seeds ⊆ S ∧ S ⊆ trapped ∧
      Subgroup.closure (insert j (Set.range digits)) ≤ semilinearSetStabilizer S := by
  let ψ := semilinearPermutation F
  let J := ψ j
  let K := Subgroup.closure (Set.range digits)
  let D := K.map ψ
  let S : Set (ProjectiveLine F) := {x | ∃ y ∈ seeds, ∃ g ∈ D, g y = x}
  have hd (i : ι) : ψ (digits i) ∈ D := ⟨digits i, Subgroup.subset_closure ⟨i, rfl⟩, rfl⟩
  have hD : D = Subgroup.closure (Set.range fun i => ψ (digits i)) := by
    change (Subgroup.closure (Set.range digits)).map ψ = _
    rw [MonoidHom.map_closure, ← Set.range_comp]
    rfl
  have hc : D ≤ D.comap (MulAut.conj J).toMonoidHom := by
    rw [hD]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap]
    change (MulAut.conj J) (ψ (digits i)) ∈ _
    rw [MulAut.conj_apply]
    change J * ψ (digits i) * J⁻¹ ∈ _
    rw [hconj i]
    exact Subgroup.subset_closure ⟨reverse i, rfl⟩
  have hS : S ⊆ trapped := by
    rintro x ⟨y, hy, g, hg, rfl⟩
    obtain ⟨m, hm, rfl⟩ := hg
    exact generated_semilinear_preserves (Set.range digits) (by
      rintro _ ⟨i, rfl⟩
      exact htrapped i) hm (hseeds hy)
  have hdS (i : ι) : Set.MapsTo (ψ (digits i)) S S := by
    rintro _ ⟨y, hy, g, hg, rfl⟩
    exact ⟨y, hy, ψ (digits i) * g, D.mul_mem (hd i) hg, rfl⟩
  have hjS : Set.MapsTo J S S := by
    rintro _ ⟨y, hy, g, hg, rfl⟩
    refine ⟨J y, hseedrev hy, J * g * J⁻¹, hc hg, ?_⟩
    change J (g (J⁻¹ (J y))) = J (g y)
    rw [Equiv.Perm.inv_apply_self]
  refine ⟨S, fun x hx => ⟨x, hx, 1, D.one_mem, rfl⟩, hS, ?_⟩
  apply (Subgroup.closure_le _).mpr
  intro m hm
  apply mem_semilinearSetStabilizer_of_mapsTo
  rcases Set.mem_insert_iff.mp hm with rfl | ⟨i, rfl⟩
  · exact hjS
  · exact hdS i

/-- The distinguished zero-free sections generate an invariant family of
trapped slopes when all digit matrices are invertible. -/
theorem quartic_invariant_digit_orbit {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp : Odd p) (A B : F) (hA : A ≠ 0) (h : F⟦X⟧)
    (hfix : h = (digitPolynomial p A B : F⟦X⟧) * h ^ p)
    (hfree : ∀ r : ℕ, 0 < r → r < p →
      zeroFree (cartier (frobeniusEquiv F p) p r (distinguishedNumerator A * h)))
    (hdet : ∀ r : ℤ, 0 ≤ r → r < p → det (column p (digitPolynomial p A B) r)
      (column p (digitPolynomial p A B) (r - 1)) ≠ 0) :
    let T := digitPolynomial p A B
    let σ := (frobeniusEquiv F p).symm
    let w := fun i => (σ (initialColumn p T A i).1, σ (initialColumn p T A i).2)
    let digits := fun i : {r : ℤ // 0 ≤ r ∧ r < p} =>
      postTwistedMatrix σ (digitUnit p T i (hdet i i.property.1 i.property.2))
    let j : SemilinearMatrices F := SemidirectProduct.inl (reversalUnit (-A) (neg_ne_zero.mpr hA))
    ∃ S : Set (ProjectiveLine F),
      (∀ r : ℤ, 0 < r → r < p → ∃ x ∈ S, state (w r) = some x) ∧
      (∀ x ∈ S, some x ∈ trappedStates h) ∧
      Subgroup.closure (insert j (Set.range digits)) ≤ semilinearSetStabilizer S := by
  dsimp only
  let T := digitPolynomial p A B
  let σ := (frobeniusEquiv F p).symm
  let w := fun i => (σ (initialColumn p T A i).1, σ (initialColumn p T A i).2)
  let I := {r : ℤ // 0 ≤ r ∧ r < p}
  let digits := fun i : I => postTwistedMatrix σ (digitUnit p T i (hdet i i.property.1 i.property.2))
  let J := reversalUnit (-A) (neg_ne_zero.mpr hA)
  let j : SemilinearMatrices F := SemidirectProduct.inl J
  let reverse := fun i : I => (⟨(p : ℤ) - 1 - i, by have := i.property; omega⟩ : I)
  let seeds : Set (ProjectiveLine F) := {x | ∃ r : ℤ, 0 < r ∧ r < p ∧ state (w r) = some x}
  let trapped : Set (ProjectiveLine F) := {x | some x ∈ trappedStates h}
  have hd : T.natDegree + 2 ≤ 2 * p := by
    change (digitPolynomial p A B).natDegree + 2 ≤ 2 * p
    rw [digitPolynomial_natDegree p hp A B hA]
    have := (Fact.out : p.Prime).two_le
    omega
  have hinit (r : ℤ) (hr₀ : 0 < r) (hr : r < p) :
      ∃ x : F, state (w r) = some (some x) ∧ some (some x) ∈ trappedStates h := by
    have hrn₀ : 0 < r.toNat := by omega
    have hrn : r.toNat < p := by omega
    have e := first_section_trapped_point hrn₀ hrn hd hfix A (hfree r.toNat hrn₀ hrn)
    dsimp only at e
    rw [Int.toNat_of_nonneg hr₀.le] at e
    exact e
  have hseeds : seeds ⊆ trapped := by
    rintro x ⟨r, hr₀, hr, hx⟩
    obtain ⟨y, hy, ht⟩ := hinit r hr₀ hr
    rw [hx] at hy
    exact (Option.some.inj hy).symm ▸ ht
  have hseedrev : Set.MapsTo (semilinearPermutation F j) seeds seeds := by
    rintro x ⟨r, hr₀, hr, hx⟩
    refine ⟨(p : ℤ) - r, by omega, by omega, ?_⟩
    rw [show j = SemidirectProduct.inl J from rfl, semilinear_inl]
    exact initial_point_reversal hp A B hA r x hx
  have hconj (i : I) : semilinearPermutation F j * semilinearPermutation F (digits i) *
      (semilinearPermutation F j)⁻¹ = semilinearPermutation F (digits (reverse i)) := by
    rw [show j = SemidirectProduct.inl J from rfl, semilinear_inl]
    let q := projectivePermutation J
    have hq : q * q = 1 := reversal_projectivity_involutive _ _
    have hi : q⁻¹ = q := by
      calc
        _ = q⁻¹ * (q * q) := by rw [hq, mul_one]
        _ = q := by rw [← mul_assoc, inv_mul_cancel, one_mul]
    change q * semilinearPermutation F (digits i) * q⁻¹ = _
    rw [hi]
    exact (digit_projectivity_reversal hp A B hA i
      (hdet i i.property.1 i.property.2)
      (hdet (reverse i) (reverse i).property.1 (reverse i).property.2)).symm
  have htrapped (i : I) : Set.MapsTo (semilinearPermutation F (digits i)) trapped trapped := by
    intro x hx
    change some (semilinearPermutation F (digits i) x) ∈ trappedStates h
    have e := semilinear_step σ (column p T i) (column p T (i - 1))
      (hdet i i.property.1 i.property.2) x
    change some (semilinearPermutation F (digits i) x) = _ at e
    rw [e]
    have hi : (i : ℤ).toNat < p := by have := i.property; omega
    have hf := trapped_forward hi hd hfix
    rw [Int.toNat_of_nonneg i.property.1] at hf
    exact hf hx
  obtain ⟨S, hS₁, hS₂, hS₃⟩ := exists_invariant_digit_orbit digits j reverse hconj
    seeds trapped hseeds hseedrev htrapped
  refine ⟨S, ?_, hS₂, hS₃⟩
  intro r hr₀ hr
  obtain ⟨x, hx, _⟩ := hinit r hr₀ hr
  exact ⟨some x, hS₁ ⟨r, hr₀, hr, hx⟩, hx⟩

end
end Littlewood
