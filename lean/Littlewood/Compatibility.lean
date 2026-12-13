import Littlewood.InvariantOrbit
import Littlewood.Overlap

namespace Littlewood

noncomputable section

open Polynomial PowerSeries
open scoped Pointwise

variable {F : Type*} [Field F] [Finite F]

theorem quartic_trapped_excludes_slope_zero {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp : Odd p) (A B : F) (hA : A ≠ 0) {h : F⟦X⟧}
    (hfix : h = (digitPolynomial p A B : F⟦X⟧) * h ^ p) :
    some (some 0) ∉ trappedStates h := by
  let T := digitPolynomial p A B
  let v := column p T
  let σ := (frobeniusEquiv F p).symm
  have hp₂ := (Fact.out : p.Prime).two_le
  have hp₃ : 3 ≤ p := by obtain ⟨k, hk⟩ := hp; omega
  have hdeg : T.natDegree = 2 * p - 2 := digitPolynomial_natDegree p hp A B hA
  have hfwd (r : ℤ) (hr : 0 ≤ r) (hrp : r < p) :
      Set.MapsTo (step σ (v r) (v (r - 1))) (trappedStates h) (trappedStates h) := by
    have hrₙ : r.toNat < p := by omega
    simpa only [v, σ, Int.toNat_of_nonneg hr] using
      trapped_forward hrₙ (show T.natDegree + 2 ≤ 2 * p by omega) hfix
  obtain ⟨hz, hi⟩ := trapped_excludes_zero_and_infinity h
  have hlast : (v ((p : ℤ) - 1)).2 = 0 := intCoeff_above_degree _ _ (by omega)
  have hlead : (v ((p : ℤ) - 2)).2 ≠ 0 := by
    have e : (p : ℤ) + ((p : ℤ) - 2) = (T.natDegree : ℤ) := by omega
    change intCoeff T _ ≠ 0
    rw [e, intCoeff_natCast, coeff_natDegree]
    have hd : T.natDegree ≠ 0 := by omega
    exact leadingCoeff_ne_zero.mpr (fun e => hd (by simp [e]))
  exact zero_not_trapped σ v p hp₂ _ hi hz hfwd hlast hlead

omit [Finite F] in
theorem semilinear_inverse_preserves {H : Subgroup (SemilinearMatrices F)}
    {S : Set (ProjectiveLine F)} (hH : H ≤ semilinearSetStabilizer S)
    {g : SemilinearMatrices F} (hg : g ∈ H) {x : ProjectiveLine F} (hx : x ∈ S) :
    (semilinearPermutation F g)⁻¹ x ∈ S := by
  have he : (semilinearPermutation F g⁻¹) • S = S :=
    MulAction.mem_stabilizer_iff.mp (hH (H.inv_mem hg))
  rw [← he, ← map_inv]
  exact Set.smul_mem_smul_set hx

/-- The common second fixed point gives the compatibility equation for all
nonzero digits. Every digit fixing slope zero also fixes that common point. -/
theorem quartic_compatibility {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp : Odd p) (h₂ : (2 : F) ≠ 0) (A B : F) (hA : A ≠ 0) (h : F⟦X⟧)
    (hfix : h = (digitPolynomial p A B : F⟦X⟧) * h ^ p)
    (hfree : ∀ r : ℕ, 0 < r → r < p →
      zeroFree (cartier (frobeniusEquiv F p) p r (distinguishedNumerator A * h)))
    (hdet : ∀ r : ℤ, 0 ≤ r → r < p → det (column p (digitPolynomial p A B) r)
      (column p (digitPolynomial p A B) (r - 1)) ≠ 0) :
    let T := digitPolynomial p A B
    let v := column p T
    let digits := fun i : {r : ℤ // 0 ≤ r ∧ r < p} =>
      postTwistedMatrix (frobeniusEquiv F p).symm (digitUnit p T i (hdet i i.property.1 i.property.2))
    ∃ s : F, s ≠ 0 ∧
      (∀ r : ℤ, 0 < r → r < p →
        let a := det (v r) (v (r - 2)) / det (v (r - 1)) (v (r - 2))
        let b := det (v (r - 1)) (v r) / det (v (r - 1)) (v (r - 2))
        a ≠ 0 ∧ b + A = a * s ∧ initialColumn p T A r = scale a (columnMap (v (r - 1)) (v (r - 2)) (1, s))) ∧
      (∀ i, semilinearPermutation F (digits i) (some 0) = some 0 →
        semilinearPermutation F (digits i) (some s) = some s) := by
  dsimp only
  let T := digitPolynomial p A B
  let v := column p T
  let σ := (frobeniusEquiv F p).symm
  let I := {r : ℤ // 0 ≤ r ∧ r < p}
  let R := {r : ℤ // 0 < r ∧ r < p}
  let curr (r : R) : I := ⟨r, r.property.1.le, r.property.2⟩
  let prev (r : R) : I := ⟨(r : ℤ) - 1, by have := r.property; omega⟩
  let M (i : I) := digitUnit p T i (hdet i i.property.1 i.property.2)
  let d (i : I) := postTwistedMatrix σ (M i)
  let J := reversalUnit (-A) (neg_ne_zero.mpr hA)
  let j : SemilinearMatrices F := SemidirectProduct.inl J
  let H := Subgroup.closure (insert j (Set.range d))
  obtain ⟨S, hseed, htrap, hH⟩ := quartic_invariant_digit_orbit hp A B hA h hfix hfree hdet
  change H ≤ semilinearSetStabilizer S at hH
  have hInf : (none : ProjectiveLine F) ∉ S :=
    fun hs => (trapped_excludes_zero_and_infinity h).2 (htrap _ hs)
  have hZero : some (0 : F) ∉ S :=
    fun hs => quartic_trapped_excludes_slope_zero hp A B hA hfix (htrap _ hs)
  have hd (i : I) : d i ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have hj : j ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  have hmove : ∃ m : linearPart H, projectiveMap (m : Matrix.GeneralLinearGroup (Fin 2) F)
      (some 0) ≠ some 0 := by
    refine ⟨⟨J, hj⟩, ?_⟩
    rw [reversal_moves_zero]
    simp
  let a (r : R) := det (v r) (v ((r : ℤ) - 2)) / det (v ((r : ℤ) - 1)) (v ((r : ℤ) - 2))
  let b (r : R) := det (v ((r : ℤ) - 1)) (v r) / det (v ((r : ℤ) - 1)) (v ((r : ℤ) - 2))
  let U₀ (r : R) := ((M (prev r))⁻¹ * M (curr r)) * J
  have hU (r : R) : U₀ r ∈ linearPart H := by
    change SemidirectProduct.inl (U₀ r) ∈ H
    rw [show U₀ r = ((M (prev r))⁻¹ * M (curr r)) * J from rfl,
      map_mul, ← postTwistedMatrix_inv_mul σ]
    exact H.mul_mem (H.mul_mem (H.inv_mem (hd (prev r))) (hd (curr r))) hj
  let U (r : R) : linearPart H := ⟨U₀ r, hU r⟩
  have h₂' (r : R) : ((r : ℤ) - 1) - 1 = (r : ℤ) - 2 := by omega
  have hprev (r : R) : det (v ((r : ℤ) - 1)) (v ((r : ℤ) - 2)) ≠ 0 := by
    have e := hdet (prev r) (prev r).property.1 (prev r).property.2
    change det (v ((r : ℤ) - 1)) (v (((r : ℤ) - 1) - 1)) ≠ 0 at e
    simpa only [h₂' r] using e
  have hcurr (r : R) : det (v r) (v ((r : ℤ) - 1)) ≠ 0 := hdet r r.property.1.le r.property.2
  have hMprev (r : R) : M (prev r) = matrixOfColumns (v ((r : ℤ) - 1)) (v ((r : ℤ) - 2)) (hprev r) := by
    apply Matrix.GeneralLinearGroup.ext
    intro i k
    change (!![(v ((r : ℤ) - 1)).1, (v (((r : ℤ) - 1) - 1)).1;
      (v ((r : ℤ) - 1)).2, (v (((r : ℤ) - 1) - 1)).2] : Matrix (Fin 2) (Fin 2) F) i k = _
    rw [h₂' r]
    rfl
  have hMcurr (r : R) : M (curr r) = matrixOfColumns (v r) (v ((r : ℤ) - 1)) (hcurr r) := rfl
  have hcol (r : R) : columnMap (v ((r : ℤ) - 1)) (v ((r : ℤ) - 2)) (a r, b r + A) =
      initialColumn p T A r := by
    rw [show (a r, b r + A) = _ from rfl, overlap_initial_coordinates _ _ _ (hprev r) A]
    simp only [v, column, initialColumn]
  have hpoint (r : R) : ∃ x ∈ S, state (a r, b r + A) = some x := by
    obtain ⟨x, hx, he⟩ := hseed r r.property.1 r.property.2
    change state (σ (initialColumn p T A r).1, σ (initialColumn p T A r).2) = some x at he
    have he' : state (transport σ (v ((r : ℤ) - 1)) (v ((r : ℤ) - 2)) (a r, b r + A)) = some x := by
      simpa only [transport, hcol r] using he
    have e := state_of_semilinear_preimage σ _ _ _ (hprev r) x he'
    rw [← hMprev r] at e
    exact ⟨_, semilinear_inverse_preserves hH (hd (prev r)) hx, e⟩
  have ha (r : R) : a r ≠ 0 := by
    obtain ⟨x, hx, e⟩ := hpoint r
    intro h₀
    by_cases hb₀ : b r + A = 0
    · simp [state, h₀, hb₀] at e
    · have ex : none = x := by simpa [state, h₀, hb₀] using e
      exact hInf (ex.symm ▸ hx)
  let t (r : R) : ProjectiveLine F := some ((b r + A) / a r)
  have ht (r : R) : t r ∈ S := by
    obtain ⟨x, hx, e⟩ := hpoint r
    have ex : t r = x := by simpa [state, ha r, t] using e
    exact ex.symm ▸ hx
  have hm (r : R) : (U₀ r : Matrix (Fin 2) (Fin 2) F) = !![-A, a r; 0, b r] := by
    rw [show U₀ r = ((M (prev r))⁻¹ * M (curr r)) * J from rfl, hMprev, hMcurr]
    exact overlap_reversal_matrix _ _ _ (hprev r) (hcurr r) (-A) (neg_ne_zero.mpr hA)
  have hf (r : R) : projectivePermutation (U₀ r) ≠ 1 ∧ projectiveMap (U₀ r) (some 0) = some 0 ∧
      projectiveMap (U₀ r) (t r) = t r := by
    simpa only [t, sub_neg_eq_add] using upper_triangular_projective_fixed_points (U₀ r) _ _ _ (hm r)
      (ha r) (overlap_second_ne_zero _ _ _ (hprev r) (hcurr r)) (neg_ne_zero.mpr hA)
  let r₀ : R := ⟨1, by have := (Fact.out : p.Prime).two_le; omega⟩
  obtain ⟨point, hpS, hall⟩ := common_fixed_points_in_invariant_set h₂ hH hZero hmove r₀ U t ht
    (fun r => (hf r).1) (fun r => (hf r).2.1) (fun r => (hf r).2.2)
  let s := (b r₀ + A) / a r₀
  have hsp : some s = point := hall r₀
  refine ⟨s, fun e => hZero (show some (0 : F) ∈ S from e ▸ hsp.symm ▸ hpS), ?_, ?_⟩
  · intro r hr₀ hr
    let i : R := ⟨r, hr₀, hr⟩
    have he : (b i + A) / a i = s := Option.some.inj ((hall i).trans hsp.symm)
    have hh : b i + A = a i * s := by rw [mul_comm]; exact (div_eq_iff (ha i)).mp he
    refine ⟨ha i, hh, ?_⟩
    rw [← hcol i, hh]
    apply Prod.ext <;> simp only [columnMap, scale, one_mul] <;> ring
  · intro i hi
    have hsfix : projectiveMap (U₀ r₀) (some s) = some s := (hf r₀).2.2
    exact semilinear_fixes_second_point_of_linear_stabilizer h₂ hH hZero (hsp.symm ▸ hpS) hmove
      (U r₀) (hf r₀).1 (hf r₀).2.1 hsfix (d i) (hd i) hi

end
end Littlewood
