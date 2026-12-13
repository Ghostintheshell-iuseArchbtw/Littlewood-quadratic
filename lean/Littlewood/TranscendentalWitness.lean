import Littlewood.DicksonMatrix

namespace Littlewood

noncomputable section

open Polynomial
open scoped LaurentSeries Matrix

variable {F : Type*} [Field F]

/-- Scalar multiplication of a Laurent series by an embedded constant
acts coefficientwise. -/
theorem atInfinity_constant_mul_coeff (u : F) (x : F⸨X⸩) (i : ℤ) :
    (atInfinity (C u) * x).coeff i = u * x.coeff i := by
  rw [atInfinity_C]
  change (HahnSeries.single (0 : ℤ) u * x).coeff i = _
  simpa only [add_zero] using
    (HahnSeries.coeff_single_mul_add (r := u) (x := x) (a := i) (b := (0 : ℤ)))

/-- Subtract a scaled high-order Dickson polynomial without changing
the vanishing of the first r reciprocal coefficients. -/
theorem reciprocal_coeff_sub_scaled (M P : F[X]) (u : F) (γ : F⸨X⸩)
    (i : ℤ) (hM : (atInfinity M / γ).coeff i = 0)
    (hP : (atInfinity P / γ).coeff i = 0) :
    (atInfinity (M - C u * P) / γ).coeff i = 0 := by
  rw [map_sub, map_mul, sub_div, mul_div_assoc, HahnSeries.coeff_sub,
    atInfinity_constant_mul_coeff, hM, hP, mul_zero, sub_zero]

/-- Every polynomial of degree < r+n whose first r reciprocal coefficients
vanish lies in the span of the n shifted Dickson polynomials of orders
r,...,r+n-1. The proof is descending elimination of its top coefficient,
including the zero polynomial and empty-family cases. -/
theorem highDickson_expansion_of_vanishing (c A : F) (hA : A ≠ 0)
    (h₂ : (2 : F) ≠ 0) (γ : F⸨X⸩)
    (hγ : γ ^ 2 = atInfinity ((X - C c) ^ 2 + C A))
    (hγ₀ : γ.coeff (-1) = 1) (hγb : ∀ i < -1, γ.coeff i = 0)
    (r n : ℕ) (M : F[X]) (hMd : M = 0 ∨ M.natDegree < r + n)
    (hvan : ∀ i : ℤ, 0 < i → i ≤ (r : ℤ) → (atInfinity M / γ).coeff i = 0) :
    ∃ v : Fin n → F, highDicksonSum c A r n v = M := by
  have hγn : γ ≠ 0 := by intro h; simp [h] at hγ₀
  obtain ⟨hγd, hγl⟩ := laurent_leadingCoeff_of_normalized γ hγ₀ hγb
  let D : F[X] := (X - C c) ^ 2 + C A
  have hD : D.natDegree = 2 := quadratic_radicand_degree c A
  have hDs : Squarefree D := (quadratic_radicand_separable c A h₂ hA).squarefree
  have hfrac (P : F[X]) (hP : P ≠ 0) :
      fractionalPart (atInfinity P / γ) ≠ 0 :=
    reciprocal_fractionalPart_ne_zero D P hDs (by omega) hP γ hγn hγ
  induction n generalizing M with
  | zero =>
    have hM : M = 0 := by
      by_contra hn
      have hd := hMd.resolve_left hn
      have hlo := (reciprocalOrder_ge_iff_coeff γ M (hfrac M hn) r).mpr hvan
      have hup := reciprocalOrder_le_natDegree D M hn hD hDs h₂ γ hγ hγd hγl
      omega
    refine ⟨fun j => Fin.elim0 j, ?_⟩
    simp [highDicksonSum, hM]
  | succ n ih =>
    let d := r + n
    let P := shiftedDickson c A d
    obtain ⟨hPd, hPl⟩ := shiftedDickson_degree_leading c A h₂ d
    change P.natDegree = d at hPd
    change P.leadingCoeff = 2 ^ (d - 1) at hPl
    have hPln : P.leadingCoeff ≠ 0 := hPl.trans_ne (pow_ne_zero _ h₂)
    have hP : P ≠ 0 := leadingCoeff_ne_zero.mp hPln
    have hc : P.coeff d = P.leadingCoeff := by
      calc
        _ = P.coeff P.natDegree := congrArg P.coeff hPd.symm
        _ = _ := coeff_natDegree
    let u := M.coeff d / P.leadingCoeff
    let R := M - C u * P
    have htop : R.coeff d = 0 := by
      change (M - C u * P).coeff d = 0
      rw [coeff_sub, coeff_C_mul, hc]
      dsimp only [u]
      rw [div_mul_cancel₀ _ hPln, sub_self]
    have hlarge (k : ℕ) (hk : d < k) : R.coeff k = 0 := by
      change (M - C u * P).coeff k = 0
      rw [coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (show P.natDegree < k by omega), mul_zero, sub_zero]
      rcases hMd with hMz | hMlt
      · simp [hMz]
      · apply coeff_eq_zero_of_natDegree_lt
        dsimp only [d] at hk
        omega
    have hRd : R = 0 ∨ R.natDegree < r + n := by
      by_cases hz : R = 0
      · exact Or.inl hz
      · right
        by_contra! hge
        have hge' : d ≤ R.natDegree := hge
        have hz' : R.coeff R.natDegree = 0 := by
          rcases eq_or_lt_of_le hge' with he | he
          · rw [← he]
            exact htop
          · exact hlarge _ he
        rw [coeff_natDegree] at hz'
        exact (leadingCoeff_ne_zero.mpr hz) hz'
    have hκ : reciprocalOrder γ P = d := shiftedDickson_reciprocalOrder c A hA h₂ γ hγ hγ₀ hγb d
    have hPv := (reciprocalOrder_ge_iff_coeff γ P (hfrac P hP) r).mp (by rw [hκ]; dsimp [d]; omega)
    have hRv (i : ℤ) (hi : 0 < i) (hir : i ≤ (r : ℤ)) :
        (atInfinity R / γ).coeff i = 0 :=
      reciprocal_coeff_sub_scaled M P u γ i (hvan i hi hir) (hPv i hi hir)
    obtain ⟨v, hv⟩ := ih R hRd hRv
    refine ⟨Fin.snoc v u, ?_⟩
    have hs : highDicksonSum c A r (n + 1) (Fin.snoc v u) =
        highDicksonSum c A r n v + C u * P := by
      unfold highDicksonSum
      rw [Fin.sum_univ_castSucc]
      simp [P, d]
    rw [hs, hv]
    dsimp only [R]
    ring

/-- Equal nonzero high-order expansions at the two centers force a
singular square coefficient matrix. -/
theorem highDicksonMatrix_det_zero_of_common (A B : F) (a b : ℕ)
    (M : F[X]) (hM : M ≠ 0) (v : Fin b → F) (w : Fin a → F)
    (hv : highDicksonSum 0 A a b v = M)
    (hw : highDicksonSum 1 B b a w = M) :
    (highDicksonMatrix A B a b).det = 0 := by
  classical
  let z : Fin b ⊕ Fin a → F := Sum.elim v (fun j => -w j)
  have hzn : z ≠ 0 := by
    intro h
    have hvz : v = 0 := by
      funext j
      exact congrFun h (Sum.inl j)
    apply hM
    rw [← hv, hvz]
    simp [highDicksonSum]
  have hz : highDicksonMatrix A B a b *ᵥ z = 0 := by
    funext i
    let k := ((finSumFinEquiv i : Fin (b + a)) : ℕ)
    have he := congrArg (fun P : F[X] => P.coeff k) (hv.trans hw.symm)
    change (highDicksonSum 0 A a b v).coeff k =
      (highDicksonSum 1 B b a w).coeff k at he
    simp only [highDicksonSum, finset_sum_coeff, coeff_C_mul] at he
    change (∑ j, (highDicksonColumn A B a b j).coeff k * z j) = 0
    simp only [Fintype.sum_sum_type, highDicksonColumn, z, Sum.elim_inl, Sum.elim_inr,
      mul_neg, Finset.sum_neg_distrib]
    have e₁ : (∑ j : Fin b, (shiftedDickson (0 : F) A (a + j.val)).coeff k * v j) =
        ∑ j : Fin b, v j * (shiftedDickson 0 A (a + j.val)).coeff k := by
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have e₂ : (∑ j : Fin a, (shiftedDickson (1 : F) B (b + j.val)).coeff k * w j) =
        ∑ j : Fin a, w j * (shiftedDickson 1 B (b + j.val)).coeff k := by
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [e₁, e₂, he, add_neg_cancel]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨z, hzn, hz⟩

/-- Every positive witness yields a singular member of the square
constraint family. This completes the bridge from arbitrary denominators
to the determinant obstruction, without a degree cutoff assumption. -/
theorem positive_witness_singular_matrix (A B : F) (hA : A ≠ 0) (hB : B ≠ 0)
    (h₂ : (2 : F) ≠ 0) (α β : F⸨X⸩)
    (ha : α ^ 2 = atInfinity ((X - C (0 : F)) ^ 2 + C A))
    (hb : β ^ 2 = atInfinity ((X - C (1 : F)) ^ 2 + C B))
    (ha₀ : α.coeff (-1) = 1) (hb₀ : β.coeff (-1) = 1)
    (hab : ∀ i < -1, α.coeff i = 0) (hbb : ∀ i < -1, β.coeff i = 0)
    (M : F[X]) (hM : M ≠ 0) (hs : 1 ≤ reciprocalScore α β M) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (highDicksonMatrix A B a b).det = 0 := by
  let D₁ : F[X] := (X - C (0 : F)) ^ 2 + C A
  let D₂ : F[X] := (X - C (1 : F)) ^ 2 + C B
  have hd₁ : D₁.natDegree = 2 := quadratic_radicand_degree 0 A
  have hd₂ : D₂.natDegree = 2 := quadratic_radicand_degree 1 B
  have hs₁ : Squarefree D₁ := (quadratic_radicand_separable 0 A h₂ hA).squarefree
  have hs₂ : Squarefree D₂ := (quadratic_radicand_separable 1 B h₂ hB).squarefree
  obtain ⟨had, hal⟩ := laurent_leadingCoeff_of_normalized α ha₀ hab
  obtain ⟨hbd, hbl⟩ := laurent_leadingCoeff_of_normalized β hb₀ hbb
  have han : α ≠ 0 := by intro h; simp [h] at ha₀
  have hbn : β ≠ 0 := by intro h; simp [h] at hb₀
  have ea := reciprocalOrder_le_natDegree D₁ M hM hd₁ hs₁ h₂ α ha had hal
  have eb := reciprocalOrder_le_natDegree D₂ M hM hd₂ hs₂ h₂ β hb hbd hbl
  unfold reciprocalScore at hs
  have hka : 1 ≤ reciprocalOrder α M := by omega
  have hkb : 1 ≤ reciprocalOrder β M := by omega
  let a := (reciprocalOrder α M).toNat
  let b := (reciprocalOrder β M).toNat
  have ea' : (a : ℤ) = reciprocalOrder α M := Int.toNat_of_nonneg (by omega)
  have eb' : (b : ℤ) = reciprocalOrder β M := Int.toNat_of_nonneg (by omega)
  have hap : 0 < a := by omega
  have hbp : 0 < b := by omega
  have hMd : M.natDegree < a + b := by omega
  have efa := reciprocal_fractionalPart_ne_zero D₁ M hs₁ (by omega) hM α han ha
  have efb := reciprocal_fractionalPart_ne_zero D₂ M hs₂ (by omega) hM β hbn hb
  have hva := (reciprocalOrder_ge_iff_coeff α M efa a).mp (by rw [ea'])
  have hvb := (reciprocalOrder_ge_iff_coeff β M efb b).mp (by rw [eb'])
  obtain ⟨v, hv⟩ := highDickson_expansion_of_vanishing 0 A hA h₂ α ha ha₀ hab a b M
    (Or.inr hMd) hva
  obtain ⟨w, hw⟩ := highDickson_expansion_of_vanishing 1 B hB h₂ β hb hb₀ hbb b a M
    (Or.inr (by omega)) hvb
  exact ⟨a, b, hap, hbp, highDicksonMatrix_det_zero_of_common A B a b M hM v w hv hw⟩

/-- The transcendental specialization excludes all positive reciprocal
witnesses, not just those of bounded polynomial degree. -/
theorem transcendental_no_positive_witness
    {k K : Type*} [Field k] [Field K] [Algebra k K]
    (h₂k : (2 : k) ≠ 0) (h₂ : (2 : K) ≠ 0)
    (s : K) (hs : Transcendental k s) (U V : k[X])
    (hU : U.eval 0 = 0) (hV : V.eval 0 = 0)
    (hA : Polynomial.aeval s U ≠ 0) (hB : Polynomial.aeval s V ≠ 0)
    (α β : K⸨X⸩)
    (ha : α ^ 2 = atInfinity ((X - C (0 : K)) ^ 2 + C (Polynomial.aeval s U)))
    (hb : β ^ 2 = atInfinity ((X - C (1 : K)) ^ 2 + C (Polynomial.aeval s V)))
    (ha₀ : α.coeff (-1) = 1) (hb₀ : β.coeff (-1) = 1)
    (hab : ∀ i < -1, α.coeff i = 0) (hbb : ∀ i < -1, β.coeff i = 0) :
    ∀ M : K[X], M ≠ 0 → ¬ 1 ≤ reciprocalScore α β M := by
  intro M hM hscore
  obtain ⟨a, b, ha', hb', he⟩ := positive_witness_singular_matrix _ _ hA hB h₂
    α β ha hb ha₀ hb₀ hab hbb M hM hscore
  exact highDicksonMatrix_transcendental_det_ne_zero h₂k s hs U V hU hV a b ha' hb' he

end
end Littlewood
