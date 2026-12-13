import Littlewood.MatrixReciprocity
import Littlewood.SemilinearProjective

namespace Littlewood

noncomputable section
open scoped Classical Matrix
open Polynomial PowerSeries

variable {F : Type*} [Field F]

def reversalUnit (c : F) (hc : c ≠ 0) : Matrix.GeneralLinearGroup (Fin 2) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (reversalMatrix c) (by
    simpa [Matrix.det_fin_two, reversalMatrix] using hc)

theorem reversal_moves_zero (c : F) (hc : c ≠ 0) :
    projectiveMap (reversalUnit c hc) (some 0) = none := by
  unfold projectiveMap
  have e : pairOfVec ((reversalMatrix c) *ᵥ lineVector (some (0 : F))) = (0, c) := by
    rw [pairOfVec_mulVec]
    change ((1 : F) * 0 + 0 * 1, (1 : F) * c + 0 * 0) = (0,c)
    simp
  change (state (pairOfVec ((reversalMatrix c) *ᵥ lineVector (some 0)))).join = none
  rw [e]
  simp [state, hc]

theorem reversal_projectivity_involutive (c : F) (hc : c ≠ 0) :
    projectivePermutation (reversalUnit c hc) * projectivePermutation (reversalUnit c hc) = 1 := by
  rw [← map_mul]
  let J := reversalUnit c hc
  have h : (↑(J * J) : Matrix (Fin 2) (Fin 2) F) = c • (↑(1 : Matrix.GeneralLinearGroup (Fin 2) F) :
      Matrix (Fin 2) (Fin 2) F) := by
    change reversalMatrix c * reversalMatrix c = c • (1 : Matrix (Fin 2) (Fin 2) F)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [reversalMatrix]
  apply Equiv.ext
  intro x
  change projectiveMap (J * J) x = x
  exact (congrFun (projectiveMap_congr_scale (J * J) 1 c hc h) x).trans
    (projectiveMap_one x)

def digitUnit (p : ℕ) (T : F[X]) (r : ℤ)
    (h : det (column p T r) (column p T (r - 1)) ≠ 0) :
    Matrix.GeneralLinearGroup (Fin 2) F :=
  matrixOfColumns (column p T r) (column p T (r - 1)) h

theorem digitUnit_val (p : ℕ) (T : F[X]) (r : ℤ)
    (h : det (column p T r) (column p T (r - 1)) ≠ 0) :
    (↑(digitUnit p T r h) : Matrix (Fin 2) (Fin 2) F) = digitMatrix p (intCoeff T) r := rfl

theorem digit_projectivity_reversal {p : ℕ} [Fact p.Prime] [CharP F p] [Finite F]
    (hp : Odd p) (A B : F) (hA : A ≠ 0) (r : ℤ)
    (hr : det (column p (digitPolynomial p A B) r)
      (column p (digitPolynomial p A B) (r - 1)) ≠ 0)
    (hs : det (column p (digitPolynomial p A B) ((p : ℤ) - 1 - r))
      (column p (digitPolynomial p A B) (((p : ℤ) - 1 - r) - 1)) ≠ 0) :
    let σ := (frobeniusEquiv F p).symm
    let J := projectivePermutation (reversalUnit (-A) (neg_ne_zero.mpr hA))
    let D := fun i h => semilinearPermutation F (postTwistedMatrix σ (digitUnit p
      (digitPolynomial p A B) i h))
    D ((p : ℤ) - 1 - r) hs = J * D r hr * J := by
  dsimp only
  let T := digitPolynomial p A B
  let ϕ := frobeniusEquiv F p
  let σ := ϕ.symm
  let j := reversalUnit (-A) (neg_ne_zero.mpr hA)
  let M := digitUnit p T r hr
  let N := digitUnit p T ((p : ℤ) - 1 - r) hs
  let k := (-A) ^ (-r - 1)
  let j' := (fieldAutOnMatrices F ϕ) j
  have hj : (j' : Matrix (Fin 2) (Fin 2) F) = reversalMatrix ((-A) ^ p) := by
    ext i l
    change ϕ ((reversalMatrix (-A)) i l) = _
    fin_cases i <;> fin_cases l
    · simp [reversalMatrix]
    · simp [reversalMatrix]
    · exact frobeniusEquiv_def F p (-A)
    · simp [reversalMatrix]
  have hN : (N : Matrix (Fin 2) (Fin 2) F) = k • (↑(j' * M * j) : Matrix (Fin 2) (Fin 2) F) := by
    change (↑(digitUnit p T ((p : ℤ) - 1 - r) hs) : Matrix (Fin 2) (Fin 2) F) = _
    rw [digitUnit_val, Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, hj]
    change _ = k • (reversalMatrix ((-A) ^ p) * digitMatrix p (intCoeff T) r * reversalMatrix (-A))
    exact quartic_digit_matrix_reciprocity p hp A B hA r
  have hP : projectivePermutation N = projectivePermutation (j' * M * j) := by
    apply Equiv.ext
    exact congrFun (projectiveMap_congr_scale N _ k (zpow_ne_zero _ (neg_ne_zero.mpr hA)) hN)
  change semilinearPermutation F (postTwistedMatrix σ N) =
    projectivePermutation j * semilinearPermutation F (postTwistedMatrix σ M) * projectivePermutation j
  rw [postTwistedMatrix_action, postTwistedMatrix_action, hP, map_mul, map_mul]
  have ef : pointAut ϕ * projectivePermutation j = projectivePermutation j' * pointAut ϕ :=
    pointAut_mul_projectivePermutation ϕ j
  have ee : pointAut ϕ * pointAut σ = 1 := by
    rw [← map_mul]
    exact congrArg pointAut (mul_inv_cancel ϕ) |>.trans (map_one pointAut)
  have ee' : pointAut σ * pointAut ϕ = 1 := by
    rw [← map_mul]
    exact congrArg pointAut (inv_mul_cancel ϕ) |>.trans (map_one pointAut)
  have ep : pointAut σ * projectivePermutation j' = projectivePermutation j * pointAut σ := by
    calc
      _ = pointAut σ * (projectivePermutation j' * pointAut ϕ) * pointAut σ := by
        simp only [mul_assoc, ee, mul_one]
      _ = _ := by rw [← ef, ← mul_assoc, ee', one_mul]
  simp only [← mul_assoc, ep]

/-- The signed-index coefficients of the weighted numerator. -/
def weightedIntCoeff (T : F[X]) (A : F) (i : ℤ) : F :=
  intCoeff T i + A * intCoeff T (i - 2)

theorem weighted_int_reciprocity (p : ℕ) (hp : Odd p) (A B : F) (hA : A ≠ 0) (i : ℤ) :
    weightedIntCoeff (digitPolynomial p A B) A (2 * (p : ℤ) - i) =
      -((-A) ^ ((p : ℤ) - i)) * weightedIntCoeff (digitPolynomial p A B) A i := by
  let c := -A
  have hc : c ≠ 0 := neg_ne_zero.mpr hA
  let T := digitPolynomial p A B
  have h₁ : intCoeff T (2 * (p : ℤ) - i) = c ^ ((p : ℤ) - i + 1) * intCoeff T (i - 2) := by
    convert digit_int_reciprocity p hp A B hA (i - 2) using 2 <;> try omega
    congr 1
    omega
  have h₂ : intCoeff T (2 * (p : ℤ) - i - 2) =
      c ^ ((p : ℤ) - i + -1) * intCoeff T i := by
    convert digit_int_reciprocity p hp A B hA i using 2 <;> try omega
    congr 1
    omega
  change intCoeff T (2 * (p : ℤ) - i) + A * intCoeff T (2 * (p : ℤ) - i - 2) =
    -(c ^ ((p : ℤ) - i)) * (intCoeff T i + A * intCoeff T (i - 2))
  rw [h₁, h₂, zpow_add₀ hc, zpow_add₀ hc, zpow_one, zpow_neg_one]
  have e : A = -c := by simp [c]
  rw [e]
  field_simp
  ring

theorem initialColumn_eq_weighted (p : ℕ) (T : F[X]) (A : F) (r : ℤ) :
    initialColumn p T A r = (weightedIntCoeff T A r, weightedIntCoeff T A ((p : ℤ) + r)) := by
  simp only [initialColumn, weightedIntCoeff, add_sub_assoc]

theorem initial_column_reversal (p : ℕ) (hp : Odd p) (A B : F) (hA : A ≠ 0) (r : ℤ) :
    let T := digitPolynomial p A B
    let w := initialColumn p T A r
    initialColumn p T A ((p : ℤ) - r) =
      scale (-((-A) ^ (-r))) (w.2, (-A) ^ p * w.1) := by
  dsimp only
  let T := digitPolynomial p A B
  let c := -A
  have hc : c ≠ 0 := neg_ne_zero.mpr hA
  rw [initialColumn_eq_weighted, initialColumn_eq_weighted]
  apply Prod.ext
  · change weightedIntCoeff T A ((p : ℤ) - r) =
      -(c ^ (-r)) * weightedIntCoeff T A ((p : ℤ) + r)
    rw [show (p : ℤ) - r = 2 * p - ((p : ℤ) + r) by omega,
      weighted_int_reciprocity p hp A B hA,
      show (p : ℤ) - ((p : ℤ) + r) = -r by omega]
  · change weightedIntCoeff T A ((p : ℤ) + ((p : ℤ) - r)) =
      -(c ^ (-r)) * (c ^ p * weightedIntCoeff T A r)
    rw [show (p : ℤ) + ((p : ℤ) - r) = 2 * p - r by omega,
      weighted_int_reciprocity p hp A B hA]
    change -(c ^ ((p : ℤ) - r)) * weightedIntCoeff T A r = _
    rw [show (p : ℤ) - r = -r + (p : ℤ) by omega, zpow_add₀ hc, zpow_natCast]
    ring

theorem initial_state_projective_reversal {p : ℕ} [Fact p.Prime] [CharP F p] [Finite F]
    (hp : Odd p) (A B : F) (hA : A ≠ 0) (r : ℤ) :
    let σ := (frobeniusEquiv F p).symm
    let T := digitPolynomial p A B
    let w := fun i => (σ (initialColumn p T A i).1, σ (initialColumn p T A i).2)
    state (w ((p : ℤ) - r)) = step (RingEquiv.refl F) (0, -A) (1, 0) (state (w r)) := by
  dsimp only
  let σ := (frobeniusEquiv F p).symm
  let T := digitPolynomial p A B
  let w := fun i => (σ (initialColumn p T A i).1, σ (initialColumn p T A i).2)
  let c := -A
  let k := -(c ^ (-r))
  have hk : k ≠ 0 := neg_ne_zero.mpr (zpow_ne_zero _ (neg_ne_zero.mpr hA))
  have hc : σ (c ^ p) = c := by
    change (frobeniusEquiv F p).symm (c ^ p) = c
    rw [← frobeniusEquiv_def, RingEquiv.symm_apply_apply]
  have he : w ((p : ℤ) - r) = scale (σ k) ((w r).2, c * (w r).1) := by
    have e := initial_column_reversal p hp A B hA r
    dsimp only at e
    simp only [w, T, e, scale, map_mul, hc, k, c]
  change state (w ((p : ℤ) - r)) = _
  rw [he, state_scale _ _ (fun h => hk (σ.injective (h.trans (map_zero σ).symm))),
    step_state]
  simp [transport, columnMap, w, c, mul_comm]
  rfl

theorem reversal_step (c : F) (hc : c ≠ 0) (x : ProjectiveLine F) :
    step (RingEquiv.refl F) (0, c) (1, 0) (some x) =
      some (projectivePermutation (reversalUnit c hc) x) := by
  have hd : det (0, c) (1, 0) ≠ 0 := by simpa [det] using hc
  have e := semilinear_step (RingEquiv.refl F) (0, c) (1, 0) hd x
  have hM : matrixOfColumns (0, c) (1, 0) hd = reversalUnit c hc :=
    Matrix.GeneralLinearGroup.ext (by intro i j; rfl)
  rw [hM, postTwistedMatrix_action, show RingEquiv.refl F = 1 from rfl, map_one, one_mul] at e
  exact e.symm

theorem first_section_trapped_point {p r : ℕ} [Fact p.Prime] [CharP F p] [Finite F]
    (hr₀ : 0 < r) (hr : r < p) {T : F[X]} (hd : T.natDegree + 2 ≤ 2 * p)
    {h : F⟦X⟧} (hfix : h = (T : F⟦X⟧) * h ^ p) (A : F)
    (hf : zeroFree (cartier (frobeniusEquiv F p) p r (distinguishedNumerator A * h))) :
    let σ := (frobeniusEquiv F p).symm
    let w := initialColumn p T A r
    ∃ x : F, state (σ w.1, σ w.2) = some (some x) ∧ some (some x) ∈ trappedStates h := by
  dsimp only
  let σ := (frobeniusEquiv F p).symm
  let w := initialColumn p T A r
  let v := (σ w.1, σ w.2)
  have ht : state v ∈ trappedStates h := by
    rw [state_mem_trapped_iff, ← cartier_first_section hr hr₀ hd hfix A]
    exact hf
  obtain ⟨hz, hi⟩ := trapped_excludes_zero_and_infinity h
  change ∃ x : F, state v = some (some x) ∧ _
  cases e : state v with
  | none => exact (hz (e ▸ ht)).elim
  | some x =>
    cases x with
    | none => exact (hi (e ▸ ht)).elim
    | some x => exact ⟨x, rfl, e ▸ ht⟩

theorem initial_point_reversal {p : ℕ} [Fact p.Prime] [CharP F p] [Finite F]
    (hp : Odd p) (A B : F) (hA : A ≠ 0) (r : ℤ) (x : ProjectiveLine F) :
    let σ := (frobeniusEquiv F p).symm
    let T := digitPolynomial p A B
    let w := fun i => (σ (initialColumn p T A i).1, σ (initialColumn p T A i).2)
    state (w r) = some x → state (w ((p : ℤ) - r)) =
      some (projectivePermutation (reversalUnit (-A) (neg_ne_zero.mpr hA)) x) := by
  dsimp only
  intro hx
  rw [initial_state_projective_reversal hp A B hA, hx, reversal_step]

end
end Littlewood
