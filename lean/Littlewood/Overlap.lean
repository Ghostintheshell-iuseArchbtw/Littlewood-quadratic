import Littlewood.DigitReversal

namespace Littlewood

noncomputable section

open scoped Matrix

variable {F : Type*} [Field F]

/-- Coordinates in the basis given by the preceding digit's two columns. -/
theorem overlap_coordinates (u v w : F × F) (h : det u v ≠ 0) :
    columnMap u v (det w v / det u v, det u w / det u v) = w := by
  apply Prod.ext
  · simp only [columnMap]
    field_simp [h]
    simp only [det]
    ring
  · simp only [columnMap]
    field_simp [h]
    simp only [det]
    ring

theorem overlap_second_ne_zero (u v w : F × F) (h : det u v ≠ 0) (k : det w u ≠ 0) :
    det u w / det u v ≠ 0 := by
  apply div_ne_zero _ h
  intro e
  apply k
  have he : det w u = -(det u w) := by unfold det; ring
  simp [he, e]

theorem overlap_initial_coordinates (u v w : F × F) (h : det u v ≠ 0) (A : F) :
    columnMap u v (det w v / det u v, det u w / det u v + A) =
      (w.1 + A * v.1, w.2 + A * v.2) := by
  have h₁ := congrArg Prod.fst (overlap_coordinates u v w h)
  have h₂ := congrArg Prod.snd (overlap_coordinates u v w h)
  apply Prod.ext
  · simp only [columnMap] at h₁ ⊢
    linear_combination h₁
  · simp only [columnMap] at h₂ ⊢
    linear_combination h₂

theorem overlap_matrix (u v w : F × F) (h : det u v ≠ 0) (k : det w u ≠ 0) :
    let a := det w v / det u v
    let b := det u w / det u v
    let B := matrixOfColumns (a, b) (1, 0) (by
      simpa only [det, mul_zero, mul_one, zero_sub, neg_ne_zero] using
        (show b ≠ 0 from overlap_second_ne_zero u v w h k))
    (matrixOfColumns u v h)⁻¹ * matrixOfColumns w u k = B := by
  dsimp only
  apply inv_mul_eq_iff_eq_mul.mpr
  have h₁ := congrArg Prod.fst (overlap_coordinates u v w h)
  have h₂ := congrArg Prod.snd (overlap_coordinates u v w h)
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · symm
    simpa [matrixOfColumns, Matrix.mul_fin_two, columnMap, mul_comm] using h₁
  · simp [matrixOfColumns]
  · symm
    simpa [matrixOfColumns, Matrix.mul_fin_two, columnMap, mul_comm] using h₂
  · simp [matrixOfColumns]

theorem state_of_semilinear_preimage (σ : F ≃+* F) (u v w : F × F) (h : det u v ≠ 0)
    (x : ProjectiveLine F) (hx : state (transport σ u v w) = some x) :
    state w = some ((semilinearPermutation F (postTwistedMatrix σ (matrixOfColumns u v h)))⁻¹ x) := by
  rw [← step_state] at hx
  cases hw : state w with
  | none =>
    rw [hw] at hx
    simp [step, representative, transport, columnMap, state] at hx
  | some y =>
    rw [hw, ← semilinear_step σ u v h] at hx
    congr 1
    exact (Equiv.eq_symm_apply _).mpr (Option.some.inj hx)

theorem overlap_reversal_matrix (u v w : F × F) (h : det u v ≠ 0) (k : det w u ≠ 0)
    (c : F) (hc : c ≠ 0) :
    let a := det w v / det u v
    let b := det u w / det u v
    let U := ((matrixOfColumns u v h)⁻¹ * matrixOfColumns w u k) * reversalUnit c hc
    (U : Matrix (Fin 2) (Fin 2) F) = !![c, a; 0, b] := by
  dsimp only
  rw [overlap_matrix u v w h k, Matrix.GeneralLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixOfColumns, reversalUnit, reversalMatrix]

theorem upper_triangular_projective_fixed_points (U : Matrix.GeneralLinearGroup (Fin 2) F)
    (a b c : F) (hU : (U : Matrix (Fin 2) (Fin 2) F) = !![c, a; 0, b])
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    projectivePermutation U ≠ 1 ∧ projectiveMap U (some 0) = some 0 ∧
      projectiveMap U (some ((b - c) / a)) = some ((b - c) / a) := by
  have hn : projectiveMap U none = some (b / a) := by
    apply Option.some.inj
    rw [state_projectiveMap, hU, pairOfVec_mulVec]
    change state (columnMap (c, 0) (a, b) (0, 1)) = _
    simp [columnMap, state, ha]
  refine ⟨?_, ?_, ?_⟩
  · intro e
    have e' : projectiveMap U none = none := congrArg (fun g : Equiv.Perm (ProjectiveLine F) => g none) e
    rw [hn] at e'
    cases e'
  · apply Option.some.inj
    rw [state_projectiveMap, hU, pairOfVec_mulVec]
    change state (columnMap (c, 0) (a, b) (1, 0)) = _
    simp [columnMap, state, hc]
  · let s := (b - c) / a
    have he : c + s * a = b := by
      dsimp [s]
      rw [div_mul_cancel₀ _ ha]
      ring
    apply Option.some.inj
    rw [state_projectiveMap, hU, pairOfVec_mulVec]
    change state (columnMap (c, 0) (a, b) (1, s)) = some (some s)
    simp [columnMap, state, he, hb]

end
end Littlewood
