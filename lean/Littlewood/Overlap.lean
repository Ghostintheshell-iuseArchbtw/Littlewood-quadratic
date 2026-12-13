import Littlewood.SemilinearProjective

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

end
end Littlewood
