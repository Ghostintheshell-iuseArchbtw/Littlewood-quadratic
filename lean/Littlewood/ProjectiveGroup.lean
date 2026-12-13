import Littlewood.Projective
import Mathlib

namespace Littlewood

open scoped Matrix

noncomputable section
open scoped Classical

variable {F : Type*} [Field F]

/-- A point of the projective line. Finite points have a slope, and infinity is
the class of the nonzero vector with first coordinate zero. -/
abbrev ProjectiveLine (F : Type*) := Option F

def pairOfVec (v : Fin 2 → F) : F × F := (v 0, v 1)

def vecOfPair (v : F × F) : Fin 2 → F := ![v.1, v.2]

omit [Field F] in
@[simp] theorem pairOfVec_vecOfPair (v : F × F) : pairOfVec (vecOfPair v) = v := by
  cases v
  rfl

omit [Field F] in
@[simp] theorem vecOfPair_pairOfVec (v : Fin 2 → F) : vecOfPair (pairOfVec v) = v := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem pairOfVec_zero : pairOfVec (0 : Fin 2 → F) = 0 := rfl

@[simp] theorem vecOfPair_zero : vecOfPair (0 : F × F) = 0 := by
  rw [← pairOfVec_zero, vecOfPair_pairOfVec]

omit [Field F] in
theorem pairOfVec_injective : Function.Injective (pairOfVec (F := F)) :=
  Function.LeftInverse.injective vecOfPair_pairOfVec

omit [Field F] in
theorem vecOfPair_injective : Function.Injective (vecOfPair (F := F)) :=
  Function.LeftInverse.injective pairOfVec_vecOfPair

@[simp] theorem pairOfVec_mulVec (M : Matrix (Fin 2) (Fin 2) F) (v : Fin 2 → F) :
    pairOfVec (M *ᵥ v) = columnMap (M 0 0, M 1 0) (M 0 1, M 1 1) (pairOfVec v) := by
  simp only [pairOfVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, columnMap,
    mul_comm (M 0 0), mul_comm (M 0 1), mul_comm (M 1 0), mul_comm (M 1 1)]

theorem state_mulVec_eq_step (M : Matrix (Fin 2) (Fin 2) F) (v : Fin 2 → F) :
    state (pairOfVec (M *ᵥ v)) =
      step (RingEquiv.refl F) (M 0 0, M 1 0) (M 0 1, M 1 1) (state (pairOfVec v)) := by
  rw [step_state, pairOfVec_mulVec]
  rfl

def lineVector (x : ProjectiveLine F) : Fin 2 → F :=
  vecOfPair (representative (some x))

@[simp] theorem lineVector_none : lineVector (none : ProjectiveLine F) = ![0, 1] := rfl

@[simp] theorem lineVector_some (x : F) : lineVector (some x) = ![1, x] := rfl

@[simp] theorem state_lineVector (x : ProjectiveLine F) :
    state (pairOfVec (lineVector x)) = some x := by
  simp [lineVector, state_representative]

theorem lineVector_ne_zero (x : ProjectiveLine F) : lineVector x ≠ 0 := by
  intro h
  have e := state_lineVector x
  rw [h, pairOfVec_zero, (state_eq_none_iff (0 : F × F)).2 rfl] at e
  exact Option.noConfusion e

theorem unitMatrix_mulVec_ne_zero (M : Matrix.GeneralLinearGroup (Fin 2) F) {v : Fin 2 → F} (hv : v ≠ 0) :
    (M : Matrix (Fin 2) (Fin 2) F) *ᵥ v ≠ 0 := by
  intro e
  apply hv
  have h := congrArg (fun w => (↑M⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ w) e
  change (↑M⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ v) =
    (↑M⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ 0 at h
  rwa [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul,
    inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec] at h

def projectiveMap (M : Matrix.GeneralLinearGroup (Fin 2) F) (x : ProjectiveLine F) : ProjectiveLine F :=
  (state (pairOfVec ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ lineVector x))).join

theorem state_projectiveMap (M : Matrix.GeneralLinearGroup (Fin 2) F) (x : ProjectiveLine F) :
    some (projectiveMap M x) = state (pairOfVec ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ lineVector x)) := by
  let w := (M : Matrix (Fin 2) (Fin 2) F) *ᵥ lineVector x
  have hw : state (pairOfVec w) ≠ none := by
    rw [ne_eq, state_eq_none_iff, ← pairOfVec_zero, pairOfVec_injective.eq_iff]
    exact unitMatrix_mulVec_ne_zero M (lineVector_ne_zero x)
  change some (Option.join (state (pairOfVec w))) = state (pairOfVec w)
  cases he : state (pairOfVec w) with
  | none => exact (hw he).elim
  | some s => rfl

@[simp] theorem projectiveMap_one (x : ProjectiveLine F) :
    projectiveMap 1 x = x := by
  simp [projectiveMap, state_lineVector]

theorem projectiveMap_mul (M N : Matrix.GeneralLinearGroup (Fin 2) F) (x : ProjectiveLine F) :
    projectiveMap (M * N) x = projectiveMap M (projectiveMap N x) := by
  apply Option.some.inj
  rw [state_projectiveMap, state_projectiveMap, Matrix.GeneralLinearGroup.coe_mul,
    ← Matrix.mulVec_mulVec,
    state_mulVec_eq_step (↑M) ((↑N : Matrix (Fin 2) (Fin 2) F) *ᵥ lineVector x),
    state_mulVec_eq_step (↑M) (lineVector (projectiveMap N x)), state_lineVector,
    state_projectiveMap]

/-- The action on points realizes projective matrices as permutations. Its
image is a faithful model of the projective linear group. -/
def projectivePermutation : Matrix.GeneralLinearGroup (Fin 2) F →* Equiv.Perm (ProjectiveLine F) where
  toFun M :=
    { toFun := projectiveMap M
      invFun := projectiveMap M⁻¹
      left_inv x := by rw [← projectiveMap_mul, inv_mul_cancel, projectiveMap_one]
      right_inv x := by rw [← projectiveMap_mul, mul_inv_cancel, projectiveMap_one] }
  map_one' := Equiv.ext projectiveMap_one
  map_mul' M N := Equiv.ext (projectiveMap_mul M N)

@[simp] theorem projectivePermutation_apply (M : Matrix.GeneralLinearGroup (Fin 2) F) (x : ProjectiveLine F) :
    projectivePermutation M x = projectiveMap M x := rfl

def projectiveLinearGroup (F : Type*) [Field F] : Subgroup (Equiv.Perm (ProjectiveLine F)) :=
  (projectivePermutation (F := F)).range

theorem projectiveMap_congr_scale (M N : Matrix.GeneralLinearGroup (Fin 2) F) (c : F) (hc : c ≠ 0)
    (h : (M : Matrix (Fin 2) (Fin 2) F) = c • (N : Matrix (Fin 2) (Fin 2) F)) :
    projectiveMap M = projectiveMap N := by
  funext x
  unfold projectiveMap
  rw [h, Matrix.smul_mulVec]
  change (state (scale c (pairOfVec ((N : Matrix (Fin 2) (Fin 2) F) *ᵥ lineVector x)))).join = _
  rw [state_scale _ _ hc]

theorem projectiveMap_fixed_none_iff (M : Matrix.GeneralLinearGroup (Fin 2) F) :
    projectiveMap M none = none ↔ M 0 1 = 0 := by
  have h := unitMatrix_mulVec_ne_zero M (lineVector_ne_zero none)
  have e : pairOfVec ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ lineVector none) = (M 0 1, M 1 1) := by
    simp [lineVector, representative, columnMap]
  have h' : (M 0 1, M 1 1) ≠ (0, 0) := by
    intro he
    apply h
    apply pairOfVec_injective
    simpa only [e, pairOfVec_zero] using he
  rw [← Option.some.injEq, state_projectiveMap, e]
  by_cases h₁ : M 0 1 = 0
  · have h₂ : M 1 1 ≠ 0 := by intro e; exact h' (by simp [h₁, e])
    simp [state, h₁, h₂]
  · simp [state, h₁]

theorem projectiveMap_fixed_some_iff (M : Matrix.GeneralLinearGroup (Fin 2) F) (x : F) :
    projectiveMap M (some x) = some x ↔
      M 0 1 * x ^ 2 + (M 0 0 - M 1 1) * x - M 1 0 = 0 := by
  have hn := unitMatrix_mulVec_ne_zero M (lineVector_ne_zero (some x))
  have hvec : pairOfVec ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ lineVector (some x)) =
      (M 0 0 + x * M 0 1, M 1 0 + x * M 1 1) := by
    simp [lineVector, columnMap, representative]
  rw [← Option.some.injEq, state_projectiveMap, hvec]
  set a := M 0 0 + x * M 0 1 with ea
  set b := M 1 0 + x * M 1 1 with eb
  have key : M 0 1 * x ^ 2 + (M 0 0 - M 1 1) * x - M 1 0 = a * x - b := by
    rw [ea, eb]
    ring
  rw [key, sub_eq_zero]
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro h
      exact hn (pairOfVec_injective (by rw [hvec, ha, h, pairOfVec_zero]; rfl))
    simp [state, ha, hb, Ne.symm hb]
  · simp only [state, ha, if_false, Option.some.injEq]
    rw [div_eq_iff ha, mul_comm a x]
    exact eq_comm

end
end Littlewood
