import Littlewood.ProjectiveGroup

namespace Littlewood

noncomputable section
open scoped Classical Matrix

variable {F : Type*} [Field F]

/-- A projectivity that takes the specified point to infinity. -/
def chartToInfinity (o : ProjectiveLine F) : Equiv.Perm (ProjectiveLine F) :=
  match o with
  | none => 1
  | some x => projectivePermutation
      (Matrix.GeneralLinearGroup.mkOfDetNeZero !![-x, 1; 1, 0] (by
        simp [Matrix.det_fin_two]))

theorem chartToInfinity_mem (o : ProjectiveLine F) : chartToInfinity o ∈ projectiveLinearGroup F := by
  cases o with
  | none => exact (projectiveLinearGroup F).one_mem
  | some x => exact ⟨_, rfl⟩

@[simp] theorem chartToInfinity_apply (o : ProjectiveLine F) : chartToInfinity o o = none := by
  cases o with
  | none => rfl
  | some x =>
    have hM : (!![-x, 1; 1, 0] : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := by
      simp [Matrix.det_fin_two]
    let M := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-x, 1; 1, 0] hM
    change projectiveMap M (some x) = none
    have e : pairOfVec ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ lineVector (some x)) = (0, 1) := by
      rw [pairOfVec_mulVec]
      change (1 * -x + x * 1, (1 : F) * 1 + x * 0) = (0, 1)
      simp
    simp only [projectiveMap, e]
    simp [state]

def affineSlope (g : Equiv.Perm (ProjectiveLine F)) : F :=
  (g (some 1)).getD 0 - (g (some 0)).getD 0

def affineOffset (g : Equiv.Perm (ProjectiveLine F)) : F := (g (some 0)).getD 0

theorem projectiveMap_affine_of_fixed_infinity (M : Matrix.GeneralLinearGroup (Fin 2) F)
    (h : projectiveMap M none = none) :
    ∃ a b : F, a ≠ 0 ∧ ∀ x : F, projectiveMap M (some x) = some (a * x + b) := by
  have hb := (projectiveMap_fixed_none_iff M).mp h
  have hdet := M.det_ne_zero
  rw [Matrix.det_fin_two, hb, zero_mul, sub_zero] at hdet
  obtain ⟨ha, hd⟩ := mul_ne_zero_iff.mp hdet
  refine ⟨M 1 1 / M 0 0, M 1 0 / M 0 0, div_ne_zero hd ha, ?_⟩
  intro x
  have e : pairOfVec ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ lineVector (some x)) =
      (M 0 0, M 1 0 + x * M 1 1) := by simp [lineVector, representative, columnMap, hb]
  simp only [projectiveMap, e, state, ha, if_false, Option.join_some, Option.some.injEq]
  field_simp
  ring

theorem affine_form_of_fixed_infinity (g : Equiv.Perm (ProjectiveLine F))
    (hg : g ∈ projectiveLinearGroup F) (h : g none = none) :
    affineSlope g ≠ 0 ∧ ∀ x : F, g (some x) = some (affineSlope g * x + affineOffset g) := by
  obtain ⟨M, rfl⟩ := hg
  obtain ⟨a, b, ha, he⟩ := projectiveMap_affine_of_fixed_infinity M h
  have h₀ : projectivePermutation M (some 0) = some b := by
    simpa only [projectivePermutation_apply, mul_zero, zero_add] using he 0
  have h₁ : projectivePermutation M (some 1) = some (a + b) := by
    simpa only [projectivePermutation_apply, mul_one] using he 1
  have eSlope : affineSlope (projectivePermutation M) = a := by
    simp [affineSlope, h₀, h₁]
  have eOffset : affineOffset (projectivePermutation M) = b := by simp [affineOffset, h₀]
  rw [eSlope, eOffset]
  exact ⟨ha, he⟩

theorem affineSlope_mul (f g : Equiv.Perm (ProjectiveLine F))
    (hf : f ∈ projectiveLinearGroup F) (hg : g ∈ projectiveLinearGroup F)
    (hfi : f none = none) (hgi : g none = none) :
    affineSlope (f * g) = affineSlope f * affineSlope g := by
  have e₀ : (f * g) (some 0) = some (affineSlope f * affineOffset g + affineOffset f) := by
    change f (g (some 0)) = _
    rw [(affine_form_of_fixed_infinity g hg hgi).2, mul_zero, zero_add,
      (affine_form_of_fixed_infinity f hf hfi).2]
  have e₁ : (f * g) (some 1) =
      some (affineSlope f * (affineSlope g + affineOffset g) + affineOffset f) := by
    change f (g (some 1)) = _
    rw [(affine_form_of_fixed_infinity g hg hgi).2, mul_one,
      (affine_form_of_fixed_infinity f hf hfi).2]
  simp only [affineSlope, e₀, e₁, Option.getD_some]
  ring

variable {G : Subgroup (Equiv.Perm (ProjectiveLine F))}

def chartConjugate (o : ProjectiveLine F) (g : Equiv.Perm (ProjectiveLine F)) :
    Equiv.Perm (ProjectiveLine F) :=
  (MulAut.conj (chartToInfinity o)) g

theorem chartConjugate_mem (o : ProjectiveLine F) {g : Equiv.Perm (ProjectiveLine F)}
    (hg : g ∈ projectiveLinearGroup F) : chartConjugate o g ∈ projectiveLinearGroup F := by
  unfold chartConjugate
  rw [MulAut.conj_apply]
  exact (projectiveLinearGroup F).mul_mem ((projectiveLinearGroup F).mul_mem (chartToInfinity_mem o) hg)
    ((projectiveLinearGroup F).inv_mem (chartToInfinity_mem o))

theorem chartConjugate_apply_chart (o : ProjectiveLine F)
    (g : Equiv.Perm (ProjectiveLine F)) (x : ProjectiveLine F) :
    chartConjugate o g (chartToInfinity o x) = chartToInfinity o (g x) := by
  rw [chartConjugate, MulAut.conj_apply]
  simp

theorem chartConjugate_fixes_infty (o : ProjectiveLine F) (g : MulAction.stabilizer G o) :
    chartConjugate o ((g : G) : Equiv.Perm (ProjectiveLine F)) none = none := by
  have hg : ((g : G) : Equiv.Perm (ProjectiveLine F)) o = o := g.property
  rw [← chartToInfinity_apply o, chartConjugate_apply_chart, hg]

def affineSlopeHom {H : Type*} [Group H] (f : H →* Equiv.Perm (ProjectiveLine F))
    (hlin : ∀ g, f g ∈ projectiveLinearGroup F) (hfix : ∀ g, f g none = none) : H →* F where
  toFun g := affineSlope (f g)
  map_one' := by rw [map_one]; simp [affineSlope]
  map_mul' g k := by rw [map_mul, affineSlope_mul _ _ (hlin g) (hlin k) (hfix g) (hfix k)]

def pointChartHom (o : ProjectiveLine F) :
    MulAction.stabilizer G o →* Equiv.Perm (ProjectiveLine F) :=
  (MulAut.conj (chartToInfinity o)).toMonoidHom.comp
    (G.subtype.comp (MulAction.stabilizer G o).subtype)

theorem pointChartHom_apply (o : ProjectiveLine F) (g : MulAction.stabilizer G o) :
    pointChartHom o g = chartConjugate o ((g : G) : Equiv.Perm (ProjectiveLine F)) := rfl

/-- Multiplicative affine slope in coordinates sending the fixed point to
infinity. Its kernel consists of translations in this chart. -/
def pointMultiplier (hG : G ≤ projectiveLinearGroup F) (o : ProjectiveLine F) :
    MulAction.stabilizer G o →* F :=
  affineSlopeHom (pointChartHom o)
    (fun g => chartConjugate_mem o (hG (g : G).property))
    (chartConjugate_fixes_infty o)

theorem chartConjugate_affine_form (hG : G ≤ projectiveLinearGroup F) (o : ProjectiveLine F)
    (g : MulAction.stabilizer G o) (x : F) :
    chartConjugate o ((g : G) : Equiv.Perm (ProjectiveLine F)) (some x) =
      some (pointMultiplier hG o g * x + affineOffset (chartConjugate o ((g : G) : Equiv.Perm _))) :=
  (affine_form_of_fixed_infinity _ (chartConjugate_mem o (hG (g : G).property))
    (chartConjugate_fixes_infty o g)).2 x

end
end Littlewood
