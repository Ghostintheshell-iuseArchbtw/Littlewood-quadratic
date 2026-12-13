import Littlewood.ProjectiveStabilizer

namespace Littlewood

noncomputable section
open scoped Classical Matrix

variable {F K : Type*} [Field F] [Field K]

def projectivePointMap (f : F →+* K) (x : ProjectiveLine F) : ProjectiveLine K := x.map f

theorem projectivePointMap_injective (f : F →+* K) :
    Function.Injective (projectivePointMap f) := by
  intro x y h
  cases x <;> cases y
  · rfl
  · exact Option.noConfusion h
  · exact Option.noConfusion h
  · exact congrArg some (f.injective (Option.some.inj h))

theorem state_map_field (f : F →+* K) (v : F × F) :
    state (f v.1, f v.2) = (state v).map (projectivePointMap f) := by
  have h (a : F) : f a = 0 ↔ a = 0 := by
    rw [← map_zero f, f.injective.eq_iff]
  by_cases h₁ : v.1 = 0 <;> by_cases h₂ : v.2 = 0 <;>
    simp [state, h, h₁, h₂, projectivePointMap, map_div₀]

theorem lineVector_map_field (f : F →+* K) (x : ProjectiveLine F) (i : Fin 2) :
    lineVector (projectivePointMap f x) i = f (lineVector x i) := by
  cases x <;> fin_cases i <;> simp [projectivePointMap]

theorem projectiveMap_map_field (f : F →+* K) (M : Matrix.GeneralLinearGroup (Fin 2) F)
    (x : ProjectiveLine F) :
    projectiveMap (Matrix.GeneralLinearGroup.map f M) (projectivePointMap f x) =
      projectivePointMap f (projectiveMap M x) := by
  apply Option.some.inj
  rw [state_projectiveMap]
  have e : pairOfVec ((↑(Matrix.GeneralLinearGroup.map f M) : Matrix (Fin 2) (Fin 2) K) *ᵥ
      lineVector (projectivePointMap f x)) =
      (f (pairOfVec ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ lineVector x)).1,
        f (pairOfVec ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ lineVector x)).2) := by
    rw [pairOfVec_mulVec (↑(Matrix.GeneralLinearGroup.map f M) : Matrix (Fin 2) (Fin 2) K) _,
      pairOfVec_mulVec (↑M : Matrix (Fin 2) (Fin 2) F) _]
    simp only [columnMap, pairOfVec, Matrix.GeneralLinearGroup.map_apply,
      lineVector_map_field, map_add, map_mul]
  rw [e, state_map_field, ← state_projectiveMap]
  rfl

/-- Transfer the common second fixed point conclusion back through a field
embedding. Only the image of the finite matrix subgroup is used as the acting
projective group over the algebraically closed field. -/
theorem finite_matrix_subgroup_common_second_fixed_point
    (f : F →+* K) [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p] (h₂ : (2 : K) ≠ 0)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) F)) [Finite H]
    {o s : ProjectiveLine F} {U : H}
    (hmove : ∃ g : H, projectiveMap (g : Matrix.GeneralLinearGroup (Fin 2) F) o ≠ o)
    (hseparate : ∀ g : H, projectiveMap (g : Matrix.GeneralLinearGroup (Fin 2) F) o ≠ s)
    (hU₁ : projectivePermutation (U : Matrix.GeneralLinearGroup (Fin 2) F) ≠ 1)
    (hUo : projectiveMap (U : Matrix.GeneralLinearGroup (Fin 2) F) o = o)
    (hUs : projectiveMap (U : Matrix.GeneralLinearGroup (Fin 2) F) s = s)
    {g : H} (hg : projectivePermutation (g : Matrix.GeneralLinearGroup (Fin 2) F) ≠ 1)
    (hgo : projectiveMap (g : Matrix.GeneralLinearGroup (Fin 2) F) o = o)
    {t : ProjectiveLine F} (ht : t ≠ o)
    (hgt : projectiveMap (g : Matrix.GeneralLinearGroup (Fin 2) F) t = t) :
    t = s := by
  let m : H →* Equiv.Perm (ProjectiveLine K) :=
    projectivePermutation.comp ((Matrix.GeneralLinearGroup.map f).comp H.subtype)
  let G := m.range
  let j : H → G := fun A => ⟨m A, ⟨A, rfl⟩⟩
  have hj : Function.Surjective j := by
    intro g
    obtain ⟨A, hA⟩ := g.property
    exact ⟨A, Subtype.ext hA⟩
  letI : Finite G := Finite.of_surjective j hj
  letI : Fintype G := Fintype.ofFinite G
  have hG : G ≤ projectiveLinearGroup K := by
    intro g hg
    obtain ⟨A, rfl⟩ := hg
    exact ⟨Matrix.GeneralLinearGroup.map f (A : Matrix.GeneralLinearGroup (Fin 2) F), rfl⟩
  have act (A : H) (x : ProjectiveLine F) :
      j A • projectivePointMap f x =
        projectivePointMap f (projectiveMap (A : Matrix.GeneralLinearGroup (Fin 2) F) x) :=
    projectiveMap_map_field f _ _
  have nonid (A : H) (h : projectivePermutation (A : Matrix.GeneralLinearGroup (Fin 2) F) ≠ 1) :
      j A ≠ 1 := by
    intro e
    apply h
    apply Equiv.ext
    intro x
    apply projectivePointMap_injective f
    change projectivePointMap f (projectiveMap (A : Matrix.GeneralLinearGroup (Fin 2) F) x) =
      projectivePointMap f x
    rw [← act, e, one_smul]
  apply projectivePointMap_injective f
  apply projective_common_second_fixed_point hG h₂
      (o := projectivePointMap f o) (U := j U) (g := j g)
  · obtain ⟨A, hA⟩ := hmove
    exact ⟨j A, by rw [act]; exact (projectivePointMap_injective f).ne hA⟩
  · rintro ⟨A, hA⟩
    obtain ⟨B, rfl⟩ := hj A
    change j B • projectivePointMap f o = projectivePointMap f s at hA
    rw [act] at hA
    exact hseparate B ((projectivePointMap_injective f) hA)
  · exact nonid U hU₁
  · rw [act, hUo]
  · rw [act, hUs]
  · exact nonid g hg
  · rw [act, hgo]
  · exact (projectivePointMap_injective f).ne ht
  · rw [act, hgt]

/-- The common point already belongs to the base field when each pair of
fixed points is defined there. The geometric incidence count is applied over
the algebraic closure. -/
theorem base_field_common_second_fixed_point
    {p : ℕ} [Fact p.Prime] [CharP F p] (h₂ : (2 : F) ≠ 0)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) F)) [Finite H]
    {o s : ProjectiveLine F} {U : H}
    (hmove : ∃ g : H, projectiveMap (g : Matrix.GeneralLinearGroup (Fin 2) F) o ≠ o)
    (hseparate : ∀ g : H, projectiveMap (g : Matrix.GeneralLinearGroup (Fin 2) F) o ≠ s)
    (hU₁ : projectivePermutation (U : Matrix.GeneralLinearGroup (Fin 2) F) ≠ 1)
    (hUo : projectiveMap (U : Matrix.GeneralLinearGroup (Fin 2) F) o = o)
    (hUs : projectiveMap (U : Matrix.GeneralLinearGroup (Fin 2) F) s = s)
    {g : H} (hg : projectivePermutation (g : Matrix.GeneralLinearGroup (Fin 2) F) ≠ 1)
    (hgo : projectiveMap (g : Matrix.GeneralLinearGroup (Fin 2) F) o = o)
    {t : ProjectiveLine F} (ht : t ≠ o)
    (hgt : projectiveMap (g : Matrix.GeneralLinearGroup (Fin 2) F) t = t) :
    t = s := by
  let f := algebraMap F (AlgebraicClosure F)
  have h₂' : (2 : AlgebraicClosure F) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using f.injective.ne h₂
  exact finite_matrix_subgroup_common_second_fixed_point (p := p) f h₂' H
    hmove hseparate hU₁ hUo hUs hg hgo ht hgt

end
end Littlewood
