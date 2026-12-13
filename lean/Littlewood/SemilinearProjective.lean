import Littlewood.ProjectiveBaseChange

namespace Littlewood

noncomputable section
open scoped Classical Matrix Pointwise

variable {F : Type*} [Field F]

/-- Entrywise field automorphisms act by group automorphisms on the matrix group. -/
def fieldAutOnMatrices (F : Type*) [Field F] :
    (F ≃+* F) →* MulAut (Matrix.GeneralLinearGroup (Fin 2) F) where
  toFun σ :=
    { toFun := Matrix.GeneralLinearGroup.map σ.toRingHom
      invFun := Matrix.GeneralLinearGroup.map σ.symm.toRingHom
      left_inv M := Matrix.GeneralLinearGroup.ext (by
        intro i j
        simp only [Matrix.GeneralLinearGroup.map_apply]
        exact σ.symm_apply_apply _)
      right_inv M := Matrix.GeneralLinearGroup.ext (by
        intro i j
        simp only [Matrix.GeneralLinearGroup.map_apply]
        exact σ.apply_symm_apply _)
      map_mul' := map_mul (Matrix.GeneralLinearGroup.map σ.toRingHom) }
  map_one' := by
    apply MulEquiv.ext
    intro M
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    rfl
  map_mul' σ τ := by
    apply MulEquiv.ext
    intro M
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    rfl

/-- Keep the matrix representative and the automorphism in the semilinear
group. The action on slopes factors through scalar multiples of the matrix. -/
abbrev SemilinearMatrices (F : Type*) [Field F] :=
  SemidirectProduct (Matrix.GeneralLinearGroup (Fin 2) F) (F ≃+* F) (fieldAutOnMatrices F)

def pointAut : (F ≃+* F) →* Equiv.Perm (ProjectiveLine F) where
  toFun σ :=
    { toFun := projectivePointMap σ.toRingHom
      invFun := projectivePointMap σ.symm.toRingHom
      left_inv x := by cases x <;> simp [projectivePointMap]
      right_inv x := by cases x <;> simp [projectivePointMap] }
  map_one' := by
    apply Equiv.ext
    intro x
    cases x <;> rfl
  map_mul' σ τ := by
    apply Equiv.ext
    intro x
    cases x <;> rfl

theorem pointAut_mul_projectivePermutation (σ : F ≃+* F)
    (M : Matrix.GeneralLinearGroup (Fin 2) F) :
    pointAut σ * projectivePermutation M =
      projectivePermutation ((fieldAutOnMatrices F σ) M) * pointAut σ := by
  apply Equiv.ext
  intro x
  exact (projectiveMap_map_field σ.toRingHom M x).symm

/-- On points, apply the field automorphism first, and the matrix second. -/
def semilinearPermutation (F : Type*) [Field F] :
    SemilinearMatrices F →* Equiv.Perm (ProjectiveLine F) where
  toFun g := projectivePermutation g.left * pointAut g.right
  map_one' := by simp
  map_mul' g k := by
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul, map_mul]
    have e := pointAut_mul_projectivePermutation g.right k.left
    calc
      _ = projectivePermutation g.left *
          ((projectivePermutation ((fieldAutOnMatrices F g.right) k.left) * pointAut g.right) *
            pointAut k.right) := by simp only [mul_assoc]
      _ = _ := by rw [← e]; simp only [mul_assoc]

theorem semilinear_inl (M : Matrix.GeneralLinearGroup (Fin 2) F) :
    semilinearPermutation F (SemidirectProduct.inl M) = projectivePermutation M := by
  show projectivePermutation M * pointAut (1 : F ≃+* F) = projectivePermutation M
  rw [map_one, mul_one]

instance [Finite F] : Finite (SemilinearMatrices F) := by
  letI : Finite (F ≃+* F) := Finite.of_injective (fun σ : F ≃+* F => (σ : F → F))
    DFunLike.coe_injective
  letI : Finite (Matrix.GeneralLinearGroup (Fin 2) F) :=
    Finite.of_injective _ (Units.val_injective)
  exact Finite.of_equiv _ SemidirectProduct.equivProd.symm

/-- The linear part of a subgroup of semilinear matrices. -/
def linearPart (H : Subgroup (SemilinearMatrices F)) :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) F) :=
  H.comap SemidirectProduct.inl

theorem linearPart_mem_iff (H : Subgroup (SemilinearMatrices F))
    (g : SemilinearMatrices F) (h : g.right = 1) : g.left ∈ linearPart H ↔ g ∈ H := by
  change SemidirectProduct.inl g.left ∈ H ↔ _
  have e : (SemidirectProduct.inl g.left : SemilinearMatrices F) = g :=
    SemidirectProduct.ext rfl h.symm
  rw [e]

/-- Within the generated subgroup, the linear part is the kernel of the
projection onto field automorphisms. -/
def automorphismKernel (H : Subgroup (SemilinearMatrices F)) : Subgroup H :=
  (SemidirectProduct.rightHom.comp H.subtype).ker

theorem automorphismKernel_normal (H : Subgroup (SemilinearMatrices F)) :
    (automorphismKernel H).Normal := by
  unfold automorphismKernel
  infer_instance

theorem projectiveMap_of_automorphismKernel (H : Subgroup (SemilinearMatrices F))
    (g : automorphismKernel H) :
    semilinearPermutation F ((g : H) : SemilinearMatrices F) =
      projectivePermutation ((g : H) : SemilinearMatrices F).left := by
  change projectivePermutation ((g : H) : SemilinearMatrices F).left *
    pointAut ((g : H) : SemilinearMatrices F).right = _
  rw [show ((g : H) : SemilinearMatrices F).right = 1 from g.property, map_one, mul_one]

/-- In the Cartier convention the matrix is applied before the field twist. -/
def postTwistedMatrix (σ : F ≃+* F) (M : Matrix.GeneralLinearGroup (Fin 2) F) :
    SemilinearMatrices F := SemidirectProduct.inr σ * SemidirectProduct.inl M

theorem semilinear_inr (σ : F ≃+* F) :
    semilinearPermutation F (SemidirectProduct.inr σ) = pointAut σ := by
  change projectivePermutation (1 : Matrix.GeneralLinearGroup (Fin 2) F) * pointAut σ = pointAut σ
  rw [map_one, one_mul]

theorem postTwistedMatrix_action (σ : F ≃+* F) (M : Matrix.GeneralLinearGroup (Fin 2) F) :
    semilinearPermutation F (postTwistedMatrix σ M) = pointAut σ * projectivePermutation M := by
  rw [postTwistedMatrix, map_mul, semilinear_inl, semilinear_inr]

theorem postTwistedMatrix_inv_mul (σ : F ≃+* F) (M N : Matrix.GeneralLinearGroup (Fin 2) F) :
    (postTwistedMatrix σ M)⁻¹ * postTwistedMatrix σ N = SemidirectProduct.inl (M⁻¹ * N) := by
  calc
    _ = (SemidirectProduct.inl M : SemilinearMatrices F)⁻¹ * SemidirectProduct.inl N := by
      unfold postTwistedMatrix
      group
    _ = _ := by rw [← map_inv, ← map_mul]

def matrixOfColumns (u v : F × F) (h : det u v ≠ 0) : Matrix.GeneralLinearGroup (Fin 2) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![u.1, v.1; u.2, v.2] (by
    simpa [Matrix.det_fin_two, det, mul_comm v.1 u.2] using h)

theorem semilinear_step (σ : F ≃+* F) (u v : F × F) (h : det u v ≠ 0)
    (x : ProjectiveLine F) :
    some (semilinearPermutation F (postTwistedMatrix σ (matrixOfColumns u v h)) x) =
      step σ u v (some x) := by
  rw [postTwistedMatrix_action, Equiv.Perm.mul_apply, projectivePermutation_apply]
  let M := matrixOfColumns u v h
  let w := pairOfVec ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ lineVector x)
  have he : w = columnMap u v (representative (some x)) := by
    rw [show w = pairOfVec ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ lineVector x) by rfl,
      pairOfVec_mulVec, lineVector, pairOfVec_vecOfPair]
    rfl
  calc
    _ = (some (projectiveMap M x)).map (projectivePointMap σ.toRingHom) := rfl
    _ = (state w).map (projectivePointMap σ.toRingHom) := by rw [state_projectiveMap]
    _ = state (σ w.1, σ w.2) := (state_map_field σ.toRingHom w).symm
    _ = _ := by rw [he]; rfl

/-- The setwise stabilizer for the action of semilinear matrices on slopes. -/
def semilinearSetStabilizer (S : Set (ProjectiveLine F)) : Subgroup (SemilinearMatrices F) :=
  (MulAction.stabilizer (Equiv.Perm (ProjectiveLine F)) S).comap (semilinearPermutation F)

theorem mem_semilinearSetStabilizer_of_mapsTo [Finite F] {S : Set (ProjectiveLine F)}
    (g : SemilinearMatrices F) (h : Set.MapsTo (semilinearPermutation F g) S S) :
    g ∈ semilinearSetStabilizer S := by
  let q := semilinearPermutation F g
  let p : S → S := fun x => ⟨q x, h x.property⟩
  have hp : Function.Injective p := fun x y e =>
    Subtype.ext (q.injective (by exact congrArg Subtype.val e))
  have he : q • S = S := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
      exact h hy
    · intro x hx
      obtain ⟨y, hy⟩ := Finite.surjective_of_injective hp ⟨x, hx⟩
      exact Set.mem_smul_set.mpr ⟨y, y.property, congrArg Subtype.val hy⟩
  exact MulAction.mem_stabilizer_iff.mpr he

theorem generated_semilinear_preserves [Finite F] {S : Set (ProjectiveLine F)}
    (generators : Set (SemilinearMatrices F))
    (h : ∀ g ∈ generators, Set.MapsTo (semilinearPermutation F g) S S)
    {g : SemilinearMatrices F} (hg : g ∈ Subgroup.closure generators) :
    Set.MapsTo (semilinearPermutation F g) S S := by
  have hsub : Subgroup.closure generators ≤ semilinearSetStabilizer S :=
    (Subgroup.closure_le _).2 (fun g hg => mem_semilinearSetStabilizer_of_mapsTo g (h g hg))
  have he : (semilinearPermutation F g) • S = S := MulAction.mem_stabilizer_iff.mp (hsub hg)
  intro x hx
  rw [← he]
  exact Set.smul_mem_smul_set hx

theorem linearPart_orbit_separate {H : Subgroup (SemilinearMatrices F)}
    {S : Set (ProjectiveLine F)} (hH : H ≤ semilinearSetStabilizer S)
    {o s : ProjectiveLine F} (ho : o ∉ S) (hs : s ∈ S)
    (M : linearPart H) :
    projectiveMap (M : Matrix.GeneralLinearGroup (Fin 2) F) o ≠ s := by
  let g : SemilinearMatrices F := SemidirectProduct.inl (M : Matrix.GeneralLinearGroup (Fin 2) F)
  have hg : g ∈ H := M.property
  have he : (semilinearPermutation F g) • S = S :=
    MulAction.mem_stabilizer_iff.mp (hH hg)
  intro hx
  have he' : semilinearPermutation F g o = s := by
    rw [show semilinearPermutation F g = projectivePermutation
      (M : Matrix.GeneralLinearGroup (Fin 2) F) from semilinear_inl _]
    exact hx
  rw [← he] at hs
  obtain ⟨x, hxS, hxEq⟩ := Set.mem_smul_set.mp hs
  have e : x = o := (semilinearPermutation F g).injective (hxEq.trans he'.symm)
  exact ho (e ▸ hxS)

/-- Conjugation by any semilinear element of H preserves the projective image
of its linear part. -/
theorem semilinear_normalizes_linear_image {H : Subgroup (SemilinearMatrices F)}
    {g : SemilinearMatrices F} (hg : g ∈ H)
    {m : Equiv.Perm (ProjectiveLine F)} (hm : m ∈ (linearPart H).map projectivePermutation) :
    semilinearPermutation F g * m * (semilinearPermutation F g)⁻¹ ∈
      (linearPart H).map projectivePermutation := by
  obtain ⟨M, hM, rfl⟩ := hm
  let A : SemilinearMatrices F := g * SemidirectProduct.inl M * g⁻¹
  have hA : A ∈ H := H.mul_mem (H.mul_mem hg hM) (H.inv_mem hg)
  have hlin : A.right = 1 := by simp [A]
  refine ⟨A.left, (linearPart_mem_iff H A hlin).mpr hA, ?_⟩
  have e : (SemidirectProduct.inl A.left : SemilinearMatrices F) = A :=
    SemidirectProduct.ext rfl hlin.symm
  rw [← semilinear_inl, e]
  simp [A, semilinear_inl]

/-- A projective stabilizer at a point is normalized by every semilinear
element of H that fixes the point. -/
theorem semilinear_normalizes_linear_point_stabilizer
    {H : Subgroup (SemilinearMatrices F)} {g : SemilinearMatrices F} (hg : g ∈ H)
    {o : ProjectiveLine F} (ho : semilinearPermutation F g o = o)
    {m : Equiv.Perm (ProjectiveLine F)} (hm : m ∈ (linearPart H).map projectivePermutation)
    (hmo : m o = o) :
    (semilinearPermutation F g * m * (semilinearPermutation F g)⁻¹) ∈
      (linearPart H).map projectivePermutation ∧
    (semilinearPermutation F g * m * (semilinearPermutation F g)⁻¹) o = o := by
  refine ⟨semilinear_normalizes_linear_image hg hm, ?_⟩
  have h := congrArg (fun x => (semilinearPermutation F g)⁻¹ x) ho.symm
  change (semilinearPermutation F g)⁻¹ o =
    (semilinearPermutation F g)⁻¹ (semilinearPermutation F g o) at h
  rw [Equiv.Perm.inv_apply_self] at h
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h, hmo, ho]

/-- The stabilizer argument for a family of linear elements obtained in a
semilinear group. A preserved family containing their second fixed points
certifies the separation from the orbit of the first point. -/
theorem common_fixed_points_in_invariant_set
    [Finite F] {p : ℕ} [Fact p.Prime] [CharP F p] (h₂ : (2 : F) ≠ 0)
    {H : Subgroup (SemilinearMatrices F)} {S : Set (ProjectiveLine F)}
    (hH : H ≤ semilinearSetStabilizer S) {o : ProjectiveLine F} (ho : o ∉ S)
    (hmove : ∃ M : linearPart H, projectiveMap (M : Matrix.GeneralLinearGroup (Fin 2) F) o ≠ o)
    {ι : Type*} (r₀ : ι) (U : ι → linearPart H) (s : ι → ProjectiveLine F)
    (hs : ∀ r, s r ∈ S)
    (hn : ∀ r, projectivePermutation (U r : Matrix.GeneralLinearGroup (Fin 2) F) ≠ 1)
    (hfix₁ : ∀ r, projectiveMap (U r : Matrix.GeneralLinearGroup (Fin 2) F) o = o)
    (hfix₂ : ∀ r, projectiveMap (U r : Matrix.GeneralLinearGroup (Fin 2) F) (s r) = s r) :
    ∃ s₀ ∈ S, ∀ r, s r = s₀ := by
  letI : Finite (Matrix.GeneralLinearGroup (Fin 2) F) :=
    Finite.of_injective _ Units.val_injective
  refine ⟨s r₀, hs r₀, fun r => ?_⟩
  apply base_field_common_second_fixed_point h₂ (linearPart H) (U := U r₀) hmove
  · exact linearPart_orbit_separate hH ho (hs r₀)
  · exact hn r₀
  · exact hfix₁ r₀
  · exact hfix₂ r₀
  · exact hn r
  · exact hfix₁ r
  · intro e
    exact ho (e ▸ hs r)
  · exact hfix₂ r

/-- The characteristic-three normalizer step in a form that applies to any
semilinear digit fixing the first point. -/
theorem semilinear_fixes_second_point_of_linear_stabilizer
    [Finite F] {p : ℕ} [Fact p.Prime] [CharP F p] (h₂ : (2 : F) ≠ 0)
    {H : Subgroup (SemilinearMatrices F)} {S : Set (ProjectiveLine F)}
    (hH : H ≤ semilinearSetStabilizer S) {o s : ProjectiveLine F} (ho : o ∉ S) (hs : s ∈ S)
    (hmove : ∃ M : linearPart H, projectiveMap (M : Matrix.GeneralLinearGroup (Fin 2) F) o ≠ o)
    (U : linearPart H) (hn : projectivePermutation (U : Matrix.GeneralLinearGroup (Fin 2) F) ≠ 1)
    (hUo : projectiveMap (U : Matrix.GeneralLinearGroup (Fin 2) F) o = o)
    (hUs : projectiveMap (U : Matrix.GeneralLinearGroup (Fin 2) F) s = s)
    (g : SemilinearMatrices F) (hg : g ∈ H) (hgo : semilinearPermutation F g o = o) :
    semilinearPermutation F g s = s := by
  letI : Finite (Matrix.GeneralLinearGroup (Fin 2) F) :=
    Finite.of_injective _ Units.val_injective
  let q := semilinearPermutation F g
  let u := projectivePermutation (U : Matrix.GeneralLinearGroup (Fin 2) F)
  have hu : u ∈ (linearPart H).map projectivePermutation := ⟨U, U.property, rfl⟩
  obtain ⟨hV, hVo⟩ := semilinear_normalizes_linear_point_stabilizer hg hgo hu hUo
  obtain ⟨V, hVH, hq⟩ := hV
  have hv₀ : projectivePermutation V ≠ 1 := by
    intro e
    apply hn
    apply (MulAut.conj q).injective
    rw [map_one, MulAut.conj_apply]
    exact hq.symm.trans e
  have hVqs : projectiveMap V (q s) = q s := by
    rw [← projectivePermutation_apply, hq, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    change q (u (q⁻¹ (q s))) = q s
    rw [Equiv.Perm.inv_apply_self]
    exact congrArg q hUs
  have hneq : q s ≠ o := fun h => ho ((q.injective (h.trans hgo.symm)) ▸ hs)
  exact base_field_common_second_fixed_point h₂ (linearPart H) hmove
    (linearPart_orbit_separate hH ho hs) hn hUo hUs
    (g := ⟨V, hVH⟩) hv₀ (by simpa only [← hq, projectivePermutation_apply] using hVo) hneq hVqs

end
end Littlewood
