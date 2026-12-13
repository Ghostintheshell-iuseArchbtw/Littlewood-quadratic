import Littlewood.FixedPointCount
import Littlewood.ProjectiveGroup

namespace Littlewood

noncomputable section
open scoped Classical
open Polynomial

variable {F : Type*} [Field F]

theorem projectivePermutation_eq_one_of_scalar_entries
    (M : Matrix.GeneralLinearGroup (Fin 2) F)
    (hb : M 0 1 = 0) (hc : M 1 0 = 0) (hd : M 0 0 = M 1 1) :
    projectivePermutation M = 1 := by
  have hdet := M.det_ne_zero
  rw [Matrix.det_fin_two, hb, hc, zero_mul, sub_zero] at hdet
  have ha := (mul_ne_zero_iff.mp hdet).1
  have h : (M : Matrix (Fin 2) (Fin 2) F) = M 0 0 • (1 : Matrix (Fin 2) (Fin 2) F) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb, hc, hd]
  apply Equiv.ext
  intro x
  simpa using congrFun (projectiveMap_congr_scale M 1 (M 0 0) ha
    (by simpa only [Matrix.GeneralLinearGroup.coe_one] using h)) x

/-- The quadratic equation for a finite slope to be fixed. -/
def fixedSlopePolynomial (M : Matrix.GeneralLinearGroup (Fin 2) F) : F[X] :=
  C (M 0 1) * X ^ 2 + C (M 0 0 - M 1 1) * X - C (M 1 0)

theorem eval_fixedSlopePolynomial (M : Matrix.GeneralLinearGroup (Fin 2) F) (x : F) :
    (fixedSlopePolynomial M).eval x = M 0 1 * x ^ 2 + (M 0 0 - M 1 1) * x - M 1 0 := by
  simp [fixedSlopePolynomial]

theorem fixedSlopePolynomial_ne_zero (M : Matrix.GeneralLinearGroup (Fin 2) F)
    (hM : projectivePermutation M ≠ 1) : fixedSlopePolynomial M ≠ 0 := by
  intro e
  have h₂ := congrArg (fun P : F[X] => P.coeff 2) e
  have h₁ := congrArg (fun P : F[X] => P.coeff 1) e
  have h₀ := congrArg (fun P : F[X] => P.coeff 0) e
  have hb : M 0 1 = 0 := by
    simpa [fixedSlopePolynomial, coeff_add, coeff_sub, coeff_C_mul_X, coeff_C_mul_X_pow,
      coeff_C] using h₂
  have hc : M 1 0 = 0 := by
    simpa [fixedSlopePolynomial, coeff_add, coeff_sub, coeff_C_mul_X, coeff_C_mul_X_pow,
      coeff_C] using h₀
  have hd : M 0 0 = M 1 1 := by
    apply sub_eq_zero.mp
    simpa [fixedSlopePolynomial, coeff_add, coeff_sub, coeff_C_mul_X, coeff_C_mul_X_pow,
      coeff_C] using h₁
  exact hM (projectivePermutation_eq_one_of_scalar_entries M hb hc hd)

theorem fixedSlopePolynomial_natDegree_of_ne (M : Matrix.GeneralLinearGroup (Fin 2) F)
    (h : M 0 1 ≠ 0) : (fixedSlopePolynomial M).natDegree = 2 := by
  let L : F[X] := C (M 0 0 - M 1 1) * X - C (M 1 0)
  have hd : L.natDegree ≤ 1 := by
    apply natDegree_le_iff_coeff_eq_zero.2
    intro n hn
    rw [show L = C (M 0 0 - M 1 1) * X - C (M 1 0) by rfl, coeff_sub, coeff_C_mul_X, coeff_C,
      if_neg (by omega), if_neg (by omega), sub_zero]
  change (C (M 0 1) * X ^ 2 + C (M 0 0 - M 1 1) * X - C (M 1 0)).natDegree = 2
  rw [add_sub_assoc]
  have hb := natDegree_C_mul_X_pow 2 _ h
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hb]; exact lt_of_le_of_lt hd (by decide)), hb]

def projectiveFixedFinset (M : Matrix.GeneralLinearGroup (Fin 2) F) :
    Finset (ProjectiveLine F) :=
  let roots := (fixedSlopePolynomial M).roots.toFinset.map ⟨some, fun _ _ e => Option.some.inj e⟩
  if M 0 1 = 0 then insert none roots else roots

theorem mem_projectiveFixedFinset (M : Matrix.GeneralLinearGroup (Fin 2) F)
    (hM : projectivePermutation M ≠ 1) (x : ProjectiveLine F) :
    x ∈ projectiveFixedFinset M ↔ projectiveMap M x = x := by
  have hp := fixedSlopePolynomial_ne_zero M hM
  cases x with
  | none =>
    rw [projectiveMap_fixed_none_iff]
    by_cases hb : M 0 1 = 0 <;> simp [projectiveFixedFinset, hb]
  | some x =>
    rw [projectiveMap_fixed_some_iff]
    by_cases hb : M 0 1 = 0 <;>
      simp [projectiveFixedFinset, hb, Polynomial.mem_roots hp, IsRoot, eval_fixedSlopePolynomial]

theorem projectiveFixedFinset_card [IsAlgClosed F] (M : Matrix.GeneralLinearGroup (Fin 2) F)
    (hM : projectivePermutation M ≠ 1) :
    (projectiveFixedFinset M).card = 1 ∨ (projectiveFixedFinset M).card = 2 := by
  by_cases hb : M 0 1 = 0
  · by_cases hd : M 0 0 = M 1 1
    · have hc : M 1 0 ≠ 0 := fun h =>
        hM (projectivePermutation_eq_one_of_scalar_entries M hb h hd)
      left
      have e : projectiveFixedFinset M = {none} := by
        ext x
        rw [mem_projectiveFixedFinset M hM]
        cases x with
        | none => simp [projectiveMap_fixed_none_iff, hb]
        | some x => simp [projectiveMap_fixed_some_iff, hb, hc, hd]
      rw [e, Finset.card_singleton]
    · right
      have e : projectiveFixedFinset M = insert none {some (M 1 0 / (M 0 0 - M 1 1))} := by
        ext x
        rw [mem_projectiveFixedFinset M hM]
        cases x with
        | none => simp [projectiveMap_fixed_none_iff, hb]
        | some x =>
          rw [projectiveMap_fixed_some_iff]
          simp only [hb, zero_mul, zero_add, Finset.mem_insert, Option.some_ne_none,
            false_or, Finset.mem_singleton, Option.some.injEq, sub_eq_zero]
          rw [eq_div_iff (sub_ne_zero.mpr hd), mul_comm x]
      rw [e, Finset.card_pair (by simp)]
  · have hd := fixedSlopePolynomial_natDegree_of_ne M hb
    have hdeg : (fixedSlopePolynomial M).degree ≠ 0 := by
      rw [degree_eq_natDegree (fixedSlopePolynomial_ne_zero M hM), hd]
      decide
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (fixedSlopePolynomial M) hdeg
    have hp := fixedSlopePolynomial_ne_zero M hM
    have hlower : 1 ≤ (fixedSlopePolynomial M).roots.toFinset.card :=
      Finset.card_pos.mpr ⟨x, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hx)⟩
    have hupper : (fixedSlopePolynomial M).roots.toFinset.card ≤ 2 := by
      rw [← hd]
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
    simp only [projectiveFixedFinset, if_neg hb, Finset.card_map]
    omega

section ProjectiveSubgroup

variable [IsAlgClosed F]
variable {G : Subgroup (Equiv.Perm (ProjectiveLine F))}
variable (hG : G ≤ projectiveLinearGroup F)

omit [IsAlgClosed F] in
theorem exists_projectiveMatrix (hG : G ≤ projectiveLinearGroup F) (g : G) :
    ∃ M : Matrix.GeneralLinearGroup (Fin 2) F, projectivePermutation M = (g : Equiv.Perm _) :=
  hG g.property

/-- A finite fixed-point incidence system for a subgroup of projective
transformations over an algebraically closed field. -/
def projectiveFixedPoints : FiniteFixedPoints G (ProjectiveLine F) where
  points g := if g = 1 then ∅ else projectiveFixedFinset (Classical.choose (exists_projectiveMatrix hG g))
  mem_points g x := by
    by_cases hg : g = 1
    · simp [hg]
    · let M := Classical.choose (exists_projectiveMatrix hG g)
      have hM : projectivePermutation M = (g : Equiv.Perm _) :=
        Classical.choose_spec (exists_projectiveMatrix hG g)
      have hM' : projectivePermutation M ≠ 1 := by
        rw [hM, ← Subgroup.coe_one]
        exact Subtype.coe_injective.ne hg
      simp only [ne_eq, hg, not_false_eq_true, true_and]
      change x ∈ projectiveFixedFinset M ↔ (g : Equiv.Perm _) x = x
      rw [mem_projectiveFixedFinset M hM', ← projectivePermutation_apply, hM]
  card_points g hg := by
    simp only [if_neg hg]
    let M := Classical.choose (exists_projectiveMatrix hG g)
    have hM : projectivePermutation M = (g : Equiv.Perm _) :=
      Classical.choose_spec (exists_projectiveMatrix hG g)
    exact projectiveFixedFinset_card M (fun h => hg (Subtype.ext (hM.symm.trans h)))

end ProjectiveSubgroup

end
end Littlewood
