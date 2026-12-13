import Littlewood.AffineProjective
import Littlewood.ProjectiveFixedPoints

namespace Littlewood

noncomputable section
open scoped Classical

variable {F : Type*} [Field F]
variable {G : Subgroup (Equiv.Perm (ProjectiveLine F))}
variable (hG : G ≤ projectiveLinearGroup F)

theorem pointChartHom_injective (o : ProjectiveLine F) :
    Function.Injective (pointChartHom (G := G) o) := by
  intro g k h
  exact Subtype.ext (Subtype.ext ((MulAut.conj (chartToInfinity o)).injective h))

theorem translation_offset_ne_zero {o : ProjectiveLine F} {g : MulAction.stabilizer G o}
    (hg : g ≠ 1) (hm : pointMultiplier hG o g = 1) :
    affineOffset (pointChartHom o g) ≠ 0 := by
  intro hz
  apply hg
  apply pointChartHom_injective o
  rw [map_one]
  apply Equiv.ext
  intro x
  cases x with
  | none => exact chartConjugate_fixes_infty o g
  | some x =>
    have e := chartConjugate_affine_form hG o g x
    rw [hm, ← pointChartHom_apply, hz, one_mul, add_zero] at e
    exact e

theorem multiplier_eq_one_iff_unique_fixed {o : ProjectiveLine F}
    {g : MulAction.stabilizer G o} (hg : g ≠ 1) :
    pointMultiplier hG o g = 1 ↔
      ∀ x : ProjectiveLine F, ((g : G) : Equiv.Perm _) x = x → x = o := by
  constructor
  · intro hm x hfix
    have hn := translation_offset_ne_zero hG hg hm
    have hchart : pointChartHom o g (chartToInfinity o x) = chartToInfinity o x := by
      rw [pointChartHom_apply, chartConjugate_apply_chart, hfix]
    cases hx : chartToInfinity o x with
    | none => exact (chartToInfinity o).injective (hx.trans (chartToInfinity_apply o).symm)
    | some t =>
      rw [hx, pointChartHom_apply, chartConjugate_affine_form hG o g, hm, one_mul,
        Option.some.injEq] at hchart
      have hz : affineOffset (chartConjugate o ((g : G) : Equiv.Perm _)) = 0 := by
        linear_combination hchart
      exact False.elim (hn hz)
  · intro hunique
    by_contra h
    let b := affineOffset (pointChartHom o g)
    let z := -b / (pointMultiplier hG o g - 1)
    let x := (chartToInfinity o).symm (some z)
    have hx : chartToInfinity o x = some z := (chartToInfinity o).apply_symm_apply _
    have hz : z * (pointMultiplier hG o g - 1) = -b :=
      (div_mul_cancel₀ _ (sub_ne_zero.mpr h))
    have hz' : pointMultiplier hG o g * z + b = z := by linear_combination hz
    have hfix : ((g : G) : Equiv.Perm _) x = x := by
      apply (chartToInfinity o).injective
      rw [← chartConjugate_apply_chart, hx, chartConjugate_affine_form hG o g,
        ← pointChartHom_apply, hz']
    have e := congrArg (chartToInfinity o) (hunique x hfix)
    rw [hx, chartToInfinity_apply] at e
    exact Option.noConfusion e

theorem translation_sq_ne_one (h₂ : (2 : F) ≠ 0) {o : ProjectiveLine F}
    {g : MulAction.stabilizer G o} (hg : g ≠ 1) (hm : pointMultiplier hG o g = 1) :
    g ^ 2 ≠ 1 := by
  intro h
  have hn := translation_offset_ne_zero hG hg hm
  let b := affineOffset (pointChartHom o g)
  have e₀ : pointChartHom o g (some 0) = some b := by
    rw [pointChartHom_apply, chartConjugate_affine_form hG o g, mul_zero, zero_add]
    rfl
  have e₁ : pointChartHom o g (some b) = some (b + b) := by
    rw [pointChartHom_apply, chartConjugate_affine_form hG o g, hm, one_mul]
    rfl
  have e : pointChartHom o g * pointChartHom o g = 1 := by
    rw [← pow_two, ← map_pow, h, map_one]
  have hzero := congrArg (fun P : Equiv.Perm (ProjectiveLine F) => P (some 0)) e
  change (pointChartHom o g * pointChartHom o g) (some 0) = some 0 at hzero
  rw [Equiv.Perm.mul_apply, e₀, e₁, Option.some.injEq, ← two_mul] at hzero
  exact hn ((mul_eq_zero.mp hzero).resolve_left h₂)

theorem translation_pow_char_eq_one {p : ℕ} [CharP F p]
    {o : ProjectiveLine F} {g : MulAction.stabilizer G o}
    (hm : pointMultiplier hG o g = 1) : g ^ p = 1 := by
  let P := pointChartHom o g
  let b := affineOffset P
  have trans (x : F) : P (some x) = some (x + b) := by
    simpa only [P, pointChartHom_apply, hm, one_mul] using chartConjugate_affine_form hG o g x
  have inf : P none = none := chartConjugate_fixes_infty o g
  have e (n : ℕ) : (P ^ n) none = none := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, inf]
  have h (n : ℕ) (x : F) : (P ^ n) (some x) = some (x + n * b) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, trans, Nat.cast_succ]
      congr 1
      ring
  apply pointChartHom_injective o
  rw [map_pow, map_one]
  change P ^ p = 1
  apply Equiv.ext
  intro x
  cases x with
  | none => exact e p
  | some x => simpa only [CharP.cast_eq_zero F p, zero_mul, add_zero] using h p x

theorem finite_group_card_prime_to_char_of_field_embedding {p : ℕ} [Fact p.Prime] [CharP F p]
    {A : Type*} [Group A] [Finite A] (f : A →* F) (hf : Function.Injective f) :
    ¬ p ∣ Nat.card A := by
  intro h
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p h
  have hp : (f g)^p = 1 := by rw [← map_pow, ← hg, pow_orderOf_eq_one, map_one]
  have hz : (f g - 1)^p = 0 := by rw [sub_pow_char, hp, one_pow, sub_self]
  have hval := sub_eq_zero.mp (pow_eq_zero hz)
  have hg' : g = 1 := hf (by rw [hval, map_one])
  rw [hg', orderOf_one] at hg
  exact (Fact.out : Nat.Prime p).ne_one hg.symm

theorem multiplier_image_cyclic_prime_to_char {p : ℕ} [Fact p.Prime] [CharP F p]
    [Finite G] (o : ProjectiveLine F) :
    let I := (pointMultiplier hG o).toHomUnits.range
    IsCyclic I ∧ ¬ p ∣ Nat.card I := by
  dsimp only
  let m := (pointMultiplier hG o).toHomUnits
  let I := m.range
  letI : Finite I := Finite.of_surjective m.rangeRestrict m.rangeRestrict_surjective
  let f : I →* F := (Units.coeHom F).comp I.subtype
  have hf : Function.Injective f := Units.val_injective.comp Subtype.coe_injective
  exact ⟨isCyclic_of_subgroup_isDomain f hf, finite_group_card_prime_to_char_of_field_embedding f hf⟩

/-- The affine translation kernel, viewed inside the acting group. -/
def pointTranslationKernel (o : ProjectiveLine F) : Subgroup G :=
  (pointMultiplier hG o).ker.map (MulAction.stabilizer G o).subtype

theorem pointTranslationKernel_card_prime_power {p : ℕ} [Fact p.Prime] [CharP F p]
    [Finite G] (o : ProjectiveLine F) : ∃ k : ℕ, Nat.card (pointTranslationKernel hG o) = p ^ k := by
  apply IsPGroup.iff_card.mp
  intro g
  obtain ⟨a, ha, he⟩ := g.property
  refine ⟨1, Subtype.ext ?_⟩
  change (g : G) ^ p ^ 1 = 1
  rw [pow_one, ← he, ← map_pow, translation_pow_char_eq_one hG ha, map_one]

theorem multiplier_kernel_mul_image_card (o : ProjectiveLine F) :
    let f := (pointMultiplier hG o).toHomUnits
    Nat.card (MulAction.stabilizer G o) = Nat.card f.ker * Nat.card f.range := by
  dsimp only
  let f := (pointMultiplier hG o).toHomUnits
  have hc : f.ker.index = Nat.card f.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv
  rw [← hc, Subgroup.card_mul_index]

theorem multiplier_unit_kernel_eq (o : ProjectiveLine F) :
    (pointMultiplier hG o).toHomUnits.ker = (pointMultiplier hG o).ker := by
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  exact Units.val_injective.eq_iff.symm

section Incidences

open Finset FiniteFixedPoints

variable [IsAlgClosed F] [Fintype G]

theorem singleFixer_iff_multiplier_one {o : ProjectiveLine F} (g : G)
    (hf : g ∈ MulAction.stabilizer G o) :
    g ∈ (projectiveFixedPoints hG).singleFixers o ↔
      g ≠ 1 ∧ pointMultiplier hG o ⟨g, hf⟩ = 1 := by
  let D := projectiveFixedPoints hG
  by_cases hg : g = 1
  · subst g
    simp [FiniteFixedPoints.mem_singleFixers, (projectiveFixedPoints hG).points_one]
  · have ho := (D.mem_points g o).mpr ⟨hg, hf⟩
    change g ∈ D.singleFixers o ↔ _
    rw [D.mem_singleFixers, and_iff_left ho, and_iff_right hg]
    rw [multiplier_eq_one_iff_unique_fixed hG (g := (⟨g, hf⟩ : MulAction.stabilizer G o))
      (fun e => hg (congrArg Subtype.val e))]
    have hsub : ({o} : Finset (ProjectiveLine F)) ⊆ D.points g := by
      intro x hx
      obtain rfl := mem_singleton.mp hx
      exact ho
    constructor
    · intro h x hx
      have he := D.mem_points g x |>.mpr ⟨hg, hx⟩
      have hs : ({o} : Finset (ProjectiveLine F)) = D.points g :=
        eq_of_subset_of_card_le hsub (by simp [h])
      rw [← hs] at he
      exact mem_singleton.mp he
    · intro h
      suffices D.points g = {o} by simp [this]
      refine le_antisymm ?_ hsub
      intro x hx
      exact mem_singleton.mpr (h x ((D.mem_points g x).mp hx).2)

theorem mem_pointTranslationKernel {o : ProjectiveLine F} {g : G} :
    g ∈ pointTranslationKernel hG o ↔
      g = 1 ∨ g ∈ (projectiveFixedPoints hG).singleFixers o := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    by_cases h : (a : G) = 1
    · exact Or.inl h
    · exact Or.inr ((singleFixer_iff_multiplier_one hG a a.property).2 ⟨h, ha⟩)
  · rintro (rfl | h)
    · exact (pointTranslationKernel hG o).one_mem
    · have e := ((projectiveFixedPoints hG).mem_singleFixers _ _ |>.mp h).2
      have hf := ((projectiveFixedPoints hG).mem_points g o |>.mp e).2
      exact ⟨⟨g, hf⟩, ((singleFixer_iff_multiplier_one hG g hf).mp h).2, rfl⟩

theorem singleFixers_zero_or_two (h₂ : (2 : F) ≠ 0) (o : ProjectiveLine F) :
    ((projectiveFixedPoints hG).singleFixers o).card = 0 ∨
      2 ≤ ((projectiveFixedPoints hG).singleFixers o).card := by
  let D := projectiveFixedPoints hG
  change (D.singleFixers o).card = 0 ∨ 2 ≤ (D.singleFixers o).card
  by_cases h : (D.singleFixers o).Nonempty
  · obtain ⟨g, h⟩ := h
    have hf : g ∈ MulAction.stabilizer G o :=
      ((D.mem_points _ _).mp ((D.mem_singleFixers _ _).mp h).2).2
    obtain ⟨hg, hm⟩ := (singleFixer_iff_multiplier_one hG g hf).mp h
    let u : MulAction.stabilizer G o := ⟨g, hf⟩
    have hu : u ≠ 1 := fun e => hg (congrArg Subtype.val e)
    have hd : g ≠ g⁻¹ := by
      intro he
      apply translation_sq_ne_one hG h₂ hu hm
      apply Subtype.ext
      change (g : G)^2 = 1
      rw [pow_two]
      nth_rewrite 2 [he]
      exact mul_inv_cancel g
    have hinv : g⁻¹ ∈ D.singleFixers o := by
      apply (singleFixer_iff_multiplier_one hG _ ((MulAction.stabilizer G o).inv_mem hf)).2
      refine ⟨inv_ne_one.mpr hg, ?_⟩
      change pointMultiplier hG o u⁻¹ = 1
      exact (MonoidHom.mem_ker.mp ((pointMultiplier hG o).ker.inv_mem hm))
    right
    exact (card_pair hd).symm.le.trans
      (card_le_card (show {g, g⁻¹} ⊆ D.singleFixers o by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact h
        · obtain rfl := mem_singleton.mp hx
          exact hinv))
  · left
    exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)

theorem pointMultiplier_injective_of_no_single_fixers {o : ProjectiveLine F}
    (h : ((projectiveFixedPoints hG).singleFixers o).card = 0) :
    Function.Injective (pointMultiplier hG o) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  apply le_antisymm _ bot_le
  intro g hg
  change g = 1
  by_contra hn
  have h₀ : (g : G) ≠ 1 := fun e => hn (Subtype.ext e)
  have he := (singleFixer_iff_multiplier_one hG (g : G) g.property).mpr ⟨h₀, hg⟩
  rw [card_eq_zero.mp h] at he
  exact notMem_empty _ he

/-- A finite group of projective transformations moving o and containing a
two-point element whose other fixed point lies outside the orbit of o has
cyclic stabilizer at o of order prime to the characteristic. -/
theorem projective_stabilizer_cyclic (hG : G ≤ projectiveLinearGroup F) {p : ℕ} [Fact p.Prime] [CharP F p] (h₂ : (2 : F) ≠ 0)
    {o s : ProjectiveLine F} {U : G}
    (hmove : ∃ g : G, g • o ≠ o) (hseparate : s ∉ MulAction.orbit G o)
    (hU₁ : U ≠ 1) (hUo : U • o = o) (hUs : U • s = s) :
    IsCyclic (MulAction.stabilizer G o) ∧ ¬ p ∣ Nat.card (MulAction.stabilizer G o) := by
  letI : DecidableEq (ProjectiveLine F) := fun x y => Classical.propDecidable (x = y)
  let D := projectiveFixedPoints hG
  have hne : o ≠ s := by
    rintro rfl
    exact hseparate (MulAction.mem_orbit_self _)
  have hU : D.points U = {o, s} :=
    D.points_eq_pair_of_two_mem hne ((D.mem_points _ _).mpr ⟨hU₁, hUo⟩)
      ((D.mem_points _ _).mpr ⟨hU₁, hUs⟩)
  have hmove' : 1 < (orbitFinset G o).card := by
    obtain ⟨g, hg⟩ := hmove
    exact one_lt_card.mpr ⟨g • o, (mem_orbitFinset _ _).mpr ⟨g, rfl⟩, o,
      (mem_orbitFinset _ _).mpr (MulAction.mem_orbit_self _), hg⟩
  have ht := D.no_single_fixers_of_two_fixed_points (pointTranslationKernel hG o)
    hU hne hmove' (fun h => hseparate ((mem_orbitFinset _ _).mp h))
    (singleFixers_zero_or_two hG h₂) (fun g => mem_pointTranslationKernel hG) (by
      intro htame g
      let u : MulAction.stabilizer G s := ⟨U, hUs⟩
      have hinj := pointMultiplier_injective_of_no_single_fixers hG htame
      have hc : u * g = g * u := by
        apply hinj
        simp only [map_mul]
        exact mul_comm _ _
      exact congrArg Subtype.val hc)
  have hi := pointMultiplier_injective_of_no_single_fixers hG ht
  exact ⟨isCyclic_of_subgroup_isDomain _ hi,
    finite_group_card_prime_to_char_of_field_embedding _ hi⟩

/-- Once the stabilizer is cyclic, every nonidentity element of it fixes the
same second geometric point. Commutativity transports the two-point set. -/
theorem projective_common_second_fixed_point (hG : G ≤ projectiveLinearGroup F)
    {p : ℕ} [Fact p.Prime] [CharP F p] (h₂ : (2 : F) ≠ 0)
    {o s : ProjectiveLine F} {U : G}
    (hmove : ∃ g : G, g • o ≠ o) (hseparate : s ∉ MulAction.orbit G o)
    (hU₁ : U ≠ 1) (hUo : U • o = o) (hUs : U • s = s)
    {g : G} (hg : g ≠ 1) (hgo : g • o = o) {t : ProjectiveLine F} (ht : t ≠ o)
    (hgt : g • t = t) : t = s := by
  letI : DecidableEq (ProjectiveLine F) := fun x y => Classical.propDecidable (x = y)
  let D := projectiveFixedPoints hG
  have hos : o ≠ s := by
    rintro rfl
    exact hseparate (MulAction.mem_orbit_self _)
  haveI : IsCyclic (MulAction.stabilizer G o) :=
    (projective_stabilizer_cyclic hG h₂ hmove hseparate hU₁ hUo hUs).1
  let u' : MulAction.stabilizer G o := ⟨U, hUo⟩
  let g' : MulAction.stabilizer G o := ⟨g, hgo⟩
  have e : U * g = g * U := congrArg Subtype.val (IsCyclic.commutative.comm u' g')
  have hUgs : U • (g • s) = g • s := by rw [← mul_smul, e, mul_smul, hUs]
  have hU : D.points U = {o, s} :=
    D.points_eq_pair_of_two_mem hos ((D.mem_points _ _).mpr ⟨hU₁, hUo⟩)
      ((D.mem_points _ _).mpr ⟨hU₁, hUs⟩)
  have hs := (D.mem_points U (g • s)).mpr ⟨hU₁, hUgs⟩
  rw [hU, mem_insert, mem_singleton] at hs
  have hgs : g • s = s :=
    hs.resolve_left (fun h => hos.symm ((MulAction.toPerm g).injective (h.trans hgo.symm)))
  have hpoints : D.points g = {o, s} :=
    D.points_eq_pair_of_two_mem hos ((D.mem_points _ _).mpr ⟨hg, hgo⟩)
      ((D.mem_points _ _).mpr ⟨hg, hgs⟩)
  have hm := (D.mem_points g t).mpr ⟨hg, hgt⟩
  rw [hpoints, mem_insert, mem_singleton] at hm
  exact hm.resolve_left ht

end Incidences

end
end Littlewood
