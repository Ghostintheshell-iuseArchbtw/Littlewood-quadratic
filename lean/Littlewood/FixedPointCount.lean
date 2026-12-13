import Mathlib

namespace Littlewood

/-- The fixed points of each nonidentity element are finite and number one or two.
The identity is assigned the empty finset for the incidence count. -/
structure FiniteFixedPoints (G X : Type*) [Group G] [MulAction G X] where
  points : G → Finset X
  mem_points : ∀ g x, x ∈ points g ↔ g ≠ 1 ∧ g • x = x
  card_points : ∀ g, g ≠ 1 → (points g).card = 1 ∨ (points g).card = 2

namespace FiniteFixedPoints

open Finset
open scoped BigOperators

noncomputable section
open scoped Classical

variable {G X : Type*} [Group G] [Fintype G] [MulAction G X]
variable (D : FiniteFixedPoints G X)

/-- The finite set of points fixed by some nonidentity group element. -/
def exceptional : Finset X := univ.biUnion D.points

def fixers (x : X) : Finset G := univ.filter (fun g => x ∈ D.points g)

def singleFixers (x : X) : Finset G :=
  univ.filter (fun g => (D.points g).card = 1 ∧ x ∈ D.points g)

/-- Each incident element contributes once, with one extra count if it has
exactly one fixed point. -/
def weight (x : X) : ℕ := (D.fixers x).card + (D.singleFixers x).card

theorem mem_exceptional (x : X) :
    x ∈ D.exceptional ↔ ∃ g : G, g ≠ 1 ∧ g • x = x := by
  simp [exceptional, D.mem_points]

theorem mem_fixers (x : X) (g : G) :
    g ∈ D.fixers x ↔ g ≠ 1 ∧ g • x = x := by
  simp [fixers, D.mem_points]

theorem mem_singleFixers (x : X) (g : G) :
    g ∈ D.singleFixers x ↔ (D.points g).card = 1 ∧ x ∈ D.points g := by
  simp [singleFixers]

omit [Fintype G] in
theorem points_one : D.points 1 = ∅ := by
  ext x
  simp [D.mem_points]

theorem points_subset_exceptional (g : G) : D.points g ⊆ D.exceptional :=
  subset_biUnion_of_mem D.points (mem_univ g)

theorem fixed_point_incidence_count :
    ∑ x ∈ D.exceptional, D.weight x = 2 * (Fintype.card G - 1) := by
  have count (g : G) :
      ∑ x ∈ D.exceptional, (if x ∈ D.points g then 1 else 0 : ℕ) = (D.points g).card := by
    rw [← Finset.sum_filter]
    rw [show D.exceptional.filter (· ∈ D.points g) = D.points g by
      ext x
      simp only [mem_filter, and_iff_right_of_imp (fun hx => D.points_subset_exceptional g hx)]]
    simp
  have total : ∑ x ∈ D.exceptional, D.weight x =
      ∑ g : G, ((D.points g).card + if (D.points g).card = 1 then 1 else 0) := by
    unfold weight fixers singleFixers
    simp only [card_eq_sum_ones (s := univ.filter _), sum_filter, sum_add_distrib]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun x g =>
      if (D.points g).card = 1 ∧ x ∈ D.points g then (1 : ℕ) else 0)]
    rw [← sum_add_distrib (s := (univ : Finset G))
      (f := fun g => (D.points g).card)]
    rw [← sum_add_distrib (s := (univ : Finset G))
      (f := fun g => ∑ x ∈ D.exceptional, (if x ∈ D.points g then 1 else 0 : ℕ))]
    apply sum_congr rfl
    intro g _
    rw [count]
    congr 1
    by_cases hg : (D.points g).card = 1
    · simp only [hg, true_and, if_true]
      exact (count g).trans hg
    · simp [hg]
  rw [total]
  have h (g : G) :
      (D.points g).card + (if (D.points g).card = 1 then 1 else 0) =
        if g ≠ 1 then 2 else 0 := by
    by_cases hg : g = 1
    · subst g
      simp [D.points_one]
    · rcases D.card_points g hg with e | e <;> simp [hg, e]
  simp_rw [h, ← sum_filter]
  rw [show (univ : Finset G).filter (· ≠ 1) = univ.erase 1 by ext g; simp]
  simp [card_erase_of_mem (mem_univ (1 : G)), mul_comm]

theorem fixers_card_add_one (x : X) :
    (D.fixers x).card + 1 = Nat.card (MulAction.stabilizer G x) := by
  have h : (D.fixers x).cons 1 (by simp [D.mem_fixers]) =
      univ.filter (fun g : G => g • x = x) := by
    ext g
    simp only [mem_cons, D.mem_fixers, mem_filter, mem_univ, true_and]
    by_cases hg : g = 1
    · simp [hg]
    · simp [hg]
  calc
    _ = ((D.fixers x).cons 1 (by simp [D.mem_fixers])).card := (card_cons _).symm
    _ = _ := by
      rw [h]
      let e : {g // g ∈ (univ : Finset G).filter (fun g => g • x = x)} ≃
          MulAction.stabilizer G x := Equiv.subtypeEquivRight (fun g => by simp)
      rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

omit [Fintype G] in
theorem smul_eq_self_conj_iff (g a : G) (x : X) :
    (g * a * g⁻¹) • (g • x) = g • x ↔ a • x = x := by
  simp only [mul_smul, inv_smul_smul, smul_left_cancel_iff]

omit [Fintype G] in
theorem points_card_conjugate (g a : G) :
    (D.points (g * a * g⁻¹)).card = (D.points a).card := by
  symm
  apply card_equiv (MulAction.toPerm g)
  intro x
  rw [MulAction.toPerm_apply, D.mem_points, D.mem_points, smul_eq_self_conj_iff]
  have e : (g * a * g⁻¹ = 1) ↔ a = 1 := by
    rw [← MulAut.conj_apply, ← (MulAut.conj g).map_one,
      (MulAut.conj g).injective.eq_iff]
    simp only [map_one]
  simp only [ne_eq, e]

theorem fixers_card_smul (g : G) (x : X) : (D.fixers (g • x)).card = (D.fixers x).card := by
  symm
  apply card_equiv (MulAut.conj g).toEquiv
  intro a
  rw [D.mem_fixers, D.mem_fixers]
  change (a ≠ 1 ∧ a • x = x) ↔
    g * a * g⁻¹ ≠ 1 ∧ (g * a * g⁻¹) • (g • x) = g • x
  rw [smul_eq_self_conj_iff]
  have e : (g * a * g⁻¹ = 1) ↔ a = 1 := by
    rw [← MulAut.conj_apply, ← (MulAut.conj g).map_one,
      (MulAut.conj g).injective.eq_iff]
    simp only [map_one]
  simp only [ne_eq, e]

theorem single_fixers_card_smul (g : G) (x : X) :
    (D.singleFixers (g • x)).card = (D.singleFixers x).card := by
  symm
  apply card_equiv (MulAut.conj g).toEquiv
  intro a
  simp only [singleFixers, mem_filter, mem_univ, true_and]
  change (D.points a).card = 1 ∧ x ∈ D.points a ↔
    (D.points (g * a * g⁻¹)).card = 1 ∧ g • x ∈ D.points (g * a * g⁻¹)
  simp only [D.points_card_conjugate, D.mem_points, smul_eq_self_conj_iff]
  have e : (g * a * g⁻¹ = 1) ↔ a = 1 := by
    rw [← MulAut.conj_apply, ← (MulAut.conj g).map_one,
      (MulAut.conj g).injective.eq_iff]
    simp only [map_one]
  simp only [ne_eq, e]

theorem weight_smul (g : G) (x : X) : D.weight (g • x) = D.weight x := by
  simp only [weight, D.fixers_card_smul, D.single_fixers_card_smul]

/-- A finite orbit, even when the ambient space is infinite. -/
def orbitFinset (G : Type*) [Group G] [Fintype G] [MulAction G X] (x : X) : Finset X :=
  (univ : Finset G).image (· • x)

theorem mem_orbitFinset (x y : X) : y ∈ orbitFinset G x ↔ y ∈ MulAction.orbit G x := by
  simp [orbitFinset, MulAction.mem_orbit_iff]

theorem orbitFinset_subset_exceptional {x : X} (hx : x ∈ D.exceptional) :
    orbitFinset G x ⊆ D.exceptional := by
  obtain ⟨a, ha, hax⟩ := (D.mem_exceptional x).mp hx
  intro y hy
  obtain ⟨g, rfl⟩ := (MulAction.mem_orbit_iff.mp ((mem_orbitFinset _ _).mp hy))
  refine (D.mem_exceptional _).mpr ⟨(MulAut.conj g) a, ?_, ?_⟩
  · simpa only [map_one] using (MulAut.conj g).injective.ne ha
  · simpa only [MulAut.conj_apply, smul_eq_self_conj_iff] using hax

theorem orbitFinset_card_mul_stabilizer_card (x : X) :
    (orbitFinset G x).card * Nat.card (MulAction.stabilizer G x) = Fintype.card G := by
  have e : {y // y ∈ orbitFinset G x} ≃ MulAction.orbit G x :=
    Equiv.subtypeEquivRight (mem_orbitFinset _)
  have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G x)
  rw [Nat.card_prod, ← Nat.card_congr e, Nat.card_eq_fintype_card (α := G),
    Nat.card_eq_fintype_card (α := {y // y ∈ orbitFinset G x}), Fintype.card_coe] at h
  exact h

theorem orbit_sum_weight (x : X) :
    ∑ y ∈ orbitFinset G x, D.weight y = (orbitFinset G x).card * D.weight x := by
  calc
    _ = ∑ _y ∈ orbitFinset G x, D.weight x := by
      apply sum_congr rfl
      intro y hy
      obtain ⟨g, rfl⟩ := (MulAction.mem_orbit_iff.mp ((mem_orbitFinset _ _).mp hy))
      exact D.weight_smul g x
    _ = _ := by simp

theorem orbitFinset_nonempty (x : X) : (orbitFinset G x).Nonempty :=
  ⟨x, (mem_orbitFinset x x).2 (MulAction.mem_orbit_self x)⟩

theorem orbitFinset_disjoint {x y : X} (hy : y ∉ orbitFinset G x) :
    Disjoint (orbitFinset G x) (orbitFinset G y) := by
  rw [disjoint_left]
  intro z hz₁ hz₂
  have hx := MulAction.orbit_eq_iff.mpr ((mem_orbitFinset x z).mp hz₁)
  have hy' := MulAction.orbit_eq_iff.mpr ((mem_orbitFinset y z).mp hz₂)
  exact hy ((mem_orbitFinset x y).mpr ((hx.symm.trans hy').symm ▸ MulAction.mem_orbit_self y))

theorem exceptional_has_fixer {x : X} (hx : x ∈ D.exceptional) : 1 ≤ (D.fixers x).card := by
  obtain ⟨g, hg, hfix⟩ := (D.mem_exceptional x).mp hx
  exact card_pos.mpr ⟨g, (D.mem_fixers x g).mpr ⟨hg, hfix⟩⟩

theorem twice_orbit_weight_ge {x : X} (hx : x ∈ D.exceptional) :
    Fintype.card G ≤ 2 * ((orbitFinset G x).card * D.weight x) := by
  have hcard : Nat.card (MulAction.stabilizer G x) ≤ 2 * D.weight x := by
    have hh := D.exceptional_has_fixer hx
    rw [← D.fixers_card_add_one, weight]
    omega
  calc
    Fintype.card G = (orbitFinset G x).card * Nat.card (MulAction.stabilizer G x) :=
      (orbitFinset_card_mul_stabilizer_card x).symm
    _ ≤ (orbitFinset G x).card * (2 * D.weight x) := Nat.mul_le_mul_left _ hcard
    _ = _ := by ring

theorem orbit_weight_gt_of_two_single_fixers (x : X) (h : 2 ≤ (D.singleFixers x).card) :
    Fintype.card G < (orbitFinset G x).card * D.weight x := by
  have hcard : Nat.card (MulAction.stabilizer G x) < D.weight x := by
    rw [← D.fixers_card_add_one, weight]
    omega
  rw [← orbitFinset_card_mul_stabilizer_card x]
  exact Nat.mul_lt_mul_of_pos_left hcard (card_pos.mpr (orbitFinset_nonempty x))

/-- A heavy orbit leaves at most one other exceptional orbit. That second orbit
has no single-point fixers when their number is either zero or at least two. -/
theorem two_exceptional_orbits {o s : X} (ho : o ∈ D.exceptional) (hs : s ∈ D.exceptional)
    (hseparate : s ∉ orbitFinset G o) (hwild : 2 ≤ (D.singleFixers o).card)
    (hodd : (D.singleFixers s).card = 0 ∨ 2 ≤ (D.singleFixers s).card) :
    D.exceptional = orbitFinset G o ∪ orbitFinset G s ∧ (D.singleFixers s).card = 0 := by
  let O := orbitFinset G o
  let S := orbitFinset G s
  have hdis : Disjoint O S := orbitFinset_disjoint hseparate
  have hsub : O ∪ S ⊆ D.exceptional :=
    union_subset (D.orbitFinset_subset_exceptional ho) (D.orbitFinset_subset_exceptional hs)
  have htotal := D.fixed_point_incidence_count
  have hsumO := D.orbit_sum_weight o
  have hsumS := D.orbit_sum_weight s
  have hheavy := D.orbit_weight_gt_of_two_single_fixers o hwild
  have hhalf := D.twice_orbit_weight_ge hs
  have htwo := sum_le_sum_of_subset (f := D.weight) hsub
  rw [sum_union hdis, hsumO, hsumS, htotal] at htwo
  refine ⟨?_, hodd.resolve_right (fun h => ?_)⟩
  · apply le_antisymm _ hsub
    intro x hx
    by_contra h
    have hxO : x ∉ O := fun hxO => h (mem_union_left S hxO)
    have hxS : x ∉ S := fun hxS => h (mem_union_right O hxS)
    have hdis' : Disjoint (O ∪ S) (orbitFinset G x) :=
      disjoint_union_left.mpr ⟨orbitFinset_disjoint hxO, orbitFinset_disjoint hxS⟩
    have hthree := sum_le_sum_of_subset (f := D.weight)
      (union_subset hsub (D.orbitFinset_subset_exceptional hx))
    rw [sum_union hdis', sum_union hdis, hsumO, hsumS, D.orbit_sum_weight x, htotal] at hthree
    have hxhalf := D.twice_orbit_weight_ge hx
    omega
  · have hheavy' := D.orbit_weight_gt_of_two_single_fixers s h
    omega

/-- In the two-orbit situation, the subgroup of the heavy stabilizer that fixes
the second point is too large to be disjoint from its translation kernel. This
is the integer form of the comparison of d and m in the incidence argument. -/
theorem heavy_stabilizer_card_lt {o s : X} (ho : o ∈ D.exceptional) (hs : s ∈ D.exceptional)
    (hseparate : s ∉ orbitFinset G o) (hmove : 1 < (orbitFinset G o).card)
    (hwild : 2 ≤ (D.singleFixers o).card)
    (hodd : (D.singleFixers s).card = 0 ∨ 2 ≤ (D.singleFixers s).card) :
    Nat.card (MulAction.stabilizer G o) <
      ((D.singleFixers o).card + 1) * Nat.card (MulAction.stabilizer G s) := by
  obtain ⟨hcover, htame⟩ := D.two_exceptional_orbits ho hs hseparate hwild hodd
  have e := D.fixed_point_incidence_count
  nth_rewrite 1 [hcover] at e
  rw [sum_union (orbitFinset_disjoint hseparate), D.orbit_sum_weight o, D.orbit_sum_weight s,
    weight, weight, htame, add_zero] at e
  let co := (orbitFinset G o).card
  let cs := (orbitFinset G s).card
  let fo := (D.fixers o).card
  let fs := (D.fixers s).card
  let a := (D.singleFixers o).card
  let N := Fintype.card G
  have hco : co * (fo + 1) = N := by
    dsimp [co, fo, N]
    rw [D.fixers_card_add_one, orbitFinset_card_mul_stabilizer_card]
  have hcs : cs * (fs + 1) = N := by
    dsimp [cs, fs, N]
    rw [D.fixers_card_add_one, orbitFinset_card_mul_stabilizer_card]
  change co * (fo + a) + cs * fs = 2 * (N - 1) at e
  have hN : 1 ≤ N := Fintype.card_pos
  have hcs_lt : cs < co * (a + 1) := by
    rw [Nat.mul_add] at hco hcs e ⊢
    simp only [mul_one] at hco hcs ⊢
    change 1 < co at hmove
    omega
  rw [← D.fixers_card_add_one o, ← D.fixers_card_add_one s]
  change fo + 1 < (a + 1) * (fs + 1)
  by_contra! h
  have hle := Nat.mul_le_mul_left co h
  have hlt := Nat.mul_lt_mul_of_pos_right hcs_lt (show 0 < fs + 1 by omega)
  rw [hcs] at hlt
  rw [← mul_assoc] at hle
  omega

/-- Choose one representative from each orbit in the finite exceptional set. -/
theorem exists_exceptional_orbit_representatives :
    ∃ R : Finset X, R.biUnion (orbitFinset G) = D.exceptional ∧
      (R : Set X).PairwiseDisjoint (orbitFinset G) := by
  let orbits := D.exceptional.image (orbitFinset G)
  have ex (O : ↥orbits) : ∃ x, x ∈ D.exceptional ∧ orbitFinset G x = O.val :=
    mem_image.mp O.property
  let chooseRepresentative (O : ↥orbits) : X := Classical.choose (ex O)
  have hrep (O : ↥orbits) :
      chooseRepresentative O ∈ D.exceptional ∧ orbitFinset G (chooseRepresentative O) = O.val :=
    Classical.choose_spec (ex O)
  let R := orbits.attach.image chooseRepresentative
  have hm (x : X) : x ∈ R ↔ ∃ O : ↥orbits, chooseRepresentative O = x := by
    simp [R]
  refine ⟨R, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨y, hy, hxy⟩ := mem_biUnion.mp hx
      obtain ⟨O, rfl⟩ := (hm y).mp hy
      exact D.orbitFinset_subset_exceptional (hrep O).1 hxy
    · intro hx
      let O : ↥orbits := ⟨orbitFinset G x, mem_image.mpr ⟨x, hx, rfl⟩⟩
      refine mem_biUnion.mpr ⟨chooseRepresentative O, (hm _).mpr ⟨O, rfl⟩, ?_⟩
      rw [(hrep O).2]
      exact (mem_orbitFinset x x).mpr (MulAction.mem_orbit_self x)
  · intro x hx y hy hne
    obtain ⟨O, rfl⟩ := (hm x).mp hx
    obtain ⟨P, rfl⟩ := (hm y).mp hy
    apply orbitFinset_disjoint
    intro h
    have e : orbitFinset G (chooseRepresentative P) = orbitFinset G (chooseRepresentative O) := by
      ext z
      simp only [mem_orbitFinset]
      rw [MulAction.orbit_eq_iff.mpr ((mem_orbitFinset _ _).mp h)]
    rw [(hrep P).2, (hrep O).2] at e
    exact hne (congrArg chooseRepresentative (Subtype.ext e.symm))

/-- The rational orbit-incidence identity, with u equal to one plus the
single-point fixer count and u*m equal to the stabilizer order. -/
theorem normalized_orbit_incidence_identity (R : Finset X)
    (hcover : R.biUnion (orbitFinset G) = D.exceptional)
    (hdis : (R : Set X).PairwiseDisjoint (orbitFinset G)) :
    ∑ x ∈ R, (1 + (((D.singleFixers x).card : ℚ) - 1) /
      (Nat.card (MulAction.stabilizer G x) : ℚ)) = 2 - 2 / (Fintype.card G : ℚ) := by
  have hs : ∑ x ∈ R, ((orbitFinset G x).card * D.weight x) = 2 * (Fintype.card G - 1) := by
    simp_rw [← D.orbit_sum_weight]
    rw [← sum_biUnion hdis, hcover, D.fixed_point_incidence_count]
  have hN : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have heq (x : X) :
      (1 + (((D.singleFixers x).card : ℚ) - 1) / (Nat.card (MulAction.stabilizer G x) : ℚ)) =
      (((orbitFinset G x).card * D.weight x : ℕ) : ℚ) / (Fintype.card G : ℚ) := by
    have ht : (Nat.card (MulAction.stabilizer G x) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.card_pos.ne'
    have hn : ((orbitFinset G x).card : ℚ) * (Nat.card (MulAction.stabilizer G x) : ℚ) =
        (Fintype.card G : ℚ) := by exact_mod_cast orbitFinset_card_mul_stabilizer_card x
    have h₁ : (Nat.card (MulAction.stabilizer G x) : ℚ) = ((D.fixers x).card : ℚ) + 1 := by
      exact_mod_cast (D.fixers_card_add_one x).symm
    have hw : (D.weight x : ℚ) = (Nat.card (MulAction.stabilizer G x) : ℚ) +
        ((D.singleFixers x).card : ℚ) - 1 := by
      rw [h₁, weight, Nat.cast_add]; ring
    rw [Nat.cast_mul, hw, ← hn]
    have hc : ((orbitFinset G x).card : ℚ) ≠ 0 := by
      exact_mod_cast (orbitFinset_nonempty x).card_pos.ne'
    field_simp
    ring
  simp_rw [heq, ← Finset.sum_div]
  rw [← Nat.cast_sum, hs, Nat.cast_mul, Nat.cast_sub (show 1 ≤ Fintype.card G from Fintype.card_pos)]
  push_cast
  field_simp


omit [Fintype G] in
theorem points_eq_pair_of_two_mem {g : G} {o s : X} (hne : o ≠ s)
    (ho : o ∈ D.points g) (hs : s ∈ D.points g) : D.points g = {o, s} := by
  have hle : (D.points g).card ≤ 2 := by
    rcases D.card_points g ((D.mem_points _ _).mp ho).1 with h | h <;> omega
  have hsub : {o, s} ⊆ D.points g :=
    fun x hx => by
      rcases mem_insert.mp hx with rfl | hx
      · exact ho
      · obtain rfl : x = s := mem_singleton.mp hx
        exact hs
  symm
  apply eq_of_subset_of_card_le hsub
  simpa only [card_pair hne] using hle

omit [Fintype G] in
theorem stabilizer_le_of_commutes {U : G} {o s : X}
    (hU : D.points U = {o, s}) (hne : o ≠ s)
    (hcomm : ∀ g : MulAction.stabilizer G s, Commute U (g : G)) :
    MulAction.stabilizer G s ≤ MulAction.stabilizer G o := by
  have hUo : o ∈ D.points U := by rw [hU]; exact mem_insert_self _ _
  have hU₀ := ((D.mem_points _ _).mp hUo).1
  have hUo' := ((D.mem_points _ _).mp hUo).2
  intro g hg
  have e : U • (g • o) = g • o := by
    rw [← mul_smul, (hcomm ⟨g, hg⟩).eq, mul_smul, hUo']
  have hgU := (D.mem_points U (g • o)).2 ⟨hU₀, e⟩
  rw [hU, mem_insert, mem_singleton] at hgU
  rcases hgU with h | h
  · exact h
  · exact False.elim (hne ((MulAction.toPerm g).injective (h.trans hg.symm)))

theorem kernel_card_add_one {T : Subgroup G} {x : X}
    (hT : ∀ g : G, g ∈ T ↔ g = 1 ∨ g ∈ D.singleFixers x) :
    Nat.card T = (D.singleFixers x).card + 1 := by
  have h₁ : (1 : G) ∉ D.singleFixers x := by
    simp [singleFixers, D.points_one]
  let e : {g // g ∈ (D.singleFixers x).cons 1 h₁} ≃ T :=
    Equiv.subtypeEquivRight (fun g => by simp only [mem_cons, hT])
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, card_cons]

theorem kernel_mul_stabilizer_card_le {T : Subgroup G} {o s : X} (hne : o ≠ s)
    (hT : ∀ g : G, g ∈ T ↔ g = 1 ∨ g ∈ D.singleFixers o)
    (hS : MulAction.stabilizer G s ≤ MulAction.stabilizer G o) :
    ((D.singleFixers o).card + 1) * Nat.card (MulAction.stabilizer G s) ≤
      Nat.card (MulAction.stabilizer G o) := by
  have hsub : T ≤ MulAction.stabilizer G o := by
    intro g hg
    rcases (hT g).mp hg with rfl | h
    · exact (MulAction.stabilizer G o).one_mem
    · exact ((D.mem_points _ _).mp ((mem_filter.mp h).2.2)).2
  have htrivial {g : G} (hg : g ∈ T) (hs : g ∈ MulAction.stabilizer G s) : g = 1 := by
    rcases (hT g).mp hg with h | h
    · exact h
    · obtain ⟨hc, ho⟩ := (mem_filter.mp h).2
      have h₀ := ((D.mem_points _ _).mp ho).1
      have hs' := (D.mem_points g s).mpr ⟨h₀, hs⟩
      rw [D.points_eq_pair_of_two_mem hne ho hs', card_pair hne] at hc
      omega
  let f : T × MulAction.stabilizer G s → MulAction.stabilizer G o := fun A =>
    ⟨(A.1 : G) * (A.2 : G), (MulAction.stabilizer G o).mul_mem (hsub A.1.2) (hS A.2.2)⟩
  have hf : Function.Injective f := by
    intro A B h
    have e : (A.1 : G) * (A.2 : G) = (B.1 : G) * (B.2 : G) :=
      congrArg Subtype.val h
    have e' : (A.1 : G)⁻¹ * (B.1 : G) = (A.2 : G) * (B.2 : G)⁻¹ := by
      apply (eq_mul_inv_iff_mul_eq).2
      rw [mul_assoc, ← e, inv_mul_cancel_left]
    have hk := htrivial (T.mul_mem (T.inv_mem A.1.2) B.1.2) (e'.symm ▸
      (show (A.2 : G) * (B.2 : G)⁻¹ ∈ MulAction.stabilizer G s from
        (MulAction.stabilizer G s).mul_mem A.2.2 ((MulAction.stabilizer G s).inv_mem B.2.2)))
    have eA : (A.1 : G) = (B.1 : G) := by
      simpa [← mul_assoc] using (congrArg ((A.1 : G) * ·) hk).symm
    refine Prod.ext (Subtype.ext eA) (Subtype.ext ?_)
    rw [eA] at e
    exact mul_left_cancel e
  have e := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, D.kernel_card_add_one hT] at e
  exact e

/-- The fixed-point count rules out translations in the first stabilizer.
The local hypotheses express the affine structure of point stabilizers. -/
theorem no_single_fixers_of_two_fixed_points {o s : X} {U : G} (T : Subgroup G)
    (hU : D.points U = {o, s}) (hne : o ≠ s) (hmove : 1 < (orbitFinset G o).card)
    (hseparate : s ∉ orbitFinset G o)
    (hodd : ∀ x, (D.singleFixers x).card = 0 ∨ 2 ≤ (D.singleFixers x).card)
    (hT : ∀ g : G, g ∈ T ↔ g = 1 ∨ g ∈ D.singleFixers o)
    (hcomm : (D.singleFixers s).card = 0 → ∀ g : MulAction.stabilizer G s,
      Commute U (g : G)) : (D.singleFixers o).card = 0 := by
  have ho : o ∈ D.exceptional := D.points_subset_exceptional U (by rw [hU]; simp)
  have hs : s ∈ D.exceptional := D.points_subset_exceptional U (by rw [hU]; simp)
  by_contra hwild
  have hwild' := (hodd o).resolve_left hwild
  have htame := (D.two_exceptional_orbits ho hs hseparate hwild' (hodd s)).2
  have hS := D.stabilizer_le_of_commutes hU hne (hcomm htame)
  exact (not_lt_of_ge (D.kernel_mul_stabilizer_card_le hne hT hS))
    (D.heavy_stabilizer_card_lt ho hs hseparate hmove hwild' (hodd s))

end

end FiniteFixedPoints
end Littlewood
