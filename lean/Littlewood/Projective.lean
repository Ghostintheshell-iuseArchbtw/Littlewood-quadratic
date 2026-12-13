import Mathlib

namespace Littlewood
noncomputable section
open scoped Classical

variable {F : Type*} [Field F]

/-- The zero numerator is distinct from every projective point. Within a point,
`none` is infinity and `some s` is the slope `b/a = s`. -/
abbrev State (F : Type*) := Option (Option F)

def state (v : F × F) : State F :=
  if v.1 = 0 then
    if v.2 = 0 then none else some none
  else some (some (v.2 / v.1))

def representative : State F → F × F
  | none => (0, 0)
  | some none => (0, 1)
  | some (some s) => (1, s)

def scale (c : F) (v : F × F) : F × F := (c * v.1, c * v.2)

def columnMap (u v x : F × F) : F × F :=
  (x.1 * u.1 + x.2 * v.1, x.1 * u.2 + x.2 * v.2)

def transport (σ : F ≃+* F) (u v x : F × F) : F × F :=
  let w := columnMap u v x
  (σ w.1, σ w.2)

theorem transport_scale (σ : F ≃+* F) (u v w : F × F) (c : F) :
    transport σ u v (scale c w) = scale (σ c) (transport σ u v w) := by
  ext <;> simp only [transport, columnMap, scale, map_mul, map_add] <;> ring

theorem state_scale (v : F × F) (c : F) (hc : c ≠ 0) : state (scale c v) = state v := by
  by_cases ha : v.1 = 0
  · simp [state, scale, ha, hc]
  · simp only [state, scale, mul_eq_zero, hc, ha, or_self, if_false]
    congr 2
    field_simp

theorem scale_constant_zero (v : F × F) (c : F) (hc : c ≠ 0) :
    (scale c v).1 = 0 ↔ v.1 = 0 := by
  simp [scale, hc]

theorem state_representative (s : State F) : state (representative s) = s := by
  rcases s with _ | (_ | s) <;> simp [state, representative]

theorem exists_scale_representative (v : F × F) :
    ∃ c : F, c ≠ 0 ∧ v = scale c (representative (state v)) := by
  rcases v with ⟨a, b⟩
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      exact ⟨1, one_ne_zero, by simp [state, representative, scale]⟩
    · exact ⟨b, hb, by simp [state, representative, scale, hb]⟩
  · refine ⟨a, ha, ?_⟩
    simp [state, representative, scale, ha, div_eq_mul_inv,
      mul_left_comm a b]

def step (σ : F ≃+* F) (u v : F × F) (s : State F) : State F :=
  state (transport σ u v (representative s))

theorem step_state (σ : F ≃+* F) (u v w : F × F) :
    step σ u v (state w) = state (transport σ u v w) := by
  obtain ⟨c, hc, hw⟩ := exists_scale_representative w
  have e := congrArg (transport σ u v) hw
  rw [transport_scale] at e
  unfold step
  rw [e, state_scale _ _ (fun h => hc (σ.injective (h.trans (map_zero σ).symm)))]

theorem step_zero_slope (σ : F ≃+* F) (u v : F × F) :
    step σ u v (some (some 0)) = state (σ u.1, σ u.2) := by
  simp [step, transport, columnMap, representative]

theorem step_infinity (σ : F ≃+* F) (u v : F × F) :
    step σ u v (some none) = state (σ v.1, σ v.2) := by
  simp [step, transport, columnMap, representative]

def det (u v : F × F) : F := u.1 * v.2 - u.2 * v.1

theorem state_eq_of_det_zero (u v : F × F) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : det u v = 0) : state u = state v := by
  rcases u with ⟨a, b⟩
  rcases v with ⟨c, d⟩
  change a * d - b * c = 0 at h
  have e := sub_eq_zero.mp h
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := by
      intro hb
      apply hu
      simp [hb]
    have hc : c = 0 := (mul_eq_zero.mp (by simpa using e.symm : b * c = 0)).resolve_left hb
    subst c
    have hd : d ≠ 0 := by
      intro hd
      apply hv
      simp [hd]
    simp [state, hb, hd]
  · have hc : c ≠ 0 := by
      intro hc
      subst c
      have hd : d = 0 := (mul_eq_zero.mp (by simpa using e : a * d = 0)).resolve_left ha
      apply hv
      simp [hd]
    simp only [state, ha, hc, if_false, Option.some.injEq]
    rw [div_eq_div_iff ha hc, mul_comm d a, e]

theorem transport_injective (σ : F ≃+* F) (u v : F × F) (h : det u v ≠ 0) :
    Function.Injective (transport σ u v) := by
  intro a b hab
  have e₁ := σ.injective (congrArg Prod.fst hab)
  have e₂ := σ.injective (congrArg Prod.snd hab)
  change a.1 * u.1 + a.2 * v.1 = b.1 * u.1 + b.2 * v.1 at e₁
  change a.1 * u.2 + a.2 * v.2 = b.1 * u.2 + b.2 * v.2 at e₂
  have h₁ : (a.1 - b.1) * det u v = 0 := by
    unfold det
    linear_combination v.2 * e₁ - v.1 * e₂
  have h₂ : (a.2 - b.2) * det u v = 0 := by
    unfold det
    linear_combination u.1 * e₂ - u.2 * e₁
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right h))
    (sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right h))

theorem step_injective (σ : F ≃+* F) (u v : F × F) (h : det u v ≠ 0) :
    Function.Injective (step σ u v) := by
  intro a b hab
  let x := transport σ u v (representative a)
  let y := transport σ u v (representative b)
  obtain ⟨c, hc, hx⟩ := exists_scale_representative x
  obtain ⟨d, hd, hy⟩ := exists_scale_representative y
  change state x = state y at hab
  have hxy : x = scale (c / d) y := by
    rw [hx, hy, hab]
    ext <;> simp only [scale] <;> field_simp
  have eqRep : representative a = scale (σ.symm (c / d)) (representative b) := by
    apply transport_injective σ u v h
    rw [transport_scale, σ.apply_symm_apply]
    exact hxy
  have hscalar : σ.symm (c / d) ≠ 0 := by
    intro hz
    exact div_ne_zero hc hd (by simpa using congrArg σ hz)
  have hs := congrArg state eqRep
  rwa [state_representative, state_scale _ _ hscalar, state_representative] at hs

theorem mem_of_step_mem [Finite F] (σ : F ≃+* F) (u v : F × F)
    (h : det u v ≠ 0) {S : Set (State F)} (hS : Set.MapsTo (step σ u v) S S)
    {x : State F} (hx : step σ u v x ∈ S) : x ∈ S := by
  let f : S → S := fun a => ⟨step σ u v a, hS a.property⟩
  have hi := step_injective σ u v h
  have hf : Function.Injective f :=
    fun a b e => Subtype.ext (hi (congrArg Subtype.val e))
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective hf ⟨_, hx⟩
  have e : step σ u v (a : State F) = step σ u v x := congrArg Subtype.val ha
  exact (hi e) ▸ a.property

theorem zero_not_trapped [Finite F] (σ : F ≃+* F) (v : ℤ → F × F) (p : ℕ)
    (hp : 2 ≤ p) (S : Set (State F)) (hinf : some none ∉ S)
    (hzero : none ∉ S)
    (hfwd : ∀ r : ℤ, 0 ≤ r → r < p → Set.MapsTo (step σ (v r) (v (r - 1))) S S)
    (hlast : (v ((p : ℤ) - 1)).2 = 0)
    (hlead : (v ((p : ℤ) - 2)).2 ≠ 0) :
    some (some 0) ∉ S := by
  intro hz
  let r : ℤ := (p : ℤ) - 1
  have hr : 0 ≤ r ∧ r < p := by dsimp [r]; omega
  have hr' : 0 ≤ r - 1 ∧ r - 1 < p := by dsimp [r]; omega
  have hsv := hfwd r hr.1 hr.2 hz
  rw [step_zero_slope] at hsv
  have hxl : (v r).1 ≠ 0 := by
    intro h
    apply hzero
    simpa [state, h, hlast, r] using hsv
  have hd : det (v r) (v (r - 1)) ≠ 0 := by
    have e : r - 1 = (p : ℤ) - 2 := by dsimp [r]; omega
    simpa [det, hlast, r, e, show (p : ℤ) - 1 - 1 = (p : ℤ) - 2 by omega] using
      mul_ne_zero hxl hlead
  apply hinf
  apply mem_of_step_mem σ _ _ hd (hfwd r hr.1 hr.2)
  rw [step_infinity]
  simpa only [step_zero_slope] using hfwd (r - 1) hr'.1 hr'.2 hz

theorem state_eq_none_iff (v : F × F) : state v = none ↔ v = 0 := by
  cases v with
  | mk a b => by_cases ha : a = 0 <;> simp [state, ha]

theorem singular_column_mem (σ : F ≃+* F) (u v x : F × F)
    (h : det u v = 0) (hc : x = u ∨ x = v) (hx : x ≠ 0)
    {S : Set (State F)} (hS : Set.MapsTo (step σ u v) S S)
    (hne : S.Nonempty) (hzero : none ∉ S) :
    state (σ x.1, σ x.2) ∈ S := by
  obtain ⟨s, hs⟩ := hne
  have ht := hS hs
  unfold step at ht
  have hv : transport σ u v (representative s) ≠ 0 := by
    intro hz
    exact hzero ((state_eq_none_iff _).mpr hz ▸ ht)
  have hx' : (σ x.1, σ x.2) ≠ (0, 0) := by
    intro e
    apply hx
    exact Prod.ext (σ.injective ((congrArg Prod.fst e).trans (map_zero σ).symm))
      (σ.injective ((congrArg Prod.snd e).trans (map_zero σ).symm))
  have hd : det (transport σ u v (representative s)) (σ x.1, σ x.2) = 0 := by
    rcases hc with rfl | rfl
    · unfold det transport columnMap
      rw [← map_mul, ← map_mul, ← map_sub, ← map_zero σ]
      apply congrArg σ
      unfold det at h
      linear_combination -(representative s).2 * h
    · unfold det transport columnMap
      rw [← map_mul, ← map_mul, ← map_sub, ← map_zero σ]
      apply congrArg σ
      unfold det at h
      linear_combination (representative s).1 * h
  rwa [state_eq_of_det_zero _ _ hv hx' hd] at ht

theorem no_mixed_rank_invariant [Finite F] (σ : F ≃+* F) (v : ℤ → F × F) (p : ℕ)
    (S : Set (State F)) (hn : S.Nonempty) (hzero : none ∉ S) (hinf : some none ∉ S)
    (haxis : some (some 0) ∉ S)
    (hfwd : ∀ r : ℤ, 0 ≤ r → r < p → Set.MapsTo (step σ (v r) (v (r - 1))) S S)
    (hinv : ∃ r : ℤ, 0 ≤ r ∧ r < p ∧ det (v r) (v (r - 1)) ≠ 0)
    (hsing : ∃ r : ℤ, 0 ≤ r ∧ r < p ∧ det (v r) (v (r - 1)) = 0) : False := by
  have adj (r : ℤ) (hr : 0 ≤ r) (hrp : r + 1 < p) :
      det (v r) (v (r - 1)) = 0 ↔ det (v (r + 1)) (v r) = 0 := by
    have e : r + 1 - 1 = r := by omega
    have h₁ := hfwd r hr (by omega)
    have h₂ := hfwd (r + 1) (by omega) hrp
    rw [e] at h₂
    constructor
    · intro hd
      by_contra hd'
      have hv : v r ≠ 0 := by
        intro hz
        exact hd' (by simp [det, hz])
      have hm := singular_column_mem σ _ _ _ hd (Or.inl rfl) hv h₁ hn hzero
      apply hinf
      apply mem_of_step_mem σ _ _ hd' h₂
      rwa [step_infinity]
    · intro hd
      by_contra hd'
      have hv : v r ≠ 0 := by
        intro hz
        exact hd' (by simp [det, hz])
      have hm := singular_column_mem σ _ _ _ hd (Or.inr rfl) hv h₂ hn hzero
      apply haxis
      apply mem_of_step_mem σ _ _ hd' h₁
      rwa [step_zero_slope]
  have same (n : ℕ) (h : (n : ℤ) < p) :
      det (v n) (v ((n : ℤ) - 1)) = 0 ↔ det (v 0) (v (-1)) = 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast at h ⊢
      rw [add_sub_cancel_right]
      exact (adj n (by omega) h).symm.trans (ih (by omega))
  obtain ⟨r, hr, hrp, hri⟩ := hinv
  obtain ⟨s, hs, hsp, hss⟩ := hsing
  have er := Int.toNat_of_nonneg hr
  have es := Int.toNat_of_nonneg hs
  have a := same r.toNat (by simpa [er] using hrp)
  have b := same s.toNat (by simpa [es] using hsp)
  rw [er] at a
  rw [es] at b
  exact hri (a.mpr (b.mp hss))

/-- Composition is right-to-left. The shared second column transports to the
first axis; the first column determines the remaining two coordinates. -/
theorem overlap_transport (σ : F ≃+* F) (u v w : F × F) (a b x y : F)
    (h : w = columnMap u v (a, b)) :
    transport σ w u (x, y) = transport σ u v (a * x + y, b * x) := by
  subst w
  ext <;> simp only [transport, columnMap] <;> congr 1 <;> ring

theorem overlap_second_fixed_point (A a b : F) (ha : a ≠ 0) :
    columnMap (-A, 0) (a, b) (1, (b + A) / a) = scale b (1, (b + A) / a) := by
  apply Prod.ext
  · simp only [columnMap, scale, one_mul, mul_one]
    field_simp
    ring
  · simp [columnMap, scale, mul_comm]

end

end Littlewood
