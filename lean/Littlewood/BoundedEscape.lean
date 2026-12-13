import Littlewood.Escape

namespace Littlewood

noncomputable section

open Polynomial PowerSeries

variable {F : Type*} [Field F]

/-- An outgoing edge returns `none` when its constant coordinate vanishes.
This covers both the zero numerator and the point at infinity. -/
def finiteSlopeStep (σ : F ≃+* F) (p : ℕ) (T : F[X]) (s : F) (r : Fin p) : Option F :=
  (step σ (column p T r.val) (column p T ((r.val : ℤ) - 1)) (some (some s))).join

theorem state_join_eq_none_iff (v : F × F) : (state v).join = none ↔ v.1 = 0 := by
  by_cases h₁ : v.1 = 0 <;> by_cases h₂ : v.2 = 0 <;> simp [state, h₁, h₂]

theorem coeff_zero_linear_section (h : F⟦X⟧) (h₀ : constantCoeff h = 1) (v : F × F) :
    coeff 0 (linearNumerator v * h) = v.1 := by
  rw [coeff_zero_eq_constantCoeff_apply, map_mul, h₀, mul_one]
  simp [linearNumerator]

theorem runWord_none {S D : Type*} (f : S → D → Option S) (w : List D) :
    runWord f none w = none := by
  induction w with
  | nil => rfl
  | cons r w ih => exact ih

/-- Absorbing success records a zero coefficient at some prefix. The full
word may have digits following the first zero constant coordinate. -/
theorem digit_run_failure_iff_prefix {p : ℕ} [Fact p.Prime] [CharP F p] [Finite F]
    {T : F[X]} (hd : T.natDegree + 2 ≤ 2 * p) {h : F⟦X⟧} (h₀ : constantCoeff h = 1)
    (hfix : h = (T : F⟦X⟧) * h ^ p) (w : List (Fin p)) (v : F × F) :
    let σ := frobeniusEquiv F p
    runWord (finiteSlopeStep σ.symm p T) (state v).join w = none ↔
      ∃ u z : List (Fin p), w = u ++ z ∧
        coeff 0 (digitSections σ p (u.map Fin.val) (linearNumerator v * h)) = 0 := by
  let σ := frobeniusEquiv F p
  dsimp only
  change runWord (finiteSlopeStep σ.symm p T) (state v).join w = none ↔ _
  induction w generalizing v with
  | nil =>
    rw [show runWord (finiteSlopeStep σ.symm p T) (state v).join [] = (state v).join from rfl,
      state_join_eq_none_iff]
    constructor
    · intro e
      exact ⟨[], [], rfl, (coeff_zero_linear_section h h₀ v).trans e⟩
    · rintro ⟨u, z, he, hz⟩
      have hu : u = [] := (List.append_eq_nil_iff.mp he.symm).1
      subst u
      exact (coeff_zero_linear_section h h₀ v).symm.trans hz
  | cons r w ih =>
    by_cases hv : v.1 = 0
    · rw [(state_join_eq_none_iff v).mpr hv, runWord_none]
      exact ⟨fun _ => ⟨[], r :: w, rfl, (coeff_zero_linear_section h h₀ v).trans hv⟩, fun _ => rfl⟩
    · let u := transport σ.symm (column p T r.val) (column p T ((r.val : ℤ) - 1)) v
      have hstep : finiteSlopeStep σ.symm p T (v.2 / v.1) r = (state u).join := by
        unfold finiteSlopeStep
        rw [← show state v = some (some (v.2 / v.1)) by simp [state, hv], step_state]
      have hrun : runWord (finiteSlopeStep σ.symm p T) (state v).join (r :: w) =
          runWord (finiteSlopeStep σ.symm p T) (state u).join w := by
        rw [show state v = some (some (v.2 / v.1)) by simp [state, hv]]
        change runWord _ (finiteSlopeStep σ.symm p T (v.2 / v.1) r) w = _
        rw [hstep]
      have hsection : cartier σ p r.val (linearNumerator v * h) = linearNumerator u * h :=
        cartier_linear_section r.isLt hd hfix v
      rw [hrun, ih u]
      constructor
      · rintro ⟨pre, tail, he, hz⟩
        refine ⟨r :: pre, tail, congrArg (List.cons r) he, ?_⟩
        change coeff 0 (digitSections σ p (pre.map Fin.val)
          (cartier σ p r.val (linearNumerator v * h))) = 0
        rwa [hsection]
      · rintro ⟨pre, tail, he, hz⟩
        cases pre with
        | nil => exact (hv ((coeff_zero_linear_section h h₀ v).symm.trans hz)).elim
        | cons j pre =>
          obtain ⟨rfl, he'⟩ := List.cons.inj he
          refine ⟨pre, tail, he', ?_⟩
          change coeff 0 (digitSections σ p (pre.map Fin.val)
            (cartier σ p r.val (linearNumerator v * h))) = 0 at hz
          rwa [hsection] at hz

theorem exists_fin_digit_word {p : ℕ} (hp : 1 < p) (n : ℕ) :
    ∃ w : List (Fin p), digitValue p (w.map Fin.val) = n := by
  have he (rs : List ℕ) : digitValue p rs = Nat.ofDigits p rs := by
    induction rs with
    | nil => rfl
    | cons r rs ih => simp [digitValue, Nat.ofDigits, ih]
  let w := (Nat.digits p n).attach.map fun r => (⟨r.val, Nat.digits_lt_base hp r.property⟩ : Fin p)
  refine ⟨w, ?_⟩
  rw [he, show w.map Fin.val = Nat.digits p n by simp [w, List.map_map, Function.comp_def], Nat.ofDigits_digits]

theorem distinguished_quartic_bounded_escape {p : ℕ} [Fact p.Prime] [CharP F p] [Fintype F]
    (hp : Odd p) (A B : F) (hA : A ≠ 0) (hB : B ≠ 0) (hR : resultant A B ≠ 0)
    (h : F⟦X⟧) (h₀ : constantCoeff h = 1) (hD : (quartic A B : F⟦X⟧) * h ^ 2 = 1) :
    ∃ n : ℕ, 2 ≤ n ∧ n < p ^ (Fintype.card F + 1) ∧
      coeff n (distinguishedNumerator A * h) = 0 := by
  let T := digitPolynomial p A B
  let σ := frobeniusEquiv F p
  let g := distinguishedNumerator A * h
  let w (r : Fin p) := (σ.symm (initialColumn p T A r.val).1, σ.symm (initialColumn p T A r.val).2)
  have hp₂ := (Fact.out : p.Prime).two_le
  have hp₃ : 3 ≤ p := by obtain ⟨k, hk⟩ := hp; omega
  have ht : (2 : F) ≠ 0 := by
    intro e
    exact (show ¬ p ≤ 2 by omega) (Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff F p 2).mp e))
  have hd : T.natDegree + 2 ≤ 2 * p := by
    change (digitPolynomial p A B).natDegree + 2 ≤ 2 * p
    rw [digitPolynomial_natDegree p hp A B hA]
    omega
  have hfix : h = (T : F⟦X⟧) * h ^ p := by
    simpa only [T, digitPolynomial, Polynomial.coe_pow] using inverse_square_root_cartier_form _ h hp hD
  have hsection (r : Fin p) (hr : 0 < r.val) :
      cartier σ p r.val g = linearNumerator (w r) * h := cartier_first_section r.isLt hr hd hfix A
  have hcert (r : Fin p) (hr : 0 < r.val) (u : List (Fin p)) (hlen : u.length ≤ Fintype.card F)
      (hz : coeff 0 (digitSections σ p (u.map Fin.val) (linearNumerator (w r) * h)) = 0) :
      ∃ n : ℕ, 2 ≤ n ∧ n < p ^ (Fintype.card F + 1) ∧ coeff n g = 0 := by
    let rs := (r :: u).map Fin.val
    let n := digitValue p rs
    have hcoeff : coeff 0 (digitSections σ p rs g) = 0 := by
      change coeff 0 (digitSections σ p (u.map Fin.val) (cartier σ p r.val g)) = 0
      rwa [hsection r hr]
    rw [coeff_digitSections, mul_zero, zero_add, ← map_zero (σ.symm ^ rs.length),
      (σ.symm ^ rs.length).injective.eq_iff] at hcoeff
    have hlt : n < p ^ rs.length := digitValue_lt_pow rs (by
      intro j hj
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
      exact i.isLt)
    have hlen' : rs.length ≤ Fintype.card F + 1 := by simpa [rs] using hlen
    have hge : 2 ≤ n := by
      obtain ⟨e₀, e₁⟩ := distinguished_initial_coefficients ht h₀ hD
      by_contra! e
      rcases (show n = 0 ∨ n = 1 by omega) with e' | e'
      · change coeff n (distinguishedNumerator A * h) = 0 at hcoeff
        rw [e', e₀] at hcoeff
        exact one_ne_zero hcoeff
      · change coeff n (distinguishedNumerator A * h) = 0 at hcoeff
        rw [e', e₁] at hcoeff
        exact ht hcoeff
    exact ⟨n, hge, hlt.trans_le (Nat.pow_le_pow_right (by omega) hlen'), hcoeff⟩
  obtain ⟨r₀, n₀, hr₀, hrp, he⟩ := quartic_first_section_escape hp A B hA hB hR h hD
  let r : Fin p := ⟨r₀, hrp⟩
  by_cases hi : (state (w r)).join = none
  · exact hcert r hr₀ [] (by simp) ((coeff_zero_linear_section h h₀ _).trans
      ((state_join_eq_none_iff _).mp hi))
  · let S : Set F := {s | ∃ j : Fin p, 0 < j.val ∧ (state (w j)).join = some s}
    have hex : ∃ s ∈ S, ∃ u, runWord (finiteSlopeStep σ.symm p T) (some s) u = none := by
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hi
      obtain ⟨u, hu⟩ := exists_fin_digit_word (by omega : 1 < p) n₀
      refine ⟨s, ⟨r, hr₀, hs⟩, u, ?_⟩
      rw [← hs]
      apply (digit_run_failure_iff_prefix hd h₀ hfix u (w r)).mpr
      refine ⟨u, [], by simp, ?_⟩
      rw [← hsection r hr₀, coeff_digitSections, mul_zero, zero_add, hu, coeff_cartier]
      change (σ.symm ^ (u.map Fin.val).length) (σ.symm (coeff (p * n₀ + r₀) g)) = 0
      rw [he, map_zero, map_zero]
    obtain ⟨s, ⟨j, hj, hjs⟩, u, hu, hlen⟩ := short_successful_word (finiteSlopeStep σ.symm p T) S hex
    rw [← hjs] at hu
    obtain ⟨pre, tail, hpre, hz⟩ := (digit_run_failure_iff_prefix hd h₀ hfix u (w j)).mp hu
    apply hcert j hj pre _ hz
    rw [hpre, List.length_append] at hlen
    omega

end
end Littlewood
