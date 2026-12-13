import Littlewood.EscapeIndex

namespace Littlewood

noncomputable section

open Polynomial PowerSeries
open scoped Polynomial PowerSeries

variable {F : Type*} [Field F]

/-- Decode a nonzero first digit and a section word with zero constant
coefficient into an actual coefficient index, with the sharp word bound. -/
theorem quartic_section_index_certificate {p : ℕ} [Fact p.Prime] [CharP F p]
    [Fintype F] (hp : Odd p) (A B : F) (hA : A ≠ 0)
    (h : F⟦X⟧) (h₀ : constantCoeff h = 1) (hD : (quartic A B : F⟦X⟧) * h ^ 2 = 1)
    (r : Fin p) (hr : 0 < r.val) (u : List (Fin p)) (hlen : u.length ≤ Fintype.card F)
    (hz : coeff 0 (digitSections (frobeniusEquiv F p) p (u.map Fin.val)
      (linearNumerator (quarticSearchVector (frobeniusEquiv F p) p (digitPolynomial p A B) A r) * h)) = 0) :
    let n := digitValue p ((r :: u).map Fin.val)
    2 ≤ n ∧ n < p ^ (Fintype.card F + 1) ∧ coeff n (distinguishedNumerator A * h) = 0 := by
  let T := digitPolynomial p A B
  let σ := frobeniusEquiv F p
  let g := distinguishedNumerator A * h
  let w := quarticSearchVector σ p T A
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
  have hsection : cartier σ p r.val g = linearNumerator (w r) * h :=
    cartier_first_section r.isLt hr hd hfix A
  let rs := (r :: u).map Fin.val
  let n := digitValue p rs
  have hcoeff : coeff 0 (digitSections σ p rs g) = 0 := by
    change coeff 0 (digitSections σ p (u.map Fin.val) (cartier σ p r.val g)) = 0
    rwa [hsection]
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
  exact ⟨hge, hlt.trans_le (Nat.pow_le_pow_right (by omega) hlen'), hcoeff⟩

/-- The index-returning wrapper, instantiated at the quartic first
sections and finite slope transitions. The generic search is executable
with computable input tables; the abstract field instantiation uses
Mathlib's noncomputable field and Frobenius definitions. -/
def quarticEscapeIndex {p : ℕ} [Fact p.Prime] [CharP F p] [Fintype F] [DecidableEq F]
    (A B : F) : Option (ℕ × ℕ) :=
  let σ := frobeniusEquiv F p
  let T := digitPolynomial p A B
  escapeIndexSearch p (fun r => (state (quarticSearchVector σ p T A r)).join)
    (finiteSlopeStep σ.symm p T)

/-- End-to-end correctness of the index-returning algorithm.
The transition counter excludes the initial p-1 column evaluations.
No successful path is postulated: it follows from the quartic escape theorem. -/
theorem quarticEscapeIndex_correct {p : ℕ} [Fact p.Prime] [CharP F p]
    [Fintype F] [DecidableEq F]
    (hp : Odd p) (A B : F) (hA : A ≠ 0) (hB : B ≠ 0) (hR : resultant A B ≠ 0)
    (h : F⟦X⟧) (h₀ : constantCoeff h = 1) (hD : (quartic A B : F⟦X⟧) * h ^ 2 = 1) :
    ∃ n checks : ℕ, quarticEscapeIndex (p := p) A B = some (n, checks) ∧
      checks ≤ Fintype.card F * p ∧ 2 ≤ n ∧ n < p ^ (Fintype.card F + 1) ∧
      coeff n (distinguishedNumerator A * h) = 0 := by
  let T := digitPolynomial p A B
  let σ := frobeniusEquiv F p
  let w := quarticSearchVector σ p T A
  let first : Fin p → Option F := fun r => (state (w r)).join
  let f := finiteSlopeStep σ.symm p T
  let digits := List.finRange p
  let sections := (digits.filter (fun r => decide (0 < r.val))).map (fun r => (r, first r))
  let starts := sections.filterMap Prod.snd
  let fuel := starts.length + Fintype.card F * digits.length + 1
  let c := escapeSearchRun f digits fuel (escapeSearchInitial starts)
  have hstarts : starts = quarticSearchStarts σ p T A := by
    exact escapeIndexSearch_starts p first
  have hsections (a : Fin p × Option F) (ha : a ∈ sections) :
      0 < a.1.val ∧ a.2 = first a.1 := by
    change a ∈ (digits.filter (fun r => decide (0 < r.val))).map (fun r => (r, first r)) at ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    exact ⟨by simpa using (List.mem_filter.mp hr).2, rfl⟩
  have hmem (r : Fin p) (hr : 0 < r.val) : (r, first r) ∈ sections := by
    exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨by simp [digits], by simpa using hr⟩, rfl⟩
  have hd : T.natDegree + 2 ≤ 2 * p := by
    have hp₂ := (Fact.out : p.Prime).two_le
    change (digitPolynomial p A B).natDegree + 2 ≤ 2 * p
    rw [digitPolynomial_natDegree p hp A B hA]
    omega
  have hfix : h = (T : F⟦X⟧) * h ^ p := by
    simpa only [T, digitPolynomial, Polynomial.coe_pow] using inverse_square_root_cartier_form _ h hp hD
  have hcert := distinguished_quartic_certified_search hp A B hA hB hR h h₀ hD
  change (escapeSearchRun f digits
    ((quarticSearchStarts σ p T A).length + Fintype.card F * digits.length + 1)
    (escapeSearchInitial (quarticSearchStarts σ p T A))).checks ≤ Fintype.card F * p ∧ _ at hcert
  rw [← hstarts] at hcert
  have hmain : c.checks ≤ Fintype.card F * p := hcert.1
  have hchoice := hcert.2
  have hdef : quarticEscapeIndex (p := p) A B =
      match sections.find? (fun a => a.2.isNone) with
      | some a => some (a.1.val, 0)
      | none =>
        match escapeSearchResult c with
        | none => none
        | some (s, u) =>
          match sections.find? (fun a => decide (a.2 = some s)) with
          | none => none
          | some a => some (digitValue p ((a.1 :: u).map Fin.val), c.checks) := rfl
  cases he : sections.find? (fun a => a.2.isNone) with
  | some a =>
    obtain ⟨hr, ha⟩ := hsections a (List.mem_of_find?_eq_some he)
    have hz : a.2 = none := by simpa using List.find?_some he
    have hf : first a.1 = none := ha.symm.trans hz
    have e := quartic_section_index_certificate hp A B hA h h₀ hD a.1 hr [] (by simp)
      ((coeff_zero_linear_section h h₀ _).trans ((state_join_eq_none_iff _).mp hf))
    have e' : 2 ≤ a.1.val ∧ a.1.val < p ^ (Fintype.card F + 1) ∧
        coeff a.1.val (distinguishedNumerator A * h) = 0 := by
      simpa [digitValue] using e
    exact ⟨a.1.val, 0, by rw [hdef, he], Nat.zero_le _, e'⟩
  | none =>
    have hno (r : Fin p) (hr : 0 < r.val) : first r ≠ none := by
      intro e
      have hh := (List.find?_eq_none.mp he) (r, first r) (hmem r hr)
      simp [e] at hh
    rcases hchoice with ⟨r, hr, hz, _⟩ | ⟨s, u, r, pre, tail, hres, hr, hrs, hu, _⟩
    · exact (hno r hr hz).elim
    · have hv : escapeSearchResult c = some (s, u) := hres
      have hs : first r = some s := hrs
      have hex : ∃ a, sections.find? (fun a => decide (a.2 = some s)) = some a := by
        cases hj : sections.find? (fun a => decide (a.2 = some s)) with
        | some a => exact ⟨a, rfl⟩
        | none =>
          have hh := (List.find?_eq_none.mp hj) (r, first r) (hmem r hr)
          simp [hs] at hh
      obtain ⟨a, ha⟩ := hex
      obtain ⟨har, hae⟩ := hsections a (List.mem_of_find?_eq_some ha)
      have ha₂ : a.2 = some s := by simpa using List.find?_some ha
      have hfa : first a.1 = some s := hae.symm.trans ha₂
      obtain ⟨_, hrun, _⟩ := escapeSearch_result_sound f starts digits fuel s u hv
      have hfirst := escapeSearch_result_firstHit f starts digits fuel s u hv
      have hlen := escapeSearch_result_length f starts digits fuel s u hv
      change (state (w a.1)).join = some s at hfa
      rw [← hfa] at hrun hfirst
      have hz := first_hit_section_coefficient hd h₀ hfix (w a.1) u hrun hfirst
      have e := quartic_section_index_certificate hp A B hA h h₀ hD a.1 har u hlen hz
      exact ⟨digitValue p ((a.1 :: u).map Fin.val), c.checks,
        by simp only [hdef, he, hv, ha], hmain, e⟩

end
end Littlewood
