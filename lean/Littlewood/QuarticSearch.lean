import Littlewood.SearchCompleteness

namespace Littlewood

/-- Every queued word has length at most the number of expanded
states. This is preserved even if duplicate states are discarded. -/
def EscapeSearchLengthBound {S D : Type*} (c : EscapeSearchConfig S D) : Prop :=
  ∀ node ∈ c.queue, node.word.length ≤ c.seen.card

theorem escapeSearchInitial_length {S D : Type*} (initial : List S) :
    EscapeSearchLengthBound (escapeSearchInitial (D := D) initial) := by
  intro node hn
  change node ∈ initial.map (fun s => ⟨some s, s, []⟩) at hn
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hn
  simp [escapeSearchInitial]

theorem escapeSearchAdvance_length {S D : Type*} [DecidableEq S]
    (step : S → D → Option S) (digits : List D) (c : EscapeSearchConfig S D)
    (h : EscapeSearchLengthBound c) :
    EscapeSearchLengthBound (escapeSearchAdvance step digits c) := by
  rcases c with ⟨queue, seen, checks⟩
  cases queue with
  | nil => exact h
  | cons node tail =>
    cases he : node.current with
    | none => simpa [escapeSearchAdvance, he] using h
    | some s =>
      by_cases hs : s ∈ seen
      · intro a ha
        have ht : a ∈ tail := by simpa [escapeSearchAdvance, he, hs] using ha
        simpa [escapeSearchAdvance, he, hs] using h a (List.mem_cons_of_mem _ ht)
      · intro a ha
        have ht : a ∈ tail ++ escapeSearchChildren step digits s node := by
          simpa [escapeSearchAdvance, he, hs] using ha
        have hc : (escapeSearchAdvance step digits ⟨node :: tail, seen, checks⟩).seen.card =
            seen.card + 1 := by simp [escapeSearchAdvance, he, hs, Finset.card_insert_of_notMem hs]
        rw [hc]
        rcases List.mem_append.mp ht with ht | ht
        · have hb := h a (List.mem_cons_of_mem _ ht)
          change a.word.length ≤ seen.card at hb
          omega
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
          have hb := h node (by simp)
          change node.word.length ≤ seen.card at hb
          simp only [List.length_append, List.length_singleton]
          omega

theorem escapeSearchRun_length {S D : Type*} [DecidableEq S]
    (step : S → D → Option S) (digits : List D) (fuel : ℕ)
    (c : EscapeSearchConfig S D) (h : EscapeSearchLengthBound c) :
    EscapeSearchLengthBound (escapeSearchRun step digits fuel c) := by
  induction fuel generalizing c with
  | zero => exact h
  | succ fuel ih => exact ih _ (escapeSearchAdvance_length step digits c h)

theorem escapeSearch_result_length {S D : Type*} [Fintype S] [DecidableEq S]
    (step : S → D → Option S) (initial : List S) (digits : List D) (fuel : ℕ)
    (s : S) (w : List D)
    (h : escapeSearchResult (escapeSearchRun step digits fuel
      (escapeSearchInitial initial)) = some (s, w)) :
    w.length ≤ Fintype.card S := by
  let c := escapeSearchRun step digits fuel (escapeSearchInitial initial)
  have hl : EscapeSearchLengthBound c :=
    escapeSearchRun_length step digits fuel _ (escapeSearchInitial_length initial)
  change escapeSearchResult c = some (s, w) at h
  cases hq : c.queue with
  | nil => simp [escapeSearchResult, hq] at h
  | cons node tail =>
    cases he : node.current with
    | some t => simp [escapeSearchResult, hq, he] at h
    | none =>
      have ee : (node.origin, node.word) = (s, w) := by
        simpa [escapeSearchResult, hq, he] using h
      obtain ⟨_, hw⟩ := Prod.mk.inj ee
      have hn := hl node (by rw [hq]; simp)
      rw [hw] at hn
      exact hn.trans (Finset.card_le_univ _)

noncomputable section

open Polynomial PowerSeries

variable {F : Type*} [Field F]

/-- Initial vectors after taking a nonzero first digit. -/
def quarticSearchVector (σ : F ≃+* F) (p : ℕ) (T : F[X]) (A : F)
    (r : Fin p) : F × F :=
  (σ.symm (initialColumn p T A r.val).1, σ.symm (initialColumn p T A r.val).2)

/-- Enumerate live initial slopes, retaining all nonzero first digits.
Immediate successful vectors are handled separately. -/
def quarticSearchStarts (σ : F ≃+* F) (p : ℕ) (T : F[X]) (A : F) : List F :=
  (List.finRange p).filterMap (fun r =>
    if 0 < r.val then (state (quarticSearchVector σ p T A r)).join else none)

theorem quarticSearchStarts_mem (σ : F ≃+* F) (p : ℕ) (T : F[X]) (A s : F) :
    s ∈ quarticSearchStarts σ p T A ↔
      ∃ r : Fin p, 0 < r.val ∧ (state (quarticSearchVector σ p T A r)).join = some s := by
  unfold quarticSearchStarts
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, he⟩
    by_cases h : 0 < r.val
    · exact ⟨r, h, by simpa [h] using he⟩
    · simp [h] at he
  · rintro ⟨r, hr, he⟩
    exact ⟨r, by simp, by simpa [hr] using he⟩

/-- The concrete multi-source search either has an immediate successful
first digit, or returns a path from a live initial slope. That path
certifies a zero coefficient at a prefix of length at most q+1.
The transition count excludes the initial-column tests. -/
theorem distinguished_quartic_certified_search {p : ℕ} [Fact p.Prime] [CharP F p]
    [Fintype F] [DecidableEq F]
    (hp : Odd p) (A B : F) (hA : A ≠ 0) (hB : B ≠ 0) (hR : resultant A B ≠ 0)
    (h : F⟦X⟧) (h₀ : constantCoeff h = 1) (hD : (quartic A B : F⟦X⟧) * h ^ 2 = 1) :
    let T := digitPolynomial p A B
    let σ := frobeniusEquiv F p
    let starts := quarticSearchStarts σ p T A
    let digits := List.finRange p
    let c := escapeSearchRun (finiteSlopeStep σ.symm p T) digits
      (starts.length + Fintype.card F * digits.length + 1) (escapeSearchInitial starts)
    c.checks ≤ Fintype.card F * p ∧
      ((∃ r : Fin p, 0 < r.val ∧ (state (quarticSearchVector σ p T A r)).join = none ∧
        2 ≤ r.val ∧ r.val < p ^ (Fintype.card F + 1) ∧
        coeff r.val (distinguishedNumerator A * h) = 0) ∨
       (∃ (s : F) (u : List (Fin p)) (r : Fin p) (pre tail : List (Fin p)),
        escapeSearchResult c = some (s, u) ∧ 0 < r.val ∧
        (state (quarticSearchVector σ p T A r)).join = some s ∧ u = pre ++ tail ∧
        let n := digitValue p ((r :: pre).map Fin.val)
        2 ≤ n ∧ n < p ^ (Fintype.card F + 1) ∧
        coeff n (distinguishedNumerator A * h) = 0)) := by
  let T := digitPolynomial p A B
  let σ := frobeniusEquiv F p
  let g := distinguishedNumerator A * h
  let w := quarticSearchVector σ p T A
  let starts := quarticSearchStarts σ p T A
  let digits := List.finRange p
  let fuel := starts.length + Fintype.card F * digits.length + 1
  let c := escapeSearchRun (finiteSlopeStep σ.symm p T) digits fuel (escapeSearchInitial starts)
  dsimp only
  change c.checks ≤ Fintype.card F * p ∧ _
  constructor
  · have e := escapeSearch_transition_bound (finiteSlopeStep σ.symm p T) starts digits fuel
    simpa only [digits, List.length_finRange] using e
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
      let n := digitValue p ((r :: u).map Fin.val)
      2 ≤ n ∧ n < p ^ (Fintype.card F + 1) ∧ coeff n g = 0 := by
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
    exact ⟨hge, hlt.trans_le (Nat.pow_le_pow_right (by omega) hlen'), hcoeff⟩
  by_cases him : ∃ r : Fin p, 0 < r.val ∧ (state (w r)).join = none
  · obtain ⟨r, hr, he⟩ := him
    left
    refine ⟨r, hr, he, ?_⟩
    have ez := hcert r hr [] (by simp) ((coeff_zero_linear_section h h₀ _).trans
      ((state_join_eq_none_iff _).mp he))
    simpa [digitValue] using ez
  · right
    obtain ⟨r₀, n₀, hr₀, hrp, he⟩ := quartic_first_section_escape hp A B hA hB hR h hD
    let r : Fin p := ⟨r₀, hrp⟩
    have hi : (state (w r)).join ≠ none := fun e => him ⟨r, hr₀, e⟩
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hi
    obtain ⟨u, hu⟩ := exists_fin_digit_word (by omega : 1 < p) n₀
    have hex : ∃ a ∈ starts, ∃ v : List (Fin p),
        runWord (finiteSlopeStep σ.symm p T) (some a) v = none ∧ ∀ d ∈ v, d ∈ digits := by
      refine ⟨s, (quarticSearchStarts_mem σ p T A s).mpr ⟨r, hr₀, hs⟩, u, ?_, by simp [digits]⟩
      rw [← hs]
      apply (digit_run_failure_iff_prefix hd h₀ hfix u (w r)).mpr
      refine ⟨u, [], by simp, ?_⟩
      rw [← hsection r hr₀, coeff_digitSections, mul_zero, zero_add, hu, coeff_cartier]
      change (σ.symm ^ (u.map Fin.val).length) (σ.symm (coeff (p * n₀ + r₀) g)) = 0
      rw [he, map_zero, map_zero]
    obtain ⟨a, v, hv⟩ := escapeSearch_complete (finiteSlopeStep σ.symm p T) starts digits hex
    have hv' : escapeSearchResult c = some (a, v) := hv
    obtain ⟨ha, hrun, _⟩ := escapeSearch_result_sound (finiteSlopeStep σ.symm p T) starts digits fuel a v hv'
    have hlen := escapeSearch_result_length (finiteSlopeStep σ.symm p T) starts digits fuel a v hv'
    obtain ⟨j, hj, hjs⟩ := (quarticSearchStarts_mem σ p T A a).mp ha
    change (state (w j)).join = some a at hjs
    rw [← hjs] at hrun
    obtain ⟨pre, tail, hpre, hz⟩ := (digit_run_failure_iff_prefix hd h₀ hfix v (w j)).mp hrun
    refine ⟨a, v, j, pre, tail, hv', hj, hjs, hpre, ?_⟩
    apply hcert j hj pre _ hz
    rw [hpre, List.length_append] at hlen
    omega

end
end Littlewood
