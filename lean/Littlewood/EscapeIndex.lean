import Littlewood.QuarticSearch

namespace Littlewood

/-- Taking no more than the length of the first list ignores an appended tail. -/
theorem escape_take_append_left {D : Type*} (u v : List D) (i : ℕ)
    (hi : i ≤ u.length) : (u ++ v).take i = u.take i := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih =>
    cases u with
    | nil => simp at hi
    | cons d u =>
      simp only [List.cons_append, List.take_succ_cons]
      congr 1
      exact ih u (by simpa using hi)

/-- No queue entry has a successful proper prefix. The search stops
expanding as soon as it reaches a successful state. -/
def EscapeSearchFirstHit {S D : Type*} (step : S → D → Option S)
    (c : EscapeSearchConfig S D) : Prop :=
  ∀ node ∈ c.queue, ∀ i < node.word.length,
    runWord step (some node.origin) (node.word.take i) ≠ none

theorem escapeSearchInitial_firstHit {S D : Type*} (step : S → D → Option S)
    (initial : List S) : EscapeSearchFirstHit step (escapeSearchInitial initial) := by
  intro node hn i hi
  change node ∈ initial.map (fun s => ⟨some s, s, []⟩) at hn
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hn
  simp at hi

theorem escapeSearchAdvance_firstHit {S D : Type*} [DecidableEq S]
    (step : S → D → Option S) (initial : List S) (digits : List D)
    (c : EscapeSearchConfig S D) (hsound : EscapeSearchSound step initial digits c)
    (h : EscapeSearchFirstHit step c) :
    EscapeSearchFirstHit step (escapeSearchAdvance step digits c) := by
  rcases c with ⟨queue, seen, checks⟩
  cases queue with
  | nil => exact h
  | cons node tail =>
    cases he : node.current with
    | none => simpa [escapeSearchAdvance, he] using h
    | some s =>
      by_cases hs : s ∈ seen
      · intro a ha i hi
        have ht : a ∈ tail := by simpa [escapeSearchAdvance, he, hs] using ha
        exact h a (List.mem_cons_of_mem _ ht) i hi
      · intro a ha i hi
        have ht : a ∈ tail ++ escapeSearchChildren step digits s node := by
          simpa [escapeSearchAdvance, he, hs] using ha
        rcases List.mem_append.mp ht with ht | ht
        · exact h a (List.mem_cons_of_mem _ ht) i hi
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
          change i < (node.word ++ [d]).length at hi
          rw [List.length_append, List.length_singleton] at hi
          change runWord step (some node.origin) ((node.word ++ [d]).take i) ≠ none
          rw [escape_take_append_left _ _ _ (by omega)]
          by_cases hlt : i < node.word.length
          · exact h node (by simp) i hlt
          · have e : i = node.word.length := by omega
            rw [e, List.take_length, (hsound node (by simp)).2.1, he]
            simp

theorem escapeSearchRun_firstHit {S D : Type*} [DecidableEq S]
    (step : S → D → Option S) (initial : List S) (digits : List D)
    (fuel : ℕ) (c : EscapeSearchConfig S D)
    (hs : EscapeSearchSound step initial digits c) (h : EscapeSearchFirstHit step c) :
    EscapeSearchFirstHit step (escapeSearchRun step digits fuel c) := by
  induction fuel generalizing c with
  | zero => exact h
  | succ fuel ih =>
    exact ih _ (escapeSearchAdvance_sound step initial digits c hs)
      (escapeSearchAdvance_firstHit step initial digits c hs h)

theorem escapeSearch_result_firstHit {S D : Type*} [DecidableEq S]
    (step : S → D → Option S) (initial : List S) (digits : List D) (fuel : ℕ)
    (s : S) (w : List D)
    (h : escapeSearchResult (escapeSearchRun step digits fuel
      (escapeSearchInitial initial)) = some (s, w)) :
    ∀ i < w.length, runWord step (some s) (w.take i) ≠ none := by
  let c := escapeSearchRun step digits fuel (escapeSearchInitial initial)
  have hh : EscapeSearchFirstHit step c :=
    escapeSearchRun_firstHit step initial digits fuel _
      (escapeSearchInitial_sound step initial digits) (escapeSearchInitial_firstHit step initial)
  change escapeSearchResult c = some (s, w) at h
  cases hq : c.queue with
  | nil => simp [escapeSearchResult, hq] at h
  | cons node tail =>
    cases he : node.current with
    | some t => simp [escapeSearchResult, hq, he] at h
    | none =>
      have ee : (node.origin, node.word) = (s, w) := by
        simpa [escapeSearchResult, hq, he] using h
      obtain ⟨ho, hw⟩ := Prod.mk.inj ee
      have hn := hh node (by rw [hq]; simp)
      rw [ho, hw] at hn
      exact hn

/-- The executable wrapper accepts a finite transition function and
first-section table. It returns the decoded index and BFS test count.
Only nonzero initial digits are considered. -/
def escapeIndexSearch {S : Type*} [Fintype S] [DecidableEq S] (p : ℕ)
    (first : Fin p → Option S) (step : S → Fin p → Option S) : Option (ℕ × ℕ) :=
  let digits := List.finRange p
  let initial := digits.filter (fun r => decide (0 < r.val))
  let sections := initial.map (fun r => (r, first r))
  match sections.find? (fun a => a.2.isNone) with
  | some a => some (a.1.val, 0)
  | none =>
    let starts := sections.filterMap Prod.snd
    let c := escapeSearchRun step digits
      (starts.length + Fintype.card S * digits.length + 1) (escapeSearchInitial starts)
    match escapeSearchResult c with
    | none => none
    | some (s, w) =>
      match sections.find? (fun a => decide (a.2 = some s)) with
      | none => none
      | some a => some (digitValue p ((a.1 :: w).map Fin.val), c.checks)

/-- The cached table of nonzero first digits supplies exactly the live
initial slopes used by the quartic search. -/
theorem escapeIndexSearch_starts {S : Type*} (p : ℕ) (first : Fin p → Option S) :
    (((List.finRange p).filter (fun r => decide (0 < r.val))).map
      (fun r => (r, first r))).filterMap Prod.snd =
      (List.finRange p).filterMap (fun r => if 0 < r.val then first r else none) := by
  generalize List.finRange p = rs
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases hr : 0 < r.val
    · cases hf : first r <;> simp [hr, hf, ih]
    · simp [hr, ih]

/-- A successful first hit gives the exact Cartier coefficient, not
merely a coefficient indexed by an unspecified prefix. -/
theorem first_hit_section_coefficient {F : Type*} [Field F] {p : ℕ}
    [Fact p.Prime] [CharP F p] [Finite F]
    {T : Polynomial F} (hd : T.natDegree + 2 ≤ 2 * p)
    {h : PowerSeries F} (h₀ : PowerSeries.constantCoeff h = 1)
    (hfix : h = (T : PowerSeries F) * h ^ p) (v : F × F) (u : List (Fin p))
    (hrun : runWord (finiteSlopeStep (frobeniusEquiv F p).symm p T) (state v).join u = none)
    (hfirst : ∀ i < u.length,
      runWord (finiteSlopeStep (frobeniusEquiv F p).symm p T) (state v).join (u.take i) ≠ none) :
    PowerSeries.coeff 0 (digitSections (frobeniusEquiv F p) p (u.map Fin.val)
      (linearNumerator v * h)) = 0 := by
  obtain ⟨pre, tail, he, hz⟩ := (digit_run_failure_iff_prefix hd h₀ hfix u v).mp hrun
  have ht : tail = [] := by
    by_contra hn
    have hpos : 0 < tail.length := List.length_pos_iff.mpr hn
    have hlt : pre.length < u.length := by rw [he, List.length_append]; omega
    have hrun' := (digit_run_failure_iff_prefix hd h₀ hfix pre v).mpr
      ⟨pre, [], by simp, hz⟩
    apply hfirst pre.length hlt
    rw [he, escape_take_append_left _ _ _ (by rfl), List.take_length]
    exact hrun'
  simpa [he, ht] using hz

end Littlewood
