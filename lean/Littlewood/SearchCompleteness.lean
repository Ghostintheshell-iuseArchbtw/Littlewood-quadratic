import Littlewood.ExecutableSearch

namespace Littlewood

/-- Empty queues and queues with a successful head are terminal. -/
def EscapeSearchStopped {S D : Type*} (c : EscapeSearchConfig S D) : Prop :=
  c.queue = [] ∨ ∃ node tail, c.queue = node :: tail ∧ node.current = none

/-- The maximum number of remaining dequeues, charging all possible
future children to as-yet unexpanded live states. -/
def escapeSearchBudget {S D : Type*} [Fintype S] (digits : List D)
    (c : EscapeSearchConfig S D) : ℕ :=
  c.queue.length + (Fintype.card S - c.seen.card) * digits.length

theorem escapeSearchAdvance_stopped {S D : Type*} [DecidableEq S]
    (step : S → D → Option S) (digits : List D) (c : EscapeSearchConfig S D)
    (h : EscapeSearchStopped c) : escapeSearchAdvance step digits c = c := by
  rcases h with h | ⟨node, tail, h, hn⟩
  · simp [escapeSearchAdvance, h]
  · simp [escapeSearchAdvance, h, hn]

theorem escapeSearchAdvance_budget_lt {S D : Type*} [Fintype S] [DecidableEq S]
    (step : S → D → Option S) (digits : List D) (c : EscapeSearchConfig S D)
    (h : ¬ EscapeSearchStopped c) :
    escapeSearchBudget digits (escapeSearchAdvance step digits c) <
      escapeSearchBudget digits c := by
  rcases c with ⟨queue, seen, checks⟩
  cases queue with
  | nil => exact (h (Or.inl rfl)).elim
  | cons node tail =>
    cases he : node.current with
    | none => exact (h (Or.inr ⟨node, tail, rfl, he⟩)).elim
    | some s =>
      by_cases hs : s ∈ seen
      · simp [escapeSearchAdvance, escapeSearchBudget, he, hs]
        omega
      · have hc : (insert s seen).card ≤ Fintype.card S := Finset.card_le_univ _
        rw [Finset.card_insert_of_notMem hs] at hc
        have hd : Fintype.card S - seen.card =
            (Fintype.card S - (seen.card + 1)) + 1 := by omega
        simp only [escapeSearchAdvance, he, hs, if_false, escapeSearchBudget,
          List.length_cons, List.length_append, escapeSearchChildren, List.length_map,
          Finset.card_insert_of_notMem hs]
        rw [hd, Nat.add_mul, one_mul]
        omega

theorem escapeSearchRun_stopped_of_budget_lt {S D : Type*} [Fintype S] [DecidableEq S]
    (step : S → D → Option S) (digits : List D) (fuel : ℕ)
    (c : EscapeSearchConfig S D) (h : escapeSearchBudget digits c < fuel) :
    EscapeSearchStopped (escapeSearchRun step digits fuel c) := by
  induction fuel generalizing c with
  | zero => omega
  | succ fuel ih =>
    by_cases hs : EscapeSearchStopped c
    · have he := escapeSearchAdvance_stopped step digits c hs
      have hr (n : ℕ) : escapeSearchRun step digits n c = c := by
        induction n with
        | zero => rfl
        | succ n ihn => rw [escapeSearchRun, he, ihn]
      rw [hr]
      exact hs
    · have hb := escapeSearchAdvance_budget_lt step digits c hs
      exact ih _ (by omega)

/-- A covered state has either been expanded or is still represented
in the FIFO queue. Success can only be covered by a queue entry. -/
def EscapeSearchCovered {S D : Type*} (c : EscapeSearchConfig S D)
    (t : Option S) : Prop :=
  (∃ node ∈ c.queue, node.current = t) ∨ ∃ s ∈ c.seen, some s = t

theorem escapeSearchAdvance_covered {S D : Type*} [DecidableEq S]
    (step : S → D → Option S) (digits : List D) (c : EscapeSearchConfig S D)
    (t : Option S) (h : EscapeSearchCovered c t) :
    EscapeSearchCovered (escapeSearchAdvance step digits c) t := by
  rcases c with ⟨queue, seen, checks⟩
  cases queue with
  | nil => exact h
  | cons node tail =>
    cases he : node.current with
    | none => simpa [escapeSearchAdvance, he] using h
    | some s =>
      by_cases hs : s ∈ seen
      · simp only [escapeSearchAdvance, he, hs, if_true]
        rcases h with ⟨a, ha, ea⟩ | ⟨a, ha, ea⟩
        · rcases List.mem_cons.mp ha with rfl | ha
          · exact Or.inr ⟨s, hs, he.symm.trans ea⟩
          · exact Or.inl ⟨a, ha, ea⟩
        · exact Or.inr ⟨a, ha, ea⟩
      · simp only [escapeSearchAdvance, he, hs, if_false]
        rcases h with ⟨a, ha, ea⟩ | ⟨a, ha, ea⟩
        · rcases List.mem_cons.mp ha with rfl | ha
          · exact Or.inr ⟨s, Finset.mem_insert_self _ _, he.symm.trans ea⟩
          · exact Or.inl ⟨a, List.mem_append_left _ ha, ea⟩
        · exact Or.inr ⟨a, Finset.mem_insert_of_mem ha, ea⟩

/-- All initial states are covered, and every outgoing transition of
an expanded state is covered. -/
def EscapeSearchClosed {S D : Type*} (step : S → D → Option S)
    (initial : List S) (digits : List D) (c : EscapeSearchConfig S D) : Prop :=
  (∀ s ∈ initial, EscapeSearchCovered c (some s)) ∧
    ∀ s ∈ c.seen, ∀ d ∈ digits, EscapeSearchCovered c (step s d)

theorem escapeSearchInitial_closed {S D : Type*} (step : S → D → Option S)
    (initial : List S) (digits : List D) :
    EscapeSearchClosed step initial digits (escapeSearchInitial initial) := by
  constructor
  · intro s hs
    exact Or.inl ⟨⟨some s, s, []⟩, List.mem_map.mpr ⟨s, hs, rfl⟩, rfl⟩
  · intro s hs
    simp [escapeSearchInitial] at hs

theorem escapeSearchAdvance_closed {S D : Type*} [DecidableEq S]
    (step : S → D → Option S) (initial : List S) (digits : List D)
    (c : EscapeSearchConfig S D) (h : EscapeSearchClosed step initial digits c) :
    EscapeSearchClosed step initial digits (escapeSearchAdvance step digits c) := by
  constructor
  · intro s hs
    exact escapeSearchAdvance_covered step digits c _ (h.1 s hs)
  · intro s hs d hd
    rcases c with ⟨queue, seen, checks⟩
    cases queue with
    | nil => exact h.2 s hs d hd
    | cons node tail =>
      cases he : node.current with
      | none => simpa [escapeSearchAdvance, he] using
          (h.2 s (by simpa [escapeSearchAdvance, he] using hs) d hd)
      | some t =>
        by_cases ht : t ∈ seen
        · apply escapeSearchAdvance_covered
          exact h.2 s (by simpa [escapeSearchAdvance, he, ht] using hs) d hd
        · have hmem : s ∈ insert t seen := by simpa [escapeSearchAdvance, he, ht] using hs
          rcases Finset.mem_insert.mp hmem with rfl | hmem
          · simp only [escapeSearchAdvance, he, ht, if_false]
            apply Or.inl
            refine ⟨⟨step s d, node.origin, node.word ++ [d]⟩, ?_, rfl⟩
            apply List.mem_append_right
            exact List.mem_map.mpr ⟨d, hd, rfl⟩
          · exact escapeSearchAdvance_covered step digits _ _ (h.2 s hmem d hd)

theorem escapeSearchRun_closed {S D : Type*} [DecidableEq S]
    (step : S → D → Option S) (initial : List S) (digits : List D)
    (fuel : ℕ) (c : EscapeSearchConfig S D)
    (h : EscapeSearchClosed step initial digits c) :
    EscapeSearchClosed step initial digits (escapeSearchRun step digits fuel c) := by
  induction fuel generalizing c with
  | zero => exact h
  | succ fuel ih =>
    exact ih _ (escapeSearchAdvance_closed step initial digits c h)

/-- An exhausted queue cannot have missed any successful word. -/
theorem escapeSearch_empty_no_success {S D : Type*}
    (step : S → D → Option S) (initial : List S) (digits : List D)
    (c : EscapeSearchConfig S D) (hc : EscapeSearchClosed step initial digits c)
    (hq : c.queue = []) (s : S) (hs : s ∈ initial) (w : List D)
    (hw : ∀ d ∈ w, d ∈ digits) : runWord step (some s) w ≠ none := by
  have live (t : Option S) (ht : EscapeSearchCovered c t) : ∃ a ∈ c.seen, some a = t := by
    rcases ht with ⟨a, ha, _⟩ | ht
    · rw [hq] at ha
      simp at ha
    · exact ht
  have hs' : s ∈ c.seen := by
    obtain ⟨a, ha, ea⟩ := live (some s) (hc.1 s hs)
    cases Option.some.inj ea
    exact ha
  clear hs
  induction w generalizing s with
  | nil => simp [runWord]
  | cons d w ih =>
    obtain ⟨a, ha, ea⟩ := live (step s d) (hc.2 s hs' d (hw d (by simp)))
    change runWord step (step s d) w ≠ none
    rw [← ea]
    exact ih a ha (fun e he => hw e (List.mem_cons_of_mem _ he))

/-- A concrete fuel bound, sufficient to return a certificate whenever
one exists. No state is expanded twice, so only q*p transitions are
tested when there are q states and p digits. -/
theorem escapeSearch_complete {S D : Type*} [Fintype S] [DecidableEq S]
    (step : S → D → Option S) (initial : List S) (digits : List D)
    (h : ∃ s ∈ initial, ∃ w : List D,
      runWord step (some s) w = none ∧ ∀ d ∈ w, d ∈ digits) :
    ∃ s w, escapeSearchResult (escapeSearchRun step digits
      (initial.length + Fintype.card S * digits.length + 1)
      (escapeSearchInitial initial)) = some (s, w) := by
  let fuel := initial.length + Fintype.card S * digits.length + 1
  let c := escapeSearchRun step digits fuel (escapeSearchInitial initial)
  have hb : escapeSearchBudget digits (escapeSearchInitial initial) < fuel := by
    simp [escapeSearchBudget, escapeSearchInitial, fuel]
  have hstop : EscapeSearchStopped c :=
    escapeSearchRun_stopped_of_budget_lt step digits fuel _ hb
  have hc : EscapeSearchClosed step initial digits c :=
    escapeSearchRun_closed step initial digits fuel _
      (escapeSearchInitial_closed step initial digits)
  obtain ⟨s, hs, w, hw, hd⟩ := h
  change ∃ a v, escapeSearchResult c = some (a, v)
  rcases hstop with hq | ⟨node, tail, hq, hn⟩
  · exact (escapeSearch_empty_no_success step initial digits c hc hq s hs w hd hw).elim
  · exact ⟨node.origin, node.word, by simp [escapeSearchResult, hq, hn]⟩

end Littlewood
