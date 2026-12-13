import Littlewood.BoundedEscape

namespace Littlewood

/-- A queue entry stores the current slope (none means success), its
initial slope, and the digit word actually followed. -/
structure EscapeQueueEntry (S D : Type*) where
  current : Option S
  origin : S
  word : List D

/-- The seen set contains exactly the expanded live states. The counter
charges one transition test for each digit in an expanded state. -/
structure EscapeSearchConfig (S D : Type*) where
  queue : List (EscapeQueueEntry S D)
  seen : Finset S
  checks : ℕ

def escapeSearchInitial {S D : Type*} (initial : List S) : EscapeSearchConfig S D :=
  ⟨initial.map (fun s => ⟨some s, s, []⟩), ∅, 0⟩

def escapeSearchChildren {S D : Type*} (step : S → D → Option S)
    (digits : List D) (s : S) (node : EscapeQueueEntry S D) :
    List (EscapeQueueEntry S D) :=
  digits.map (fun d => ⟨step s d, node.origin, node.word ++ [d]⟩)

/-- FIFO breadth-first expansion. Duplicate entries can be dequeued
but are never expanded a second time. A success at the head is stable. -/
def escapeSearchAdvance {S D : Type*} [DecidableEq S]
    (step : S → D → Option S) (digits : List D)
    (c : EscapeSearchConfig S D) : EscapeSearchConfig S D :=
  match c.queue with
  | [] => c
  | node :: tail =>
    match node.current with
    | none => c
    | some s =>
      if s ∈ c.seen then ⟨tail, c.seen, c.checks⟩
      else ⟨tail ++ escapeSearchChildren step digits s node,
        insert s c.seen, c.checks + digits.length⟩

def escapeSearchRun {S D : Type*} [DecidableEq S]
    (step : S → D → Option S) (digits : List D) :
    ℕ → EscapeSearchConfig S D → EscapeSearchConfig S D
  | 0, c => c
  | fuel + 1, c => escapeSearchRun step digits fuel (escapeSearchAdvance step digits c)

def escapeSearchResult {S D : Type*} (c : EscapeSearchConfig S D) : Option (S × List D) :=
  match c.queue with
  | [] => none
  | node :: _ =>
    match node.current with
    | none => some (node.origin, node.word)
    | some _ => none

/-- Every queue entry carries a genuine path from an initial state. -/
def EscapeSearchSound {S D : Type*} (step : S → D → Option S)
    (initial : List S) (digits : List D) (c : EscapeSearchConfig S D) : Prop :=
  ∀ node ∈ c.queue, node.origin ∈ initial ∧
    runWord step (some node.origin) node.word = node.current ∧
    ∀ d ∈ node.word, d ∈ digits

theorem escapeSearchInitial_sound {S D : Type*} (step : S → D → Option S)
    (initial : List S) (digits : List D) :
    EscapeSearchSound step initial digits (escapeSearchInitial initial) := by
  intro node hnode
  change node ∈ initial.map (fun s => ⟨some s, s, []⟩) at hnode
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hnode
  exact ⟨hs, rfl, by simp⟩

theorem escapeSearchAdvance_sound {S D : Type*} [DecidableEq S]
    (step : S → D → Option S) (initial : List S) (digits : List D)
    (c : EscapeSearchConfig S D) (h : EscapeSearchSound step initial digits c) :
    EscapeSearchSound step initial digits (escapeSearchAdvance step digits c) := by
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
        exact h a (List.mem_cons_of_mem _ ht)
      · intro a ha
        have ht : a ∈ tail ++ escapeSearchChildren step digits s node := by
          simpa [escapeSearchAdvance, he, hs] using ha
        rcases List.mem_append.mp ht with ht | ht
        · exact h a (List.mem_cons_of_mem _ ht)
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
          obtain ⟨ho, hr, hw⟩ := h node (by simp)
          refine ⟨ho, ?_, ?_⟩
          · change runWord step (some node.origin) (node.word ++ [d]) = step s d
            rw [runWord_append, hr, he]
            rfl
          · intro e hem
            change e ∈ node.word ++ [d] at hem
            rcases List.mem_append.mp hem with hm | hm
            · exact hw e hm
            · simpa using (show e ∈ digits from by
                have he' : e = d := by simpa using hm
                rwa [he'])

theorem escapeSearchRun_sound {S D : Type*} [DecidableEq S]
    (step : S → D → Option S) (initial : List S) (digits : List D)
    (fuel : ℕ) (c : EscapeSearchConfig S D)
    (h : EscapeSearchSound step initial digits c) :
    EscapeSearchSound step initial digits (escapeSearchRun step digits fuel c) := by
  induction fuel generalizing c with
  | zero => exact h
  | succ fuel ih =>
    exact ih _ (escapeSearchAdvance_sound step initial digits c h)

theorem escapeSearchAdvance_checks {S D : Type*} [DecidableEq S]
    (step : S → D → Option S) (digits : List D) (c : EscapeSearchConfig S D)
    (h : c.checks = c.seen.card * digits.length) :
    (escapeSearchAdvance step digits c).checks =
      (escapeSearchAdvance step digits c).seen.card * digits.length := by
  rcases c with ⟨queue, seen, checks⟩
  cases queue with
  | nil => exact h
  | cons node tail =>
    cases he : node.current with
    | none => simpa [escapeSearchAdvance, he] using h
    | some s =>
      by_cases hs : s ∈ seen
      · simpa [escapeSearchAdvance, he, hs] using h
      · change checks = seen.card * digits.length at h
        simp [escapeSearchAdvance, he, hs, h, Finset.card_insert_of_notMem hs, Nat.add_mul]

theorem escapeSearchRun_checks {S D : Type*} [DecidableEq S]
    (step : S → D → Option S) (digits : List D) (fuel : ℕ)
    (c : EscapeSearchConfig S D) (h : c.checks = c.seen.card * digits.length) :
    (escapeSearchRun step digits fuel c).checks =
      (escapeSearchRun step digits fuel c).seen.card * digits.length := by
  induction fuel generalizing c with
  | zero => exact h
  | succ fuel ih =>
    exact ih _ (escapeSearchAdvance_checks step digits c h)

/-- The exact transition-count upper bound applies to every run,
regardless of its fuel. Initial-column tests are counted separately. -/
theorem escapeSearch_transition_bound {S D : Type*} [Fintype S] [DecidableEq S]
    (step : S → D → Option S) (initial : List S) (digits : List D) (fuel : ℕ) :
    (escapeSearchRun step digits fuel (escapeSearchInitial initial)).checks ≤
      Fintype.card S * digits.length := by
  rw [escapeSearchRun_checks step digits fuel (escapeSearchInitial initial)
    (by simp [escapeSearchInitial])]
  exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)

/-- Any returned word is a genuine success and uses only the allowed
digits. In particular, the search cannot fabricate a certificate. -/
theorem escapeSearch_result_sound {S D : Type*} [DecidableEq S]
    (step : S → D → Option S) (initial : List S) (digits : List D) (fuel : ℕ)
    (s : S) (w : List D)
    (h : escapeSearchResult (escapeSearchRun step digits fuel
      (escapeSearchInitial initial)) = some (s, w)) :
    s ∈ initial ∧ runWord step (some s) w = none ∧ ∀ d ∈ w, d ∈ digits := by
  let c := escapeSearchRun step digits fuel (escapeSearchInitial initial)
  have hs : EscapeSearchSound step initial digits c :=
    escapeSearchRun_sound step initial digits fuel _ (escapeSearchInitial_sound step initial digits)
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
      have hh := hs node (by rw [hq]; simp)
      rw [he, ho, hw] at hh
      exact hh

end Littlewood
