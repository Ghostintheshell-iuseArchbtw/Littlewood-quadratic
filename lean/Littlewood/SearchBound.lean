import Littlewood.Cartier

namespace Littlewood

/-- None denotes success and absorbs every subsequent digit. -/
def runWord {S D : Type*} (step : S → D → Option S) (s : Option S) (w : List D) :
    Option S :=
  w.foldl (fun state digit => state.bind (fun v => step v digit)) s

theorem runWord_append {S D : Type*} (step : S → D → Option S)
    (s : Option S) (u v : List D) :
    runWord step s (u ++ v) = runWord step (runWord step s u) v := by
  simp [runWord, List.foldl_append]

theorem short_successful_word {S D : Type*} [Fintype S]
    (step : S → D → Option S) (initial : Set S)
    (h : ∃ s ∈ initial, ∃ w, runWord step (some s) w = none) :
    ∃ s ∈ initial, ∃ w, runWord step (some s) w = none ∧ w.length ≤ Fintype.card S := by
  classical
  let Good := fun n : ℕ => ∃ s ∈ initial, ∃ w : List D,
    runWord step (some s) w = none ∧ w.length = n
  have hG : ∃ n, Good n := by
    obtain ⟨s, hs, w, hw⟩ := h
    exact ⟨w.length, s, hs, w, hw, rfl⟩
  obtain ⟨s, hs, w, hw, hlen⟩ := Nat.find_spec hG
  have minimal (t : List D) (ht : runWord step (some s) t = none) :
      w.length ≤ t.length := by
    rw [hlen]
    exact Nat.find_min' hG ⟨s, hs, t, ht, rfl⟩
  let traceAt := fun i : Fin w.length => runWord step (some s) (w.take i)
  have alive (i : Fin w.length) : traceAt i ≠ none := by
    intro hz
    have hb := minimal (w.take i) hz
    rw [List.length_take, min_eq_left i.isLt.le] at hb
    exact i.isLt.not_ge hb
  have injective : Function.Injective traceAt := by
    intro i j e
    have noRepeat (a b : Fin w.length) (hab : a.val < b.val)
        (eqstate : traceAt a = traceAt b) : False := by
      let t := w.take a ++ w.drop b
      have htw : runWord step (some s) t = none := by
        change runWord step (some s) (w.take a ++ w.drop b) = none
        rw [runWord_append]
        change runWord step (traceAt a) (w.drop b) = none
        rw [eqstate]
        change runWord step (runWord step (some s) (w.take b)) (w.drop b) = none
        rw [← runWord_append, List.take_append_drop]
        exact hw
      have hshort := minimal t htw
      rw [List.length_append, List.length_take, min_eq_left a.isLt.le, List.length_drop] at hshort
      have := b.isLt
      omega
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact (noRepeat i j hlt e).elim
    · exact heq
    · exact (noRepeat j i hgt e.symm).elim
  let f : Fin w.length → S := fun i => (traceAt i).get (Option.isSome_iff_ne_none.mpr (alive i))
  have hf : Function.Injective f := by
    intro i j e
    apply injective
    have ei : some (f i) = traceAt i := Option.some_get _
    have ej : some (f j) = traceAt j := Option.some_get _
    rw [← ei, ← ej, e]
  exact ⟨s, hs, w, hw, by simpa using Fintype.card_le_of_injective f hf⟩

theorem digitValue_lt_pow {p : ℕ} (w : List ℕ) (h : ∀ r ∈ w, r < p) :
    digitValue p w < p ^ w.length := by
  induction w with
  | nil => simp [digitValue]
  | cons r w ih =>
    have hr := h r (by simp)
    have hw := ih (fun t ht => h t (by simp [ht]))
    have hm := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hw)
    change p * (digitValue p w + 1) ≤ p * p ^ w.length at hm
    rw [Nat.mul_add, mul_one] at hm
    rw [digitValue, List.length_cons, pow_succ']
    omega

end Littlewood
