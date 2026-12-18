import RevHoles.Filters
import RevHoles.PhiRepaired

namespace RevHoles

/-! ## The hypotheses are met: the counterexample to Lemma 5.5.1 -/

def negLoc : Res → Bool
  | .loc _ i => decide (i < 0)
  | _ => false

lemma readsNoDead_of_check {G : Graph} {e : Edge}
    (h : ∀ k ∈ G, (∃ r ∈ k.tail, negLoc r = true) → ∀ r ∈ e.head, r.isKey = true → r ∉ k.tail) :
    ReadsNoDead G e := by
  intro r hr hk k hkG ⟨n, i, hi, hni⟩ hrk
  exact h k hkG ⟨_, hni, by simp [negLoc, hi]⟩ r hr hk hrk

lemma inert_of_check {G : Graph} {e : Edge}
    (h : ∀ s ∈ G, (∀ r ∈ s.head ∪ s.tail, r.isKey = true) → ∀ r ∈ s.tail, r ∉ e.head) :
    ∀ s ∈ G, LocFree s → ∀ r ∈ s.tail, r ∉ e.head := h

namespace PhiCounterexample

macro "lstep" h:term:max : tactic => `(tactic|
  exact LReachable.step $h ⟨by decide, by decide, by decide, readLocsAlive_of_check _ (by decide)⟩
    (by first
      | exact .kill (by decide)
      | exact .spawnS (by decide)
      | exact .create (by decide) (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩)
      | exact .onLoc (by decide) (by decide) (by decide))
    (readsNoDead_of_check (by decide)) (by decide) (inert_of_check (by decide)))

/-- The six-edge counterexample to Lemma 5.5.1 is reachable in the sense of
`LReachable`, so `phiPlus_square` applies to it. -/
theorem lreachable : LReachable I G := by
  have h1 : LReachable I (insert e1 ∅) := by
    show LReachable I (insert ⟨{.key 0, .loc 0 1, .loc 1 (-0)}, {.key 2, .loc 1 (0 + 1)}⟩ ∅)
    lstep LReachable.empty
  have h2 : LReachable I (insert e2 (insert e1 ∅)) := by
    have : e2 = ⟨insert (.loc 1 1) {.key 2}, {.key 3, .key 4}⟩ := by
      unfold e2; congr 1; exact Finset.pair_comm _ _
    rw [this]; lstep h1
  have h3 : LReachable I (insert e3 (insert e2 (insert e1 ∅))) := by
    have : e3 = ⟨insert (.loc 1 1) {.key 3}, {.key 5}⟩ := by
      unfold e3; congr 1; exact Finset.pair_comm _ _
    rw [this]; lstep h2
  have h4 : LReachable I (insert e4 (insert e3 (insert e2 (insert e1 ∅)))) := by lstep h3
  have h5 : LReachable I (insert e5 (insert e4 (insert e3 (insert e2 (insert e1 ∅))))) := by
    show LReachable I (insert ⟨{.key 1, .loc 0 1, .loc 1 (-1)}, {.key 7, .loc 1 (1 + 1)}⟩ _)
    lstep h4
  have h6 := (by lstep h5 : LReachable I (insert e6 _))
  rwa [show insert e6 (insert e5 (insert e4 (insert e3 (insert e2 (insert e1 ∅))))) = G by
    decide] at h6

end PhiCounterexample

end RevHoles
