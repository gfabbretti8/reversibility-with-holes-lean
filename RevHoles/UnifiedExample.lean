import RevHoles.Filters
import RevHoles.Unified

namespace RevHoles

/-! ## The hypotheses are met: both filter counterexamples are runs -/

def negLoc : Res → Bool
  | .loc _ i => decide (i < 0)
  | _ => false

/-- A decidable check implying that every process read by `e` is active. -/
lemma active_of_check {G : Graph} {e : Edge}
    (h : ∀ k ∈ G, ∀ r ∈ e.head, r.isKey = true → r ∈ k.tail →
      (∀ x ∈ k.tail, negLoc x = false) ∧ ∃ x ∈ k.head ∪ k.tail, x.isKey = false) :
    ∀ r ∈ e.head, r.isKey → Active G r := by
  intro r hr hk k hkG hrk
  obtain ⟨h1, x, hx, hxk⟩ := h k hkG r hr hk hrk
  refine ⟨?_, fun hf => by simp [hf x hx] at hxk⟩
  rintro ⟨n, i, hi, hni⟩
  simpa [negLoc, hi] using h1 _ hni

macro "rstep" h:term:max : tactic => `(tactic|
  exact Run.step $h ⟨by decide, by decide, by decide, readLocsAlive_of_check _ (by decide)⟩
    (by first
      | exact .kill (by decide)
      | exact .spawnS (by decide)
      | exact .create (by decide) (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩)
      | exact .onLoc (by decide) (by decide) (by decide))
    (active_of_check (by decide)))

namespace XiCounterexample

/-- The counterexample to Lemma 5.4.1 is a run. -/
theorem run : Run I G := by
  have h1 : Run I (insert e1 ∅) := by
    show Run I (insert ⟨{.key 0, .loc 0 1, .loc 1 (-0)}, {.key 2, .loc 1 (0 + 1)}⟩ ∅)
    rstep Run.empty
  have h2 : Run I (insert e2 (insert e1 ∅)) := by rstep h1
  have h3 : Run I (insert e3 (insert e2 (insert e1 ∅))) := by
    show Run I (insert ⟨{.key 1, .loc 0 1, .loc 1 (-1)}, {.key 4, .loc 1 (1 + 1)}⟩ _)
    rstep h2
  rwa [show insert e3 (insert e2 (insert e1 ∅)) = G by decide] at h3

end XiCounterexample

namespace PhiCounterexample

/-- The counterexample to Lemma 5.5.1 is a run. -/
theorem run : Run I G := by
  have h1 : Run I (insert e1 ∅) := by
    show Run I (insert ⟨{.key 0, .loc 0 1, .loc 1 (-0)}, {.key 2, .loc 1 (0 + 1)}⟩ ∅)
    rstep Run.empty
  have h2 : Run I (insert e2 (insert e1 ∅)) := by
    have : e2 = ⟨insert (.loc 1 1) {.key 2}, {.key 3, .key 4}⟩ := by
      unfold e2; congr 1; exact Finset.pair_comm _ _
    rw [this]; rstep h1
  have h3 : Run I (insert e3 (insert e2 (insert e1 ∅))) := by
    have : e3 = ⟨insert (.loc 1 1) {.key 3}, {.key 5}⟩ := by
      unfold e3; congr 1; exact Finset.pair_comm _ _
    rw [this]; rstep h2
  have h4 : Run I (insert e4 (insert e3 (insert e2 (insert e1 ∅)))) := by rstep h3
  have h5 : Run I (insert e5 (insert e4 (insert e3 (insert e2 (insert e1 ∅))))) := by
    show Run I (insert ⟨{.key 1, .loc 0 1, .loc 1 (-1)}, {.key 7, .loc 1 (1 + 1)}⟩ _)
    rstep h4
  have h6 := (by rstep h5 : Run I (insert e6 _))
  rwa [show insert e6 (insert e5 (insert e4 (insert e3 (insert e2 (insert e1 ∅))))) = G by
    decide] at h6

end PhiCounterexample

end RevHoles
