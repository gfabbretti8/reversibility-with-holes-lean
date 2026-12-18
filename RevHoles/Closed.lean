import RevHoles.Graph

/-!
# Removing a closed set of edges with the complete semantics

The generic engine behind every soundness result of the chapter. A set `D` of
edges of a reachable graph `G` can be removed by complete backward steps as soon
as it is *closed*:

* **under consequences**: an edge reading a resource produced by an edge of `D`
  is in `D`;
* **under failures of read locations**: if an edge of `D` needs a location `n_l`
  to be alive (it reads `n_l` without rewriting it), every kill of `n_l` is in
  `D`. Rule `undo-step-complete` cannot undo an action on a location that has
  died since, so the failure must be undone first.

The edges of `D` are undone in *reverse chronological order*, following the
forward history of `G`: at each point the most recent remaining edge of `D` has
no consequences left and all the locations it reads are alive again.
-/

namespace RevHoles

variable {I : Set Res}

/-- `e` reads a resource produced by `d`. -/
def Feeds (d e : Edge) : Prop := ∃ a ∈ d.tail, a ∈ e.head

/-- `e` needs location `n_l` to be alive (premise of `undo-step-complete`). -/
def ReadsLive (e : Edge) (n : ℕ) (l : ℤ) : Prop :=
  Res.loc n l ∈ e.head ∧ 0 < l ∧ ∀ i, Res.loc n i ∉ e.tail

/-- `k` is a kill edge of `n_l`. -/
def KillOf (k : Edge) (n : ℕ) (l : ℤ) : Prop :=
  Res.loc n l ∈ k.head ∧ Res.loc n (-l) ∈ k.tail

/-- `D ⊆ G` is closed under consequences and under failures of read locations. -/
structure Closed (G D : Graph) : Prop where
  sub : D ⊆ G
  feeds : ∀ d ∈ D, ∀ e ∈ G, Feeds d e → e ∈ D
  kills : ∀ d ∈ D, ∀ n l, ReadsLive d n l → ∀ k ∈ G, KillOf k n l → k ∈ D

private lemma set_erase {e : Edge} {P Q : Graph} (heP : e ∉ P) (heQ : e ∉ Q) :
    (insert e P ∪ Q).erase e = P ∪ Q := by
  ext x
  by_cases hx : x = e
  · subst hx; simp [heP, heQ]
  · simp [hx]

private lemma set_sdiff_mem {e : Edge} {P Q C : Graph} (he : e ∈ C) :
    (insert e P \ C) ∪ Q = (P \ C) ∪ Q := by
  ext x
  by_cases hx : x = e
  · subst hx; simp [he]
  · simp [hx]

private lemma set_move {e : Edge} {P Q : Graph} : insert e P ∪ Q = P ∪ insert e Q := by
  ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto

private lemma set_sdiff_not_mem {e : Edge} {P Q C : Graph} (he : e ∉ C) :
    (insert e P \ C) ∪ Q = (P \ C) ∪ insert e Q := by
  ext x
  by_cases hx : x = e
  · subst hx; simp [he]
  · simp [hx]

/-- Main lemma. `P` is a reachable prefix of the history of `G`; `Q` holds later
edges outside `D`. All edges of `D` lying in `P` can be undone, most recent first. -/
theorem undo_closed_aux {G D : Graph} (hD : Closed G D) {P : Graph} (hP : Reachable I P) :
    P ⊆ G → ∀ Q : Graph, Q ⊆ G → (∀ q ∈ Q, q ∉ D) →
      Relation.ReflTransGen (CompleteBwd I) (P ∪ Q) ((P \ D) ∪ Q) := by
  induction hP with
  | empty => intro _ Q _ _; simpa using Relation.ReflTransGen.refl
  | @step P e hP hs ih =>
    intro hsub Q hQ hQc
    have hPG : P ⊆ G := fun x hx => hsub (Finset.mem_insert_of_mem hx)
    have hPinv := hP.inv
    by_cases hec : e ∈ D
    · have heQ : e ∉ Q := fun h => hQc e h hec
      have hstep : CompleteBwd I (insert e P ∪ Q) (P ∪ Q) := by
        refine ⟨e, ⟨by simp, ?_, ?_⟩, (set_erase hs.not_mem heQ).symm⟩
        · intro n l hn hl hnt
          obtain ⟨hpos, hal, hnk⟩ := hs.2.2.2 n l hn hl hnt
          refine ⟨hpos, hal.imp_right (Produced.mono ?_), ?_⟩
          · intro x hx; simp [hx]
          · rintro ⟨hl', k, hk, hk₁, hk₂⟩
            simp only [Finset.mem_union, Finset.mem_insert] at hk
            rcases hk with (rfl | hk) | hk
            · exact hnt _ hk₂
            · exact hnk ⟨hl', k, hk, hk₁, hk₂⟩
            · exact hQc k hk (hD.kills e hec n l ⟨hn, hl, hnt⟩ k (hQ hk) ⟨hk₁, hk₂⟩)
        · intro a ha b hab
          obtain ⟨c, k, hk, hak, -⟩ := hab.exists_step1
          simp only [Finset.mem_union, Finset.mem_insert] at hk
          rcases hk with (rfl | hk) | hk
          · rcases hs.2.1 a hak with h | h
            · exact (hs.2.2.1 a ha).1 h
            · exact (hs.2.2.1 a ha).2 h
          · rcases hPinv.heads k hk a hak with h | h
            · exact (hs.2.2.1 a ha).1 h
            · exact (hs.2.2.1 a ha).2 h
          · exact hQc k hk (hD.feeds e hec k (hQ hk) ⟨a, ha, hak⟩)
      rw [set_sdiff_mem hec]
      exact Relation.ReflTransGen.head hstep (ih hPG Q hQ hQc)
    · have heG : e ∈ G := hsub (Finset.mem_insert_self e P)
      have := ih hPG (insert e Q) (Finset.insert_subset heG hQ) (by
        intro q hq
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact hec
        · exact hQc q hq)
      rw [set_move, set_sdiff_not_mem hec]
      exact this

/-- **Undo lemma.** A closed set of edges of a reachable graph can be removed by
the complete backward semantics. -/
theorem undo_closed {G D : Graph} (hR : Reachable I G) (hD : Closed G D) :
    Relation.ReflTransGen (CompleteBwd I) G (G \ D) := by
  simpa using undo_closed_aux hD hR (subset_refl G) ∅ (by simp) (by simp)

end RevHoles
