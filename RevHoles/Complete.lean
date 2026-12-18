import RevHoles.Graph

/-!
# The complete semantics: axioms for causal consistency

Section 5.7 shows that the complete semantics is causally consistent by checking
the axioms of Lanese, Phillips and Ulidowski (*An Axiomatic Approach to
Reversible Computation*, FoSSaCS 2020): Loop Lemma, Square Property (SP),
Backward Transitions are Independent (BTI) and Well-Foundedness (WF).
We prove them here at the level of causal graphs. Deriving causal consistency
from the axioms is the general theorem of that paper and is not redone here.
-/

namespace RevHoles

variable {I : Set Res}

/-- **Loop Lemma, forward to backward.** Every forward step can be undone by the
complete backward semantics, returning to the same graph. -/
theorem loop_fwd {G : Graph} {e : Edge} (hR : Reachable I G) (hs : ValidStep I G e) :
    CanUndo I (insert e G) e ∧ (insert e G).erase e = G := by
  have hinv := hR.inv
  refine ⟨⟨Finset.mem_insert_self e G, ?_, ?_⟩, Finset.erase_insert hs.not_mem⟩
  · intro n l hn hl hnt
    obtain ⟨hpos, hal, hnk⟩ := hs.2.2.2 n l hn hl hnt
    refine ⟨hpos, hal.imp_right (Produced.mono (Finset.subset_insert e G)), ?_⟩
    rintro ⟨hl', k, hk, hk1, hk2⟩
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact hnt _ hk2
    · exact hnk ⟨hl', k, hk, hk1, hk2⟩
  · intro a ha b hab
    obtain ⟨c, k, hk, hak, -⟩ := hab.exists_step1
    rcases Finset.mem_insert.1 hk with rfl | hk
    · rcases hs.2.1 a hak with h | h
      · exact (hs.2.2.1 a ha).1 h
      · exact (hs.2.2.1 a ha).2 h
    · rcases hinv.heads k hk a hak with h | h
      · exact (hs.2.2.1 a ha).1 h
      · exact (hs.2.2.1 a ha).2 h

/-- **Loop Lemma, backward to forward.** Every complete backward step can be
redone by a forward step, returning to the same graph. -/
theorem loop_bwd {G : Graph} {e : Edge} (hR : Reachable I G) (hu : CanUndo I G e) :
    ValidStep I (G.erase e) e ∧ insert e (G.erase e) = G := by
  have hinv := hR.inv
  obtain ⟨he, halive, _⟩ := hu
  refine ⟨⟨hinv.nonempty e he, ?_, ?_, ?_⟩, Finset.insert_erase he⟩
  · intro r hr
    rcases hinv.heads e he r hr with h | ⟨e', he', hre'⟩
    · exact Or.inl h
    · refine Or.inr ⟨e', Finset.mem_erase.2 ⟨?_, he'⟩, hre'⟩
      rintro rfl
      exact hinv.no_self e' he' r hre' hr
  · intro r hr
    refine ⟨hinv.tails_notI e he r hr, ?_⟩
    rintro ⟨e', he', hre'⟩
    obtain ⟨hne, he'G⟩ := Finset.mem_erase.1 he'
    exact hne (hinv.unique e' he'G e he r hre' hr)
  · intro n l hn hl hnt
    obtain ⟨hpos, hal, hnk⟩ := halive n l hn hl hnt
    refine ⟨hpos, ?_, fun hk => hnk (hk.mono (Finset.erase_subset e G))⟩
    rcases hal with h | ⟨e', he', hre'⟩
    · exact Or.inl h
    · refine Or.inr ⟨e', Finset.mem_erase.2 ⟨?_, he'⟩, hre'⟩
      rintro rfl
      exact hnt l hre'

/-- **Loop Lemma** (Lemma 5.7.1). -/
theorem loop_lemma {G G' : Graph} (hR : Reachable I G) :
    Fwd I G G' → CompleteBwd I G' G := by
  rintro ⟨e, hs, rfl⟩
  obtain ⟨hu, heq⟩ := loop_fwd hR hs
  exact ⟨e, hu, heq.symm⟩

theorem loop_lemma' {G G' : Graph} (hR : Reachable I G) :
    CompleteBwd I G G' → Fwd I G' G := by
  rintro ⟨e, hu, rfl⟩
  obtain ⟨hs, heq⟩ := loop_bwd hR hu
  exact ⟨e, hs, heq.symm⟩

/-- Two forward edges are *concurrent* (Definition 5.7.2, restricted to the
location clause, which is the only one the graph layer can observe) when no live
location read by both is rewritten by either. Freshness of the produced keys is
expressed by the disjointness of the tails. -/
def ConcurrentFwd (e₁ e₂ : Edge) : Prop :=
  Disjoint e₁.tail e₂.tail ∧
  ∀ n l, Res.loc n l ∈ e₁.head → Res.loc n l ∈ e₂.head →
    (∀ i, Res.loc n i ∉ e₁.tail) ∧ (∀ i, Res.loc n i ∉ e₂.tail)

lemma ValidStep.insert_concurrent {G : Graph} {e₁ e₂ : Edge}
    (hs₁ : ValidStep I G e₁) (hs₂ : ValidStep I G e₂) (hc : ConcurrentFwd e₁ e₂) :
    ValidStep I (insert e₁ G) e₂ := by
  have hsub : G ⊆ insert e₁ G := Finset.subset_insert e₁ G
  refine ⟨hs₂.1, fun r hr => (hs₂.2.1 r hr).imp_right (Produced.mono hsub), ?_, ?_⟩
  · intro r hr
    refine ⟨(hs₂.2.2.1 r hr).1, ?_⟩
    rintro ⟨k, hk, hrk⟩
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact Finset.disjoint_left.1 hc.1 hrk hr
    · exact (hs₂.2.2.1 r hr).2 ⟨k, hk, hrk⟩
  · intro n l hn hl hnt
    obtain ⟨hpos, hal, hnk⟩ := hs₂.2.2.2 n l hn hl hnt
    refine ⟨hpos, hal.imp_right (Produced.mono hsub), ?_⟩
    rintro ⟨hl', k, hk, hk1, hk2⟩
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact (hc.2 n l hk1 hn).1 _ hk2
    · exact hnk ⟨hl', k, hk, hk1, hk2⟩

lemma ConcurrentFwd.symm {e₁ e₂ : Edge} (h : ConcurrentFwd e₁ e₂) : ConcurrentFwd e₂ e₁ :=
  ⟨h.1.symm, fun n l h₂ h₁ => (h.2 n l h₁ h₂).symm⟩

/-- **Square Property** (Lemma 5.7.2): two concurrent forward steps can be
performed in either order and reach the same graph. -/
theorem square_property {G : Graph} {e₁ e₂ : Edge}
    (hs₁ : ValidStep I G e₁) (hs₂ : ValidStep I G e₂) (hc : ConcurrentFwd e₁ e₂) :
    ValidStep I (insert e₁ G) e₂ ∧ ValidStep I (insert e₂ G) e₁ ∧
      insert e₂ (insert e₁ G) = insert e₁ (insert e₂ G) :=
  ⟨hs₁.insert_concurrent hs₂ hc, hs₂.insert_concurrent hs₁ hc.symm,
    Finset.insert_comm e₂ e₁ G⟩

/-- **Well-Foundedness** (Lemma 5.7.4): there is no infinite backward
computation, since each backward step removes an edge. -/
theorem wellFounded_bwd : WellFounded fun G' G => CompleteBwd I G G' := by
  refine Subrelation.wf ?_ (measure fun G : Graph => G.card).wf
  rintro G' G ⟨e, hu, rfl⟩
  exact Finset.card_erase_lt_of_mem hu.1

/-- **Backward Transitions are Independent** (Lemma 5.7.3): two distinct
backward steps from the same graph remove different edges, and each remains
enabled after the other. -/
theorem backward_independent {G : Graph} {e₁ e₂ : Edge} (hR : Reachable I G)
    (h₁ : CanUndo I G e₁) (h₂ : CanUndo I G e₂) (hne : e₁ ≠ e₂) :
    CanUndo I (G.erase e₁) e₂ := by
  obtain ⟨he₂, halive, hmax⟩ := h₂
  refine ⟨Finset.mem_erase.2 ⟨hne.symm, he₂⟩, ?_, ?_⟩
  · intro n l hn hl hnt
    obtain ⟨hpos, hal, hnk⟩ := halive n l hn hl hnt
    refine ⟨hpos, ?_, fun hk => hnk (hk.mono (Finset.erase_subset e₁ G))⟩
    rcases hal with h | ⟨k, hk, hrk⟩
    · exact Or.inl h
    · refine Or.inr ⟨k, Finset.mem_erase.2 ⟨?_, hk⟩, hrk⟩
      rintro rfl
      -- `e₁` produced `n_l`, which `e₂` reads: then `e₁` could not be undone.
      obtain ⟨b, hb⟩ := hR.inv.nonempty e₂ he₂
      exact h₁.2.2 _ hrk b (Relation.TransGen.single ⟨e₂, he₂, hn, hb⟩)
  · intro a ha b hab
    exact hmax a ha b (hab.mono (Finset.erase_subset e₁ G))

end RevHoles
