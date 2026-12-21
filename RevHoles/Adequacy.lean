import RevHoles.CalculusExamples
import RevHoles.NonCooperative

/-!
# Adequacy: `Alive` is `Σ(Ψ)`, and soundness for mixed histories

* `alive_iff_sigma`: on every graph of sDπFR, `Alive`, used by the backward
  rules, coincides with the thesis' `Σ(Ψ) ⊢ n_λ : alive`.
* `reachable_mixed`, `nc_sound_mixed`: `Reachable` is defined with forward steps
  only. Backward steps do not leave it, so Theorem 5.7.2 also covers systems
  whose past mixes forward and non-cooperative backward steps.
-/

namespace RevHoles

/-- On sDπFR graphs, an incarnation that exists is current or was killed. -/
theorem exists_cur_or_killed {net₀ : ℕ → ℤ} {N₀ : List (ℕ × Item)} (h0 : InitOK net₀ N₀)
    {S : Sys} (h : SReach net₀ N₀ S) : ∀ n l, 0 < l →
      (Res.loc n l ∈ Init net₀ (N₀.map Prod.fst) ∨ Produced S.G (.loc n l)) →
      NetIs net₀ S.G n l ∨ Killed S.G n l := by
  induction h with
  | init =>
    rintro n l _ (h | ⟨_, h, _⟩)
    · exact Or.inl (Or.inr ⟨by simp, h⟩)
    · simp at h
  | @step S S' hS hf ih =>
    intro n l hl hex
    have hinv := SReach.inv h0 hS
    obtain ⟨e', hG', hv, -, -⟩ := sfwd_edge h0 hS hf
    have hI := hinv.run.reachable.inv
    obtain ⟨hsub, hact, hstep, hnd, hlen, hfresh⟩ := hf
    rename_i G N L R W L' ks
    simp only at hG' hex ⊢ ih hinv hv hI
    set e := mkEdge L R ks W with he
    have hee : e' = e := by
      have h1 : e' ∈ insert e G := hG' ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.1 h1 with h | h
      · exact h
      · exact absurd h hv.not_mem
    subst hee
    have hself : ∀ r ∈ e.tail, r ∉ e.head := fun r hr h => by
      rcases hv.2.1 r h with h | h
      · exact (hv.2.2.1 r hr).1 h
      · exact (hv.2.2.1 r hr).2 h
    have hleaf : ∀ r ∈ e.tail, ∀ d ∈ G, r ∉ d.head := fun r hr d hd h => by
      rcases hI.heads d hd r h with h | h
      · exact (hv.2.2.1 r hr).1 h
      · exact (hv.2.2.1 r hr).2 h
    by_cases hnew : Res.loc n l ∈ e.tail
    · refine Or.inl (Or.inl ⟨e, Finset.mem_insert_self _ _, hnew, fun v' hc => ?_⟩)
      obtain ⟨_, d, hd, h1, _⟩ := hc.exists_step1
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact hself _ hnew h1
      · exact hleaf _ hnew d hd h1
    have hex' : Res.loc n l ∈ Init net₀ (N₀.map Prod.fst) ∨ Produced G (.loc n l) := by
      refine hex.imp_right ?_
      rintro ⟨d, hd, h⟩
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact absurd h hnew
      · exact ⟨d, hd, h⟩
    rcases ih n l hl hex' with hN | hK
    · by_cases hw : ∀ i, Res.loc n i ∉ e.tail
      · exact Or.inl ((netIs_other hleaf hself hw).2 hN)
      · push Not at hw
        obtain ⟨i, hi⟩ := hw
        right
        have hiW : Res.loc n i ∈ W := by
          rcases mem_mkEdge_tail.1 hi with ⟨_, _, h⟩ | h
          · simp at h
          · exact h
        have key : Res.loc n l ∈ R ∧ i = -l := by
          generalize hLs : L.map Prod.snd = Ls at hstep
          cases hstep with
          | kill hn hl' =>
            simp only [Finset.mem_singleton, Res.loc.injEq] at hiW
            obtain ⟨rfl, rfl⟩ := hiW
            have := hinv.uniq _ _ _ hN hn
            subst this; simp
          | createS hn hl' hm hg =>
            simp only [Finset.mem_singleton, Res.loc.injEq] at hiW
            obtain ⟨rfl, rfl⟩ := hiW
            have := hinv.uniq _ _ _ hN hm
            omega
          | _ => simp at hiW
        obtain ⟨hR, rfl⟩ := key
        exact ⟨hl, e, Finset.mem_insert_self _ _, mem_mkEdge_head.2 (Or.inr hR), hi⟩
    · exact Or.inr (hK.mono (Finset.subset_insert _ _))

/-- On sDπFR graphs, the graph-level `Alive` is the thesis' `Σ(Ψ) ⊢ n_l : alive`. -/
theorem alive_iff_sigma {net₀ : ℕ → ℤ} {N₀ : List (ℕ × Item)} (h0 : InitOK net₀ N₀)
    {S : Sys} (h : SReach net₀ N₀ S) (n : ℕ) (l : ℤ) :
    Alive (Init net₀ (N₀.map Prod.fst)) S.G n l ↔ (NetIs net₀ S.G n l ∧ 0 < l) :=
  ⟨fun ⟨hl, hex, hk⟩ => ⟨(exists_cur_or_killed h0 h n l hl hex).resolve_right hk, hl⟩,
   fun ⟨hn, hl⟩ => netIs_alive hn hl⟩



/-- Undoing an edge of a reachable graph gives a graph reachable by forward steps
alone. -/
theorem reachable_erase {I : Set Res} {G : Graph} (hR : Reachable I G) :
    ∀ e, CanUndo I G e → Reachable I (G.erase e) := by
  induction hR with
  | empty => rintro e ⟨h, _⟩; simp at h
  | @step G f hG hf ih =>
    intro e hu
    by_cases hef : e = f
    · subst hef; rwa [Finset.erase_insert hf.not_mem]
    have heG : e ∈ G := (Finset.mem_insert.1 hu.1).resolve_left hef
    have hsub : G ⊆ insert f G := Finset.subset_insert _ _
    have hinv := hG.inv
    have hu' : CanUndo I G e := by
      refine ⟨heG, fun n l hn hl hnt => ?_, fun a ha b hc => hu.2.2 a ha b (hc.mono hsub)⟩
      obtain ⟨_, _, hk⟩ := hu.2.1 n l hn hl hnt
      exact ⟨hl, hinv.heads e heG _ hn, fun h => hk (h.mono hsub)⟩
    rw [Finset.erase_insert_of_ne (Ne.symm hef)]
    have hprod : ∀ r ∈ f.head, r ∈ I ∨ Produced (G.erase e) r := fun r hr => by
      rcases hf.2.1 r hr with h | ⟨d, hd, h⟩
      · exact Or.inl h
      · refine Or.inr ⟨d, Finset.mem_erase.2 ⟨?_, hd⟩, h⟩
        rintro rfl
        obtain ⟨b, hb⟩ := hf.1
        exact hu.2.2 r h b (.single ⟨f, Finset.mem_insert_self _ _, hr, hb⟩)
    refine .step (ih e hu') ⟨hf.1, hprod, fun r hr => ⟨(hf.2.2.1 r hr).1,
      fun h => (hf.2.2.1 r hr).2 (h.mono (Finset.erase_subset _ _))⟩, ?_⟩
    intro n l hn hl hnt
    exact ⟨hl, hprod _ hn, fun h => (hf.2.2.2 n l hn hl hnt).2.2 (h.mono (Finset.erase_subset _ _))⟩

theorem reachable_cp_star {I : Set Res} {G H : Graph} (hR : Reachable I G)
    (h : Relation.ReflTransGen (CompleteBwd I) G H) : Reachable I H := by
  induction h with
  | refl => exact hR
  | tail _ hs ih => obtain ⟨e, hu, rfl⟩ := hs; exact reachable_erase ih e hu

/-- Any mix of forward and non-cooperative backward steps stays reachable. -/
theorem reachable_mixed {I : Set Res} {G H : Graph} (hR : Reachable I G)
    (h : Relation.ReflTransGen (fun A B => Fwd I A B ∨ NCBwd I A B) G H) : Reachable I H := by
  induction h with
  | refl => exact hR
  | tail _ hs ih =>
    rcases hs with ⟨e, hv, rfl⟩ | hs
    · exact .step ih hv
    · exact reachable_cp_star ih (nc_sound ih hs)

/-- **Theorem 5.7.2 for mixed histories.** -/
theorem nc_sound_mixed {I : Set Res} {G G' : Graph}
    (h : Relation.ReflTransGen (fun A B => Fwd I A B ∨ NCBwd I A B) ∅ G) (hs : NCBwd I G G') :
    Relation.ReflTransGen (CompleteBwd I) G G' :=
  nc_sound (reachable_mixed .empty h) hs

end RevHoles
