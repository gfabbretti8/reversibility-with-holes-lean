import RevHoles.Graph

/-!
# Soundness of the non-cooperative backward semantics (Theorem 5.7.2)

`undo-failures` removes the whole set `𝒞(Ψ)` in one step. We show that the
complete semantics can remove the same set one edge at a time.

The paper proof proceeds by induction on `|𝒞(Ψ)|`, removing an edge chosen by
Lemma D.2.1. That argument hides a subtlety: once the failure of a location is
undone, the location is alive again, so `𝒞` of the intermediate graph is not
`𝒞(Ψ)` minus the removed edges, and Lemma D.2.1 must be applied to a set that
stays fixed. We make the argument precise by fixing `D = 𝒞(Ψ)` and removing its
edges in *reverse chronological order*, following the forward history of `Ψ`.
At each point the most recent remaining edge of `D` is undoable:

* nothing produced by it has been read, because everything that read it later is
  itself in `D` (`𝒞` is closed under consequences) and was already removed;
* every location it read was alive when it fired, and a later failure of that
  location is a kill edge, which lies in `D` and was already removed.
-/

namespace RevHoles

variable {I : Set Res}

/-- `𝒞(Ψ)` is closed under consequences: anything reading a resource produced by
an edge of `𝒞(Ψ)` is in `𝒞(Ψ)` as well. -/
lemma Cons.closed {G : Graph} (hG : Inv I G) {e q : Edge} (he : e ∈ Cons G) (hq : q ∈ G)
    {a : Res} (ha : a ∈ e.tail) (haq : a ∈ q.head) : q ∈ Cons G := by
  rw [mem_Cons] at he ⊢
  obtain ⟨heG, n, l, hk, a₀, ha₀, hc⟩ := he
  refine ⟨hq, n, l, hk, ?_⟩
  obtain ⟨b, hb⟩ := hG.nonempty q hq
  refine ⟨b, hb, ?_⟩
  -- every resource produced by `e` is caused by `n_l`, since producers are unique
  have hca : Causes G (Res.loc n l) a := by
    obtain ⟨y, hxy, e', he', hy', ha₀'⟩ := Relation.TransGen.tail'_iff.1 hc
    obtain rfl := hG.unique e' he' e heG a₀ ha₀' ha₀
    exact Relation.TransGen.tail' hxy ⟨e', heG, hy', ha⟩
  exact Relation.TransGen.tail hca ⟨q, hq, haq, hb⟩

/-- Kill edges of a graph are always among its consequences. -/
lemma Cons.kill_mem {G : Graph} {k : Edge} (hk : k ∈ G) {n : ℕ} {l : ℤ} (hl : 0 < l)
    (h₁ : Res.loc n l ∈ k.head) (h₂ : Res.loc n (-l) ∈ k.tail) : k ∈ Cons G :=
  mem_Cons.2 ⟨hk, n, l, ⟨hl, k, hk, h₁, h₂⟩, _, h₂,
    Relation.TransGen.single ⟨k, hk, h₁, h₂⟩⟩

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

/-- Main lemma. `P` is a reachable prefix of the history of `G`; `Q` holds the
later edges that are not consequences of a failure. Then all consequences that
lie in `P` can be undone, most recent first, by the complete semantics. -/
theorem undo_cons_aux {G : Graph} (hG : Inv I G) {P : Graph} (hP : Reachable I P) :
    P ⊆ G → ∀ Q : Graph, Q ⊆ G → (∀ q ∈ Q, q ∉ Cons G) →
      Relation.ReflTransGen (CompleteBwd I) (P ∪ Q) ((P \ Cons G) ∪ Q) := by
  induction hP with
  | empty => intro _ Q _ _; simpa using Relation.ReflTransGen.refl
  | @step P e hP hs ih =>
    intro hsub Q hQ hQc
    have hPG : P ⊆ G := fun x hx => hsub (Finset.mem_insert_of_mem hx)
    have hPinv := hP.inv
    by_cases hec : e ∈ Cons G
    · have heQ : e ∉ Q := fun h => hQc e h hec
      -- the most recent edge `e` can be undone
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
            · exact hQc k hk (Cons.kill_mem (hQ hk) hl' hk₁ hk₂)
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
          · exact hQc k hk (Cons.closed hG hec (hQ hk) ha hak)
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

/-- **Theorem 5.7.2 (Soundness of the backward non-cooperative semantics).**
If `S ↜nc S'` then `S ↜cp* S'`. -/
theorem nc_sound {G G' : Graph} (hR : Reachable I G) (h : NCBwd I G G') :
    Relation.ReflTransGen (CompleteBwd I) G G' := by
  cases h with
  | undoStep hu _ => exact Relation.ReflTransGen.single ⟨_, hu, rfl⟩
  | undoFailures =>
    simpa using undo_cons_aux hR.inv hR (subset_refl G) ∅ (by simp) (by simp)

end RevHoles
