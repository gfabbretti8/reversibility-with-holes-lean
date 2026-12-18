import RevHoles.Closed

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

/-- `𝒞(Ψ)` is closed in the sense of `Closed`. -/
lemma Cons.isClosed {G : Graph} (hG : Inv I G) : Closed G (Cons G) where
  sub := fun _ h => (mem_Cons.1 h).1
  feeds := fun _ hd _ he ⟨_, ha, hae⟩ => Cons.closed hG hd he ha hae
  kills := fun _ _ _ _ ⟨_, hl, _⟩ k hk ⟨h₁, h₂⟩ => Cons.kill_mem hk hl h₁ h₂

/-- **Theorem 5.7.2 (Soundness of the backward non-cooperative semantics).**
If `S ↜nc S'` then `S ↜cp* S'`. -/
theorem nc_sound {G G' : Graph} (hR : Reachable I G) (h : NCBwd I G G') :
    Relation.ReflTransGen (CompleteBwd I) G G' := by
  cases h with
  | undoStep hu _ => exact Relation.ReflTransGen.single ⟨_, hu, rfl⟩
  | undoFailures =>
    exact undo_closed hR (Cons.isClosed hR.inv)

end RevHoles
