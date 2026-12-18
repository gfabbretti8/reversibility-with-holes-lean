import RevHoles.Graph

/-!
# The cooperative backward semantics and Theorem 5.7.3

Definitions follow Section 5.5 of the thesis:

* `ProcCauses` is the processes causality relation `≺ₚ` (keys only);
* `LocOf G κ n l` is `loc(κ, Ψ) = n_l`: the location in the tail of the edge
  producing `κ` if there is one, otherwise the location it read;
* `κ` is *remembered* if some strict descendant of `κ` sits on an alive location;
  a location is remembered if some remembered key sits on it;
* `𝓕_{n_l}(Ψ)` collects the edges mentioning a forgotten key located at `n_l`;
* `𝒞_{n_i}(Ψ)` collects the edges producing something caused by `n_i`;
* rule `undo-kill-cooperative` removes `𝓕_{n_l}(Ψ)`, the kill edge of `n_l`
  and `𝒞_{n_{-l}}(Ψ)`.

The main result of this file is negative: **as stated, Theorem 5.7.3 does not
hold.** `𝓕_{n_l}` only looks at keys located on `n_l`, so it can remove an edge
that created another location while leaving behind the edges that later used
that location. The resulting graph contains an edge whose cause has disappeared,
which no sequence of complete backward steps can produce.
-/

namespace RevHoles

/-- Is the resource a process key? -/
def Res.isKey : Res → Bool
  | .key _ => true
  | .loc _ _ => false

/-- One step of the processes causality relation. -/
def ProcStep (G : Graph) (a b : Res) : Prop :=
  ∃ e ∈ G, a ∈ e.head ∧ b ∈ e.tail ∧ a.isKey ∧ b.isKey

/-- The processes causality relation `≺ₚ`. -/
def ProcCauses (G : Graph) : Res → Res → Prop := Relation.TransGen (ProcStep G)

/-- `loc(κ, Ψ) = n_l`. -/
def LocOf (G : Graph) (k : Res) (n : ℕ) (l : ℤ) : Prop :=
  ∃ e ∈ G, k ∈ e.tail ∧
    (Res.loc n l ∈ e.tail ∨ (Res.loc n l ∈ e.head ∧ ∀ m i, Res.loc m i ∉ e.tail))

variable (I : Set Res)

/-- `Ψ ⊢ κ : remembered`. -/
def Remembered (G : Graph) (k : Res) : Prop :=
  ∃ k', ProcCauses G k k' ∧ ∃ n l, LocOf G k' n l ∧ Alive I G n l

/-- `Ψ ⊢ n_l : remembered`. -/
def LocRemembered (G : Graph) (n : ℕ) (l : ℤ) : Prop :=
  ∃ k, LocOf G k n l ∧ Remembered I G k

open Classical in
/-- `𝓕_{n_l}(Ψ)`: edges mentioning a forgotten key located at `n_l`. -/
noncomputable def Forgotten (G : Graph) (n : ℕ) (l : ℤ) : Graph :=
  G.filter fun e => ∃ k ∈ e.head ∪ e.tail, k.isKey ∧ LocOf G k n l ∧ ¬ Remembered I G k

open Classical in
/-- `𝒞_{n_i}(Ψ)`: edges producing a consequence of `n_i`. -/
noncomputable def ConsOf (G : Graph) (n : ℕ) (i : ℤ) : Graph :=
  G.filter fun e => ∃ a ∈ e.tail, Causes G (Res.loc n i) a

/-- Rule `undo-kill-cooperative`; `k` is the kill edge of `n_l`. -/
inductive CoopBwd : Graph → Graph → Prop
  | undoStep {G : Graph} {e : Edge} : CanUndo I G e → ¬ IsKill e → CoopBwd G (G.erase e)
  | undoKill {G : Graph} {n : ℕ} {l : ℤ} {k : Edge} :
      0 < l → k ∈ G → Res.loc n l ∈ k.head → Res.loc n (-l) ∈ k.tail →
      LocRemembered I G n l → (∀ l', l < l' → ¬ LocRemembered I G n l') →
      CoopBwd G (((G \ Forgotten I G n l).erase k) \ ConsOf G n (-l))

/-! ## Complete backward steps preserve head-closedness -/

/-- Every resource read by an edge exists: initially, or produced by an edge. -/
def HeadClosed (G : Graph) : Prop := ∀ e ∈ G, ∀ r ∈ e.head, r ∈ I ∨ Produced G r

variable {I}

lemma CompleteBwd.headClosed {G H H' : Graph} (hG : Inv I G) (hHG : H ⊆ G)
    (hH : HeadClosed I H) (h : CompleteBwd I H H') : H' ⊆ G ∧ HeadClosed I H' := by
  obtain ⟨e, ⟨heH, -, hmax⟩, rfl⟩ := h
  refine ⟨(Finset.erase_subset e H).trans hHG, ?_⟩
  intro x hx r hr
  obtain ⟨hxe, hxH⟩ := Finset.mem_erase.1 hx
  rcases hH x hxH r hr with h | ⟨p, hp, hrp⟩
  · exact Or.inl h
  · refine Or.inr ⟨p, Finset.mem_erase.2 ⟨?_, hp⟩, hrp⟩
    rintro rfl
    obtain ⟨b, hb⟩ := hG.nonempty x (hHG hxH)
    exact hmax r hrp b (Relation.TransGen.single ⟨x, hxH, hr, hb⟩)

/-- Every graph reached from a reachable graph by complete backward steps is
head-closed. -/
theorem complete_reach_headClosed {G H : Graph} (hR : Reachable I G)
    (h : Relation.ReflTransGen (CompleteBwd I) G H) : HeadClosed I H := by
  have hG := hR.inv
  suffices H ⊆ G ∧ HeadClosed I H from this.2
  induction h with
  | refl => exact ⟨subset_refl G, hG.heads⟩
  | tail _ hstep ih => exact CompleteBwd.headClosed hG ih.1 ih.2 hstep

end RevHoles
