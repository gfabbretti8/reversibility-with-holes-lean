import Mathlib

/-!
# Reversibility with Holes — the causal-graph layer

Formalization of the causal-graph part of Chapter 5 of G. Fabbretti's PhD thesis
*A Theory of Reversible Distributed Systems with Failures and Recovery*
(Université Grenoble Alpes, 2024), published in preliminary form as
*Reversibility with Holes* (RC 2024).

## Modelling choices

* A reversible system `Ψ ▷ κ̃ : L` is represented by its causal hypergraph `Ψ` only.
  In every backward rule of the chapter the configuration part is determined by
  the graph (the processes removed are exactly `keys(e^T)`), so nothing is lost
  for the soundness results.
* Resources are process keys `κ` and location resources `n_λ`. The incarnation
  is an integer: `λ > 0` is a live incarnation, `-λ` records the failure of
  incarnation `λ`, and `0` stands for "never existed" (as in the simple network
  `Σ`).
* The forward semantics is abstracted by a few invariants that every concrete
  rule of the calculus `sDπFR` satisfies (`ValidStep`): every resource read
  already exists, every resource written is fresh, every edge writes something,
  and locations that are read without being rewritten are alive. Results proved
  for this abstraction therefore hold for the concrete calculus.
* `I` is the set of initial resources: the keys of the bootstrap processes and
  the special location `⊥` (the thesis' well-formedness condition says that
  untraced processes live on `⊥`).
-/

namespace RevHoles

/-- Resources of the causal graph: process keys and location resources. -/
inductive Res where
  | key : ℕ → Res
  | loc : ℕ → ℤ → Res
  deriving DecidableEq

/-- A directed hyperedge `H → T`: resources read or consumed, resources produced. -/
structure Edge where
  head : Finset Res
  tail : Finset Res
  deriving DecidableEq

/-- A causal graph `Ψ` is a finite set of hyperedges. -/
abbrev Graph := Finset Edge

/-- One-step causality: `a` is read by an edge of `G` that produces `b`. -/
def Step1 (G : Graph) (a b : Res) : Prop := ∃ e ∈ G, a ∈ e.head ∧ b ∈ e.tail

/-- The causality relation `≺_Ψ` (Figure "Resources Causality Relation"). -/
def Causes (G : Graph) : Res → Res → Prop := Relation.TransGen (Step1 G)

/-- Resource `r` is produced by some edge of `G`. -/
def Produced (G : Graph) (r : Res) : Prop := ∃ e ∈ G, r ∈ e.tail

/-- Incarnation `l` of location `n` has been killed in `G`: `G` contains an edge
reading `n_l` and writing `n_{-l}` (the shape of rule `kill`). -/
def Killed (G : Graph) (n : ℕ) (l : ℤ) : Prop :=
  0 < l ∧ ∃ e ∈ G, Res.loc n l ∈ e.head ∧ Res.loc n (-l) ∈ e.tail

/-- The edge records a failure. -/
def IsKill (e : Edge) : Prop :=
  ∃ n l, 0 < l ∧ Res.loc n l ∈ e.head ∧ Res.loc n (-l) ∈ e.tail

variable (I : Set Res)

/-- `Ψ ⊢ n_l : alive`: the incarnation exists (initially or created in `G`) and
has not been killed. -/
def Alive (G : Graph) (n : ℕ) (l : ℤ) : Prop :=
  0 < l ∧ (Res.loc n l ∈ I ∨ Produced G (Res.loc n l)) ∧ ¬ Killed G n l

/-- Side condition shared by the forward rules and by `undo-step`: every live
location read by `e`, and not rewritten by `e`, is alive. -/
def ReadLocsAlive (G : Graph) (e : Edge) : Prop :=
  ∀ n l, Res.loc n l ∈ e.head → 0 < l → (∀ i, Res.loc n i ∉ e.tail) → Alive I G n l

/-! ## Forward semantics (abstracted) -/

/-- Invariants satisfied by every forward step of the common forward semantics. -/
def ValidStep (G : Graph) (e : Edge) : Prop :=
  e.tail.Nonempty ∧
  (∀ r ∈ e.head, r ∈ I ∨ Produced G r) ∧
  (∀ r ∈ e.tail, r ∉ I ∧ ¬ Produced G r) ∧
  ReadLocsAlive I G e

/-- A forward transition adds one valid edge. -/
def Fwd (G G' : Graph) : Prop := ∃ e, ValidStep I G e ∧ G' = insert e G

/-- Reachable causal graphs: those built by forward steps from the empty graph. -/
inductive Reachable : Graph → Prop
  | empty : Reachable ∅
  | step {G : Graph} {e : Edge} : Reachable G → ValidStep I G e → Reachable (insert e G)

/-! ## Complete backward semantics (rule `undo-step-complete`) -/

/-- Premises of `undo-step-complete`. -/
def CanUndo (G : Graph) (e : Edge) : Prop :=
  e ∈ G ∧ ReadLocsAlive I G e ∧ ∀ a ∈ e.tail, ∀ b, ¬ Causes G a b

/-- One step of the complete backward semantics `↜cp`. -/
def CompleteBwd (G G' : Graph) : Prop := ∃ e, CanUndo I G e ∧ G' = G.erase e

/-! ## Non-cooperative backward semantics -/

open Classical in
/-- The consequences operator `𝒞(Ψ)`: edges producing something caused by a dead
location. -/
noncomputable def Cons (G : Graph) : Graph :=
  G.filter fun e => ∃ n l, Killed G n l ∧ ∃ a ∈ e.tail, Causes G (Res.loc n l) a

/-- The non-cooperative backward semantics `↜nc`: rule `undo-step` (which may
not undo a failure) and the big-step rule `undo-failures`. -/
inductive NCBwd : Graph → Graph → Prop
  | undoStep {G : Graph} {e : Edge} : CanUndo I G e → ¬ IsKill e → NCBwd G (G.erase e)
  | undoFailures {G : Graph} : NCBwd G (G \ Cons G)

/-! ## Decidability (used to check concrete examples) -/

instance (G : Graph) (r : Res) : Decidable (Produced G r) :=
  inferInstanceAs (Decidable (∃ e ∈ G, r ∈ e.tail))

instance (G : Graph) (n : ℕ) (l : ℤ) : Decidable (Killed G n l) :=
  inferInstanceAs (Decidable (0 < l ∧ ∃ e ∈ G, Res.loc n l ∈ e.head ∧ Res.loc n (-l) ∈ e.tail))

instance [DecidablePred (· ∈ I)] (G : Graph) (n : ℕ) (l : ℤ) : Decidable (Alive I G n l) :=
  inferInstanceAs (Decidable (0 < l ∧ (Res.loc n l ∈ I ∨ Produced G (Res.loc n l)) ∧
    ¬ Killed G n l))

/-- The name of a location resource. -/
def Res.locName : Res → Option ℕ
  | .key _ => none
  | .loc n _ => some n

/-- A decidable check implying `ReadLocsAlive` on a concrete edge. -/
def readLocOK [DecidablePred (· ∈ I)] (G : Graph) (e : Edge) : Res → Bool
  | .key _ => true
  | .loc n l => decide (0 < l → (∀ r ∈ e.tail, r.locName ≠ some n) → Alive I G n l)

lemma readLocsAlive_of_check [DecidablePred (· ∈ I)] {G : Graph} {e : Edge}
    (h : ∀ r ∈ e.head, readLocOK I G e r = true) : ReadLocsAlive I G e := by
  intro n l hn hl hnt
  have := h _ hn
  simp only [readLocOK, decide_eq_true_eq] at this
  refine this hl fun r hr => ?_
  cases r with
  | key _ => simp [Res.locName]
  | loc m i =>
    simp only [Res.locName, ne_eq, Option.some.injEq]
    rintro rfl
    exact hnt i hr

/-- Structural invariants of reachable graphs. -/
structure Inv (G : Graph) : Prop where
  nonempty : ∀ e ∈ G, e.tail.Nonempty
  heads : ∀ e ∈ G, ∀ r ∈ e.head, r ∈ I ∨ Produced G r
  tails_notI : ∀ e ∈ G, ∀ r ∈ e.tail, r ∉ I
  unique : ∀ e₁ ∈ G, ∀ e₂ ∈ G, ∀ r, r ∈ e₁.tail → r ∈ e₂.tail → e₁ = e₂
  no_self : ∀ e ∈ G, ∀ r ∈ e.tail, r ∉ e.head

/-! ## Basic lemmas -/

section Lemmas

variable {I}

lemma Produced.mono {G H : Graph} (h : G ⊆ H) {r : Res} (hr : Produced G r) :
    Produced H r := by
  obtain ⟨e, he, hr⟩ := hr
  exact ⟨e, h he, hr⟩

lemma Killed.mono {G H : Graph} (h : G ⊆ H) {n : ℕ} {l : ℤ} (hk : Killed G n l) :
    Killed H n l := by
  obtain ⟨hl, e, he, h1, h2⟩ := hk
  exact ⟨hl, e, h he, h1, h2⟩

lemma Causes.exists_step1 {G : Graph} {a b : Res} (h : Causes G a b) :
    ∃ c, Step1 G a c := by
  induction h with
  | single h => exact ⟨_, h⟩
  | tail _ _ ih => exact ih

lemma Causes.mono {G H : Graph} (h : G ⊆ H) {a b : Res} (hc : Causes G a b) :
    Causes H a b := by
  induction hc with
  | single h₁ =>
    obtain ⟨e, he, h₁, h₂⟩ := h₁
    exact Relation.TransGen.single ⟨e, h he, h₁, h₂⟩
  | tail _ h₁ ih =>
    obtain ⟨e, he, h₁, h₂⟩ := h₁
    exact Relation.TransGen.tail ih ⟨e, h he, h₁, h₂⟩

lemma mem_Cons {G : Graph} {e : Edge} :
    e ∈ Cons G ↔ e ∈ G ∧ ∃ n l, Killed G n l ∧ ∃ a ∈ e.tail, Causes G (Res.loc n l) a := by
  classical
  simp [Cons]

lemma ValidStep.not_mem {G : Graph} {e : Edge} (hs : ValidStep I G e) : e ∉ G := by
  intro he
  obtain ⟨r, hr⟩ := hs.1
  exact (hs.2.2.1 r hr).2 ⟨e, he, hr⟩

theorem Reachable.inv {G : Graph} (hG : Reachable I G) : Inv I G := by
  induction hG with
  | empty => exact ⟨by simp, by simp, by simp, by simp, by simp⟩
  | @step G e _ hs ih =>
    obtain ⟨hne, hhd, htl, _⟩ := hs
    have hsub : G ⊆ insert e G := Finset.subset_insert e G
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hne
      · exact ih.nonempty x hx
    · intro x hx r hr
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact (hhd r hr).imp_right (Produced.mono hsub)
      · exact (ih.heads x hx r hr).imp_right (Produced.mono hsub)
    · intro x hx r hr
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact (htl r hr).1
      · exact ih.tails_notI x hx r hr
    · intro x hx y hy r hrx hry
      rcases Finset.mem_insert.1 hx with hxe | hxG
      · rcases Finset.mem_insert.1 hy with hye | hyG
        · rw [hxe, hye]
        · subst hxe
          exact absurd ⟨y, hyG, hry⟩ (htl r hrx).2
      · rcases Finset.mem_insert.1 hy with hye | hyG
        · subst hye
          exact absurd ⟨x, hxG, hrx⟩ (htl r hry).2
        · exact ih.unique x hxG y hyG r hrx hry
    · intro x hx r hr hrh
      rcases Finset.mem_insert.1 hx with rfl | hx
      · rcases hhd r hrh with h | h
        · exact (htl r hr).1 h
        · exact (htl r hr).2 h
      · exact ih.no_self x hx r hr hrh

end Lemmas

end RevHoles
