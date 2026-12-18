import RevHoles.CooperativeFixed

/-!
# The filter functions `ξ` and `φ` (Lemmas 5.4.1 and 5.5.1 of the thesis)

A filter computes the part of a causal graph that a system can still see after
failures: `ξ` for non-cooperative systems, `φ` for cooperative ones. The thesis
states that each filter commutes with its backward semantics:

```
 S  ──⇝──▶ S₁
 │ξ        │ξ          (and the same square for φ and ⇝co)
 ▼         ▼
 S₂ ──⇝──▶ S'
```

and supports this with two auxiliary results (coherence of the filter, and
commutation of `ξ` with the consequence operator `𝒞`).

We read the filters at the level of graphs, as everywhere else in this
development, and show:

* `ξ`: the square of Lemma 5.4.1 fails, even when the bottom arrow may be any
  number of steps (`XiCounterexample.xi_square_fails`). The two auxiliary results
  of the appendix (coherence of `ξ`, and `𝒞(ξ(Ψ)) = ξ(𝒞(Ψ))`) fail on the same
  three-edge graph.
* `φ`: the square of Lemma 5.5.1 fails as well, even with any number of steps at
  the bottom (`PhiCounterexample.phi_square_fails`), for the thesis' rule
  `undo-kill-cooperative` read literally (`CoopBwd`: `k ∈ e` is head or tail).
  Here the filtered graph `φ(Ψ₁)` reads a failure record it has dropped.
  The counterexample relies on the thesis' `loc`, which places a message in
  flight at its sender: when the sender dies, the message counts as dead.

Both counterexamples were found by enumerating small reachable graphs
(`tools/filter_check.py`).
-/

namespace RevHoles

section Defs

variable (I : Set Res)

/-! ## The filters -/

/-- An edge kept by `ξ_Ψ`: the kill of `n_λ` whose failure has not been
followed by any later incarnation of `n`, or an edge that mentions an alive
location. (The thesis writes `e^H ∩ e^T` in the second clause; no edge of the
calculus has a location in both, so we read `e^H ∪ e^T`. The counterexample
below works under both readings.) -/
def XiKeep (G : Graph) (e : Edge) : Prop :=
  (∃ n l, 0 < l ∧ Res.loc n l ∈ e.head ∧ Res.loc n (-l) ∈ e.tail ∧
      ∀ l', ¬ Causes G (.loc n (-l)) (.loc n l')) ∨
    ∃ n l, Res.loc n l ∈ e.head ∪ e.tail ∧ Alive I G n l

open Classical in
/-- `ξ_{Gi}(G)`: the edges of `G` kept by the filter indexed by `Gi`. -/
noncomputable def Xi (Gi G : Graph) : Graph := G.filter (XiKeep I Gi)

/-- An edge kept by `φ_Ψ`: the creation of a remembered incarnation, the kill
of a remembered incarnation, or any edge whose head reads a remembered process
("edges reading a process that has an alive descendant are always kept"). -/
def PhiKeep (G : Graph) (e : Edge) : Prop :=
  (∃ m g, 0 < g ∧ Res.loc m g ∈ e.tail ∧ LocRemembered I G m g) ∨
    (∃ n l, 0 < l ∧ Res.loc n l ∈ e.head ∧ Res.loc n (-l) ∈ e.tail ∧
      LocRemembered I G n l) ∨
    ∃ k ∈ e.head, k.isKey ∧ Remembered I G k

open Classical in
/-- `φ_{Gi}(G)`. -/
noncomputable def Phi (Gi G : Graph) : Graph := G.filter (PhiKeep I Gi)

/-! ## Backward steps only shrink the graph -/

variable {I}

lemma NCBwd.subset {G G' : Graph} (h : NCBwd I G G') : G' ⊆ G := by
  cases h with
  | undoStep _ _ => exact Finset.erase_subset _ _
  | undoFailures => exact Finset.sdiff_subset

lemma NCBwd.star_subset {G G' : Graph} (h : Relation.ReflTransGen (NCBwd I) G G') :
    G' ⊆ G := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact (NCBwd.subset h).trans ih

lemma CoopBwd.subset {G G' : Graph} (h : CoopBwd I G G') : G' ⊆ G := by
  cases h with
  | undoStep _ _ => exact Finset.erase_subset _ _
  | undoKill _ _ _ _ _ _ =>
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_erase] at hx
    exact hx.1.2.1

end Defs

/-! ## `ξ` does not commute with the non-cooperative semantics

`⊥ = 0`, `n = 1`. Two processes start on `⊥`.

```
e1 : ⊥ creates n      κ0, ⊥₁, n₀    → κ2, n₁
e2 : n is killed      κ2, n₁        → κ3, n₋₁
e3 : ⊥ recreates n    κ1, ⊥₁, n₋₁   → κ4, n₂
```

In `Ψ = {e1,e2,e3}` the failure `e2` has been followed by the re-creation, and
`e2` mentions no alive location, so `ξ` drops it. Undoing the re-creation `e3`
gives `Ψ₁ = {e1,e2}`, where `e2` is the last failure of `n`, so `ξ` keeps it.
Hence `ξ(Ψ₁) ⊄ ξ(Ψ)`, and no backward derivation from `ξ(Ψ)` reaches `ξ(Ψ₁)`:
the filtered system has forgotten a failure that the unfiltered one restores. -/

namespace XiCounterexample

def I0 : Finset Res := {.key 0, .key 1, .loc 0 1, .loc 1 0}
def I : Set Res := {r | r ∈ I0}
instance : DecidablePred (· ∈ I) := fun r => inferInstanceAs (Decidable (r ∈ I0))

def e1 : Edge := ⟨{.key 0, .loc 0 1, .loc 1 0}, {.key 2, .loc 1 1}⟩
def e2 : Edge := ⟨{.key 2, .loc 1 1}, {.key 3, .loc 1 (-1)}⟩
def e3 : Edge := ⟨{.key 1, .loc 0 1, .loc 1 (-1)}, {.key 4, .loc 1 2}⟩

def G1 : Graph := {e1, e2}
def G : Graph := insert e3 G1

macro "valid_step" : tactic =>
  `(tactic| exact ⟨by decide, by decide, by decide, readLocsAlive_of_check _ (by decide)⟩)

theorem reachable : Reachable I G := by
  have h1 : Reachable I {e1} := by
    simpa using Reachable.step (I := I) (e := e1) Reachable.empty (by valid_step)
  have h2 : Reachable I G1 := by
    have := Reachable.step (e := e2) h1 (by valid_step)
    rwa [show insert e2 {e1} = G1 by decide] at this
  exact Reachable.step h2 (by valid_step)

/-- Undoing the re-creation is a non-cooperative step. -/
theorem step : NCBwd I G G1 := by
  have h : G.erase e3 = G1 := by decide
  rw [← h]
  refine NCBwd.undoStep ⟨by decide, readLocsAlive_of_check _ (by decide), ?_⟩ ?_
  · intro a ha b hab
    obtain ⟨c, k, hk, hak, -⟩ := hab.exists_step1
    have : ∀ k ∈ G, ∀ a ∈ e3.tail, a ∉ k.head := by decide
    exact this k hk a ha hak
  · rintro ⟨n, l, hl, hh, ht⟩
    simp only [e3, Finset.mem_insert, Finset.mem_singleton, Res.loc.injEq,
      reduceCtorEq, false_or] at hh ht
    omega

/-- `e2` mentions no alive location of `Ψ`, and `n₋₁` caused `n₂`. -/
lemma e2_not_keep : ¬ XiKeep I G e2 := by
  rintro (⟨n, l, hl, hh, ht, hno⟩ | ⟨n, l, hmem, halive⟩)
  · simp only [e2, Finset.mem_insert, Finset.mem_singleton, Res.loc.injEq,
      reduceCtorEq, false_or] at hh
    obtain ⟨rfl, rfl⟩ := hh
    exact hno 2 (Relation.TransGen.single ⟨e3, by decide, by decide, by decide⟩)
  · simp only [e2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Res.loc.injEq,
      reduceCtorEq, false_or] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd halive (by decide)

/-- In `Ψ₁`, `e2` is the last failure of `n`. -/
lemma e2_keep : XiKeep I G1 e2 := by
  refine Or.inl ⟨1, 1, by decide, by decide, by decide, fun l' hc => ?_⟩
  obtain ⟨c, k, hk, hak, -⟩ := hc.exists_step1
  have : ∀ k ∈ G1, Res.loc 1 (-1) ∉ k.head := by decide
  exact this k hk hak

theorem e2_not_mem : e2 ∉ Xi I G G := by
  classical
  simp only [Xi, Finset.mem_filter]; exact fun h => e2_not_keep h.2

theorem e2_mem : e2 ∈ Xi I G1 G1 := by
  classical
  simp only [Xi, Finset.mem_filter]; exact ⟨by decide, e2_keep⟩

/-- **The `ξ` square fails**, even with any number of steps at the bottom. -/
theorem xi_square_fails :
    Reachable I G ∧ NCBwd I G G1 ∧ ¬ Relation.ReflTransGen (NCBwd I) (Xi I G G) (Xi I G1 G1) :=
  ⟨reachable, step, fun h => e2_not_mem (NCBwd.star_subset h e2_mem)⟩

/-- **Coherence of `ξ` (appendix proposition) fails**: `Ψ \ Ψ₁ = {e3}` contains no kill, yet
`ξ_Ψ(Ψ₁) ≠ ξ_{Ψ₁}(Ψ₁)`. -/
theorem xi_coherence_fails :
    (∀ e ∈ G \ G1, ¬ IsKill e) ∧ Xi I G G1 ≠ Xi I G1 G1 := by
  classical
  refine ⟨fun e he => ?_, fun h => ?_⟩
  · have : e = e3 := by
      simp only [Finset.mem_sdiff] at he
      have : ∀ e ∈ G, e ∉ G1 → e = e3 := by decide
      exact this e he.1 he.2
    subst this
    rintro ⟨n, l, hl, hh, ht⟩
    simp only [e3, Finset.mem_insert, Finset.mem_singleton, Res.loc.injEq,
      reduceCtorEq, false_or] at hh ht
    omega
  · have := e2_mem; rw [← h] at this
    simp only [Xi, Finset.mem_filter] at this
    exact e2_not_keep this.2

/-- **`ξ` does not commute with `𝒞` (appendix lemma)**: `e3` is a consequence of the
failure of `n₁` and is kept by `ξ`, but in `ξ(Ψ)` no failure is recorded. -/
theorem xi_cons_fails : Cons (Xi I G G) ≠ Xi I G (Cons G) := by
  classical
  intro h
  have hin : e3 ∈ Xi I G (Cons G) := by
    simp only [Xi, Cons, Finset.mem_filter]
    refine ⟨⟨by decide, 1, 1, by decide, .loc 1 2, by decide, ?_⟩, Or.inr ⟨1, 2, by decide, by decide⟩⟩
    exact Relation.TransGen.tail (b := .loc 1 (-1))
      (Relation.TransGen.single ⟨e2, by decide, by decide, by decide⟩)
      ⟨e3, by decide, by decide, by decide⟩
  rw [← h] at hin
  simp only [Cons, Finset.mem_filter] at hin
  obtain ⟨-, n, l, ⟨hl, k, hk, hh, ht⟩, -⟩ := hin
  simp only [Xi, Finset.mem_filter] at hk
  have hkill : ∀ k ∈ G, ∀ r ∈ k.head, ∀ s ∈ k.tail,
      (match r, s with
        | .loc n l, .loc m i => decide (n = m ∧ 0 < l ∧ i = -l)
        | _, _ => false) = true → k = e2 := by decide
  obtain rfl := hkill k hk.1 _ hh _ ht (by simp [hl])
  exact e2_not_keep hk.2

end XiCounterexample

/-! ## `φ` does not commute with the cooperative semantics

`⊥ = 0`, `n = 1`. Two processes start on `⊥`.

```
e1 : ⊥ creates n          κ0, ⊥₁, n₀    → κ2, n₁
e2 : fork on n            κ2, n₁        → κ3, κ4
e3 : spawn towards ⊥      κ3, n₁        → κ5
e4 : n is killed          κ4, n₁        → κ6, n₋₁
e5 : ⊥ recreates n        κ1, ⊥₁, n₋₁   → κ7, n₂
e6 : the spawn arrives    κ5, ⊥₁        → κ8
```

In `Ψ` the process κ8 is alive on `⊥`, so κ0, κ2, κ3, κ5 and `n₁` are
remembered, and κ1 is remembered through κ7 on the alive `n₂`: `φ(Ψ) = Ψ`.
Undoing the arrival `e6` removes the only live descendant of `n₁`'s processes:
in `Ψ₁ = Ψ \ {e6}` only κ1 is remembered, and `φ(Ψ₁) = {e5}`. This graph reads
`n₋₁` without its producer `e4`. A cooperative derivation can only remove the
kill `e4` by `undo-kill-cooperative`, which also removes its consequence `e5`.
So no derivation, of any length, goes from `φ(Ψ)` to `φ(Ψ₁)`.

The argument uses `loc(κ5) = n₁`: the thesis' `loc` places the message κ5, still
in flight in `Ψ₁`, at its sender. If a message in flight counted as alive, κ3,
κ2 and κ0 would stay remembered and `φ(Ψ₁) = Ψ₁`. -/

namespace PhiCounterexample

def I0 : Finset Res := {.key 0, .key 1, .loc 0 1, .loc 1 0}
def I : Set Res := {r | r ∈ I0}
instance : DecidablePred (· ∈ I) := fun r => inferInstanceAs (Decidable (r ∈ I0))

def e1 : Edge := ⟨{.key 0, .loc 0 1, .loc 1 0}, {.key 2, .loc 1 1}⟩
def e2 : Edge := ⟨{.key 2, .loc 1 1}, {.key 3, .key 4}⟩
def e3 : Edge := ⟨{.key 3, .loc 1 1}, {.key 5}⟩
def e4 : Edge := ⟨{.key 4, .loc 1 1}, {.key 6, .loc 1 (-1)}⟩
def e5 : Edge := ⟨{.key 1, .loc 0 1, .loc 1 (-1)}, {.key 7, .loc 1 2}⟩
def e6 : Edge := ⟨{.key 5, .loc 0 1}, {.key 8}⟩

def G1 : Graph := {e1, e2, e3, e4, e5}
def G : Graph := insert e6 G1

macro "valid_step" : tactic =>
  `(tactic| exact ⟨by decide, by decide, by decide, readLocsAlive_of_check _ (by decide)⟩)

theorem reachable : Reachable I G := by
  have h1 : Reachable I {e1} := by
    simpa using Reachable.step (I := I) (e := e1) Reachable.empty (by valid_step)
  have h2 := Reachable.step (e := e2) h1 (by valid_step)
  have h3 := Reachable.step (e := e3) h2 (by valid_step)
  have h4 := Reachable.step (e := e4) h3 (by valid_step)
  have h5 := Reachable.step (e := e5) h4 (by valid_step)
  have h5' : Reachable I G1 := by
    rwa [show insert e5 (insert e4 (insert e3 (insert e2 {e1}))) = G1 by decide] at h5
  exact Reachable.step h5' (by valid_step)

theorem step : CoopBwd I G G1 := by
  have h : G.erase e6 = G1 := by decide
  rw [← h]
  refine CoopBwd.undoStep ⟨by decide, readLocsAlive_of_check _ (by decide), ?_⟩ ?_
  · intro a ha b hab
    obtain ⟨c, k, hk, hak, -⟩ := hab.exists_step1
    have : ∀ k ∈ G, ∀ a ∈ e6.tail, a ∉ k.head := by decide
    exact this k hk a ha hak
  · rintro ⟨n, l, hl, hh, ht⟩
    simp [e6] at ht

/-! ### In `Ψ`, everything is kept -/

lemma ps {H : Graph} {e : Edge} {a b : Res} (he : e ∈ H) (ha : a ∈ e.head) (hb : b ∈ e.tail)
    (hak : a.isKey = true) (hbk : b.isKey = true) : ProcStep H a b := ⟨e, he, ha, hb, hak, hbk⟩

lemma k8_on_bot : LocOf G (.key 8) 0 1 :=
  ⟨e6, by decide, by decide, Or.inr ⟨by decide, fun m i h => by simp [e6] at h⟩⟩

lemma rem_k5 : Remembered I G (.key 5) :=
  ⟨.key 8, .single (ps (e := e6) (by decide) (by decide) (by decide) rfl rfl), 0, 1, k8_on_bot,
    by decide⟩
lemma rem_k3 : Remembered I G (.key 3) :=
  ⟨.key 8, .head (b := .key 5) (ps (e := e3) (by decide) (by decide) (by decide) rfl rfl)
    (.single (ps (e := e6) (by decide) (by decide) (by decide) rfl rfl)), 0, 1, k8_on_bot,
    by decide⟩
lemma rem_k2 : Remembered I G (.key 2) :=
  ⟨.key 8, .head (b := .key 3) (ps (e := e2) (by decide) (by decide) (by decide) rfl rfl)
    (.head (b := .key 5) (ps (e := e3) (by decide) (by decide) (by decide) rfl rfl)
      (.single (ps (e := e6) (by decide) (by decide) (by decide) rfl rfl))), 0, 1, k8_on_bot,
    by decide⟩
lemma rem_k0 : Remembered I G (.key 0) :=
  ⟨.key 8, .head (b := .key 2) (ps (e := e1) (by decide) (by decide) (by decide) rfl rfl)
    (.head (b := .key 3) (ps (e := e2) (by decide) (by decide) (by decide) rfl rfl)
      (.head (b := .key 5) (ps (e := e3) (by decide) (by decide) (by decide) rfl rfl)
        (.single (ps (e := e6) (by decide) (by decide) (by decide) rfl rfl)))), 0, 1, k8_on_bot,
    by decide⟩

/-- κ1 is remembered in any graph containing `e5` where `n₂` is alive. -/
lemma rem_k1 {H : Graph} (he : e5 ∈ H) (ha : Alive I H 1 2) : Remembered I H (.key 1) :=
  ⟨.key 7, .single (ps he (by decide) (by decide) rfl rfl), 1, 2,
    ⟨e5, he, by decide, Or.inl (by decide)⟩, ha⟩

theorem phi_G : Phi I G G = G := by
  classical
  refine Finset.filter_true_of_mem fun e he => ?_
  simp only [G, G1, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr ⟨.key 5, by decide, rfl, rem_k5⟩)
  · exact Or.inr (Or.inr ⟨.key 0, by decide, rfl, rem_k0⟩)
  · exact Or.inr (Or.inr ⟨.key 2, by decide, rfl, rem_k2⟩)
  · exact Or.inr (Or.inr ⟨.key 3, by decide, rfl, rem_k3⟩)
  · exact Or.inr (Or.inl ⟨1, 1, by decide, by decide, by decide,
      ⟨.key 2, ⟨e1, by decide, by decide, Or.inl (by decide)⟩, rem_k2⟩⟩)
  · exact Or.inr (Or.inr ⟨.key 1, by decide, rfl, rem_k1 (by decide) (by decide)⟩)

/-! ### In `Ψ₁`, only the re-creation is kept -/

/-- The processes of `n₁` and their descendants. -/
def D : Finset Res := {.key 2, .key 3, .key 4, .key 5, .key 6}
def S0 : Finset Res := insert (.key 0) D

def noAlive (H : Graph) : Res → Bool
  | .loc n l => !decide (Alive I H n l)
  | _ => true

def isLoc : Res → Bool
  | .loc _ _ => true
  | _ => false

lemma transGen_closed {α : Type*} {r : α → α → Prop} {S : Set α} {a b : α}
    (h : Relation.TransGen r a b) (hstep : ∀ x y, r x y → (x = a ∨ x ∈ S) → y ∈ S) :
    b ∈ S := by
  induction h with
  | single h => exact hstep _ _ h (Or.inl rfl)
  | tail _ h ih => exact hstep _ _ h (Or.inr ih)

/-- A key of `S0` has all its descendants in `D`, none of which sits on an
alive location: it is not remembered in `Ψ₁`. -/
lemma not_rem {k : Res} (hk : k ∈ S0) : ¬ Remembered I G1 k := by
  rintro ⟨k', hc, n, l, ⟨e, he, hk'e, hloc⟩, ha⟩
  have hD : k' ∈ (D : Set Res) := by
    refine transGen_closed hc ?_
    rintro x y ⟨e, he, hx, hy, hxk, hyk⟩ hxS
    have hcl : ∀ e ∈ G1, ∀ x ∈ e.head, ∀ y ∈ e.tail, x.isKey = true → y.isKey = true →
        x ∈ S0 → y ∈ D := by decide
    refine hcl e he x hx y hy hxk hyk ?_
    rcases hxS with rfl | h
    · exact hk
    · exact Finset.mem_insert_of_mem h
  have hchk : ∀ e ∈ G1, (∃ k ∈ D, k ∈ e.tail) → (∀ r ∈ e.tail, noAlive G1 r = true) ∧
      ((∃ r ∈ e.tail, isLoc r = true) ∨ ∀ r ∈ e.head, noAlive G1 r = true) := by decide
  obtain ⟨ht, hh⟩ := hchk e he ⟨k', hD, hk'e⟩
  rcases hloc with h | ⟨h, hno⟩
  · have := ht _ h; simp [noAlive, ha] at this
  · rcases hh with ⟨r, hr, hl⟩ | hh
    · cases r with
      | key _ => simp [isLoc] at hl
      | loc m i => exact hno m i hr
    · have := hh _ h; simp [noAlive, ha] at this

lemma n1_not_rem : ¬ LocRemembered I G1 1 1 := by
  rintro ⟨k, ⟨e, he, hke, hloc⟩, hrem⟩
  have hchk : ∀ e ∈ G1, (Res.loc 1 1 ∈ e.head ∪ e.tail) → ∀ k ∈ e.tail, k.isKey = true → k ∈ D := by
    decide
  have hkey : k.isKey = true := by
    by_contra hk
    exact hk (by
      obtain ⟨k', hc, -⟩ := hrem
      obtain ⟨c, ⟨e', -, -, -, hak, -⟩, -⟩ := Relation.TransGen.head'_iff.1 hc
      exact hak)
  refine not_rem (Finset.mem_insert_of_mem (hchk e he ?_ k hke hkey)) hrem
  rcases hloc with h | ⟨h, -⟩
  · exact Finset.mem_union_right _ h
  · exact Finset.mem_union_left _ h

lemma kill_is_e4 {H : Graph} (hH : H ⊆ G) {n : ℕ} {l : ℤ} {k : Edge} (hl : 0 < l) (hk : k ∈ H)
    (hh : Res.loc n l ∈ k.head) (ht : Res.loc n (-l) ∈ k.tail) : k = e4 ∧ n = 1 ∧ l = 1 := by
  have hkill : ∀ k ∈ G, ∀ r ∈ k.head, ∀ s ∈ k.tail,
      (match r, s with
        | .loc n l, .loc m i => decide (n = m ∧ 0 < l ∧ i = -l)
        | _, _ => false) = true → k = e4 ∧ r = .loc 1 1 := by decide
  obtain ⟨rfl, hr⟩ := hkill k (hH hk) _ hh _ ht (by simp [hl])
  simp only [Res.loc.injEq] at hr
  exact ⟨rfl, hr⟩

def posLoc : Res → Bool
  | .loc _ l => decide (0 < l)
  | _ => false

theorem phi_G1 : Phi I G1 G1 = {e5} := by
  classical
  ext e
  simp only [Phi, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨he, hkeep⟩
    by_contra hne
    have hchk : ∀ e ∈ G1, e ≠ e5 → (∀ r ∈ e.tail, posLoc r = true → r = .loc 1 1) ∧
        (∀ k ∈ e.head, k.isKey = true → k ∈ S0) := by decide
    obtain ⟨ht, hk⟩ := hchk e he hne
    rcases hkeep with ⟨m, g, hg, hm, hrem⟩ | ⟨n, l, hl, hn, hn', hrem⟩ | ⟨k, hkh, hkey, hrem⟩
    · obtain ⟨rfl, rfl⟩ := Res.loc.inj (ht _ hm (by simp [posLoc, hg]))
      exact n1_not_rem hrem
    · obtain ⟨-, rfl, rfl⟩ := kill_is_e4 (H := G1) (by decide) hl he hn hn'
      exact n1_not_rem hrem
    · exact not_rem (hk k hkh hkey) hrem
  · rintro rfl
    exact ⟨by decide, Or.inr (Or.inr ⟨.key 1, by decide, rfl, rem_k1 (by decide) (by decide)⟩)⟩

/-! ### No cooperative derivation separates `e5` from `e4` -/

lemma e4_isKill : IsKill e4 := ⟨1, 1, by decide, by decide, by decide⟩

/-- Along any cooperative derivation from `Ψ`, `e5` is present only if `e4` is. -/
lemma invariant {H : Graph} (h : Relation.ReflTransGen (CoopBwd I) G H) :
    H ⊆ G ∧ (e5 ∈ H → e4 ∈ H) := by
  induction h with
  | refl => exact ⟨le_rfl, fun _ => by decide⟩
  | tail _ hs ih =>
    obtain ⟨hsub, hinv⟩ := ih
    refine ⟨(CoopBwd.subset hs).trans hsub, ?_⟩
    cases hs with
    | undoStep _ hnk =>
      intro h5
      have h5' := Finset.mem_of_mem_erase h5
      refine Finset.mem_erase.2 ⟨fun heq => hnk (heq ▸ e4_isKill), hinv h5'⟩
    | @undoKill n l k hl hk hh ht _ _ =>
      obtain ⟨rfl, rfl, rfl⟩ := kill_is_e4 hsub hl hk hh ht
      intro h5
      simp only [Finset.mem_sdiff, Finset.mem_erase] at h5
      refine absurd ?_ h5.2
      simp only [ConsOf, Finset.mem_filter]
      exact ⟨h5.1.2.1, .loc 1 2, by decide, .single ⟨e5, h5.1.2.1, by decide, by decide⟩⟩

/-- **The `φ` square fails**, even with any number of steps at the bottom. -/
theorem phi_square_fails :
    Reachable I G ∧ CoopBwd I G G1 ∧
      ¬ Relation.ReflTransGen (CoopBwd I) (Phi I G G) (Phi I G1 G1) := by
  refine ⟨reachable, step, fun h => ?_⟩
  rw [phi_G, phi_G1] at h
  have := (invariant h).2 (by decide)
  exact absurd this (by decide)

end PhiCounterexample

end RevHoles
