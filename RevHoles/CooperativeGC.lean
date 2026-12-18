import RevHoles.CooperativeFixed

/-!
# Cooperative soundness up to garbage

`CooperativeFixed.lean` makes the cooperative rule sound on raw graphs, but only by
closing the removed set under *failures* too: if a forgotten process acted on a
location that later died for unrelated reasons, that death (and all that followed
it) has to be undone as well. Here we take the other route.

**Rule.** `undo-kill-cooperative` removes `𝓓`, the closure of `𝓕ᴴ_{n_l}(Ψ)` and
the kill of `n_l` under consequences only.

**Garbage.** A set `X` of edges of `H` is *garbage* when

* **nothing exited it**: no edge of `H` outside `X` reads anything produced by `X`;
* **it is stuck behind a death**: every edge of `X` leads, through consequences
  and through the deaths of locations it used, to an edge of `X` that acted on a
  location whose failure is still recorded in `H`, outside `X`.

Informally: the work happened on, or only flowed into, a node that is gone, and
no trace of it ever left. Nobody can observe it.

**Theorem.** If `Ψ ↜co Ψ'` then the complete semantics reaches some `H` with
`Ψ' ⊆ H` and `H \ Ψ'` garbage. The cooperative step is the complete one followed
by garbage collection.

`H` is obtained by removing the largest part `𝓓₀ ⊆ 𝓓` that the complete semantics
*can* remove: the edges whose whole upward cone (consequences and failures of
read locations) stays inside `𝓓`.
-/

namespace RevHoles

variable (I : Set Res)

/-- Closure of `S` in `G` under consequences only. -/
inductive InFeeds (G S : Graph) : Edge → Prop
  | seed {e : Edge} : e ∈ S → e ∈ G → InFeeds G S e
  | feed {d e : Edge} : InFeeds G S d → e ∈ G → Feeds d e → InFeeds G S e

open Classical in
/-- The closure as a finite set. -/
noncomputable def feedsClosure (G S : Graph) : Graph := G.filter (InFeeds G S)

/-- `𝓓`: what the rule removes when undoing the kill `k` of `n_l`. -/
noncomputable def ForgottenD (G : Graph) (n : ℕ) (l : ℤ) (k : Edge) : Graph :=
  feedsClosure G (insert k (ForgottenH I G n l))

/-- The cooperative semantics with the consequence-closed rule. -/
inductive CoopBwdGC : Graph → Graph → Prop
  | undoStep {G : Graph} {e : Edge} : CanUndo I G e → ¬ IsKill e → CoopBwdGC G (G.erase e)
  | undoKill {G : Graph} {n : ℕ} {l : ℤ} {k : Edge} :
      0 < l → k ∈ G → Res.loc n l ∈ k.head → Res.loc n (-l) ∈ k.tail →
      LocRemembered I G n l → (∀ l', l < l' → ¬ LocRemembered I G n l') →
      CoopBwdGC G (G \ ForgottenD I G n l k)

/-- One step of the upward cone in `H`: `b` reads something `a` produced, or `b`
is the failure of a location that `a` needs alive. -/
def Dep (H : Graph) (a b : Edge) : Prop :=
  b ∈ H ∧ (Feeds a b ∨ ∃ n l, ReadsLive a n l ∧ KillOf b n l)

/-- `X` is garbage in `H`. -/
structure Garbage (H X : Graph) : Prop where
  sub : X ⊆ H
  /-- Nothing exited `X`. -/
  sealed : ∀ x ∈ X, ∀ q ∈ H, Feeds x q → q ∈ X
  /-- Every edge of `X` is stuck behind a failure that `H` still records. -/
  stuck : ∀ x ∈ X, ∃ y, Relation.ReflTransGen (fun a b => a ∈ X ∧ b ∈ X ∧ Dep H a b) x y ∧
    y ∈ X ∧ ∃ n l k, ReadsLive y n l ∧ k ∈ H ∧ k ∉ X ∧ KillOf k n l

variable {I}

lemma InFeeds.mem {G S : Graph} {e : Edge} (h : InFeeds G S e) : e ∈ G := by
  cases h with
  | seed _ h => exact h
  | feed _ h _ => exact h

lemma mem_feedsClosure {G S : Graph} {e : Edge} : e ∈ feedsClosure G S ↔ InFeeds G S e := by
  classical
  simp only [feedsClosure, Finset.mem_filter, and_iff_right_iff_imp]
  exact InFeeds.mem

/-! ## The removable core `𝓓₀` -/

section Core

variable {G D : Graph}

open Classical in
/-- `𝓓₀`: the edges of `D` whose whole upward cone in `G` stays inside `D`. -/
noncomputable def core (G D : Graph) : Graph :=
  D.filter fun x => ∀ y, Relation.ReflTransGen (Dep G) x y → y ∈ D

lemma mem_core {x : Edge} :
    x ∈ core G D ↔ x ∈ D ∧ ∀ y, Relation.ReflTransGen (Dep G) x y → y ∈ D := by
  classical
  simp [core]

lemma core_closed (hDG : D ⊆ G) : Closed G (core G D) where
  sub := fun x hx => hDG (mem_core.1 hx).1
  feeds := by
    intro d hd e he hf
    have hd' := mem_core.1 hd
    refine mem_core.2 ⟨hd'.2 e (.single ⟨he, Or.inl hf⟩), fun y hy => hd'.2 y ?_⟩
    exact Relation.ReflTransGen.head ⟨he, Or.inl hf⟩ hy
  kills := by
    intro d hd n l hr k hk hkk
    have hd' := mem_core.1 hd
    have hdep : Dep G d k := ⟨hk, Or.inr ⟨n, l, hr, hkk⟩⟩
    exact mem_core.2 ⟨hd'.2 k (.single hdep), fun y hy => hd'.2 y (.head hdep hy)⟩

lemma core_subset : core G D ⊆ D := fun _ hx => (mem_core.1 hx).1

/-- Membership in `H \ G'` where `H = G \ core` and `G' = G \ D`. -/
lemma mem_gap {x : Edge} (hDG : D ⊆ G) :
    x ∈ (G \ core G D) \ (G \ D) ↔ x ∈ D ∧ x ∉ core G D := by
  simp only [Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨hG, hC⟩, hn⟩
    exact ⟨by by_contra h; exact hn ⟨hG, h⟩, hC⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨hDG h₁, h₂⟩, fun h => h.2 h₁⟩

/-- Walking up the cone from an edge of `D` to an edge outside `D`, there is a
first exit; all the edges before it are in the gap. -/
lemma first_exit {y : Edge} (hy : y ∉ D) {x : Edge} (hxy : Relation.ReflTransGen (Dep G) x y) :
    x ∈ D → ∃ z, Relation.ReflTransGen
        (fun a b => (a ∈ D ∧ a ∉ core G D) ∧ (b ∈ D ∧ b ∉ core G D) ∧ Dep G a b) x z ∧
      z ∈ D ∧ z ∉ core G D ∧ ∃ w, Dep G z w ∧ w ∉ D := by
  -- an edge of `D` that reaches `y` is not in the core
  have notcore : ∀ x, Relation.ReflTransGen (Dep G) x y → x ∉ core G D :=
    fun x h hc => hy ((mem_core.1 hc).2 y h)
  induction hxy using Relation.ReflTransGen.head_induction_on with
  | refl => intro h; exact absurd h hy
  | @head x x' hdep hrest ih =>
    intro hx
    by_cases hx' : x' ∈ D
    · obtain ⟨z, hz, hzD, hzc, w, hw, hwD⟩ := ih hx'
      refine ⟨z, .head ⟨⟨hx, notcore x (.head hdep hrest)⟩, ⟨hx', notcore x' hrest⟩, hdep⟩ hz,
        hzD, hzc, w, hw, hwD⟩
    · exact ⟨x, .refl, hx, notcore x (.head hdep hrest), x', hdep, hx'⟩

end Core

/-! ## Soundness up to garbage -/

/-- Generic form: removing a consequence-closed set `D` is the same as removing
its core with the complete semantics, up to garbage. -/
theorem sound_mod_garbage {G D : Graph} (hR : Reachable I G) (hDG : D ⊆ G)
    (hD : ∀ d ∈ D, ∀ e ∈ G, Feeds d e → e ∈ D) :
    ∃ H, Relation.ReflTransGen (CompleteBwd I) G H ∧ G \ D ⊆ H ∧ Garbage H (H \ (G \ D)) := by
  refine ⟨G \ core G D, undo_closed hR (core_closed hDG), ?_, ?_⟩
  · exact Finset.sdiff_subset_sdiff (subset_refl G) core_subset
  · refine ⟨Finset.sdiff_subset, ?_, ?_⟩
    · intro x hx q hq hf
      obtain ⟨hxD, -⟩ := (mem_gap hDG).1 hx
      have hqG : q ∈ G := (Finset.mem_sdiff.1 hq).1
      exact (mem_gap hDG).2 ⟨hD x hxD q hqG hf, (Finset.mem_sdiff.1 hq).2⟩
    · intro x hx
      obtain ⟨hxD, hxc⟩ := (mem_gap hDG).1 hx
      -- `x` is not in the core: its cone leaves `D`
      have : ∃ y, Relation.ReflTransGen (Dep G) x y ∧ y ∉ D := by
        by_contra hne
        push_neg at hne
        exact hxc (mem_core.2 ⟨hxD, hne⟩)
      obtain ⟨y, hxy, hyD⟩ := this
      obtain ⟨z, hz, hzD, hzc, w, ⟨hwG, hw⟩, hwD⟩ := first_exit hyD hxy hxD
      -- the exit is not a consequence (`D` is closed under those): it is a failure
      rcases hw with hf | ⟨n, l, hr, hk⟩
      · exact absurd (hD z hzD w hwG hf) hwD
      have hwH : w ∈ G \ core G D := Finset.mem_sdiff.2 ⟨hwG, fun h => hwD (core_subset h)⟩
      refine ⟨z, ?_, (mem_gap hDG).2 ⟨hzD, hzc⟩, n, l, w, hr, hwH, ?_, hk⟩
      · refine Relation.ReflTransGen.mono ?_ _ _ hz
        rintro a b ⟨ha, hb, hab⟩
        refine ⟨(mem_gap hDG).2 ha, (mem_gap hDG).2 hb, ?_, hab.2⟩
        exact Finset.mem_sdiff.2 ⟨hDG hb.1, hb.2⟩
      · intro h; exact hwD ((mem_gap hDG).1 h).1

/-- **Soundness of the cooperative semantics up to garbage.** If `Ψ ↜co Ψ'`, the
complete semantics reaches some `H` that contains `Ψ'` and differs from it only by
garbage. -/
theorem coop_sound_mod_garbage {G G' : Graph} (hR : Reachable I G) (h : CoopBwdGC I G G') :
    ∃ H, Relation.ReflTransGen (CompleteBwd I) G H ∧ G' ⊆ H ∧ Garbage H (H \ G') := by
  cases h with
  | undoStep hu _ =>
    refine ⟨_, .single ⟨_, hu, rfl⟩, subset_refl _, ?_⟩
    refine ⟨by simp, by simp, by simp⟩
  | @undoKill n l k =>
    have hDG : ForgottenD I G n l k ⊆ G := fun _ h => (mem_feedsClosure.1 h).mem
    exact sound_mod_garbage hR hDG fun d hd e he hf =>
      mem_feedsClosure.2 (.feed (mem_feedsClosure.1 hd) he hf)

end RevHoles
