import RevHoles.Cooperative
import RevHoles.Closed

/-!
# A repaired cooperative rule, and its soundness

`Counterexample.lean` shows that `undo-kill-cooperative` can leave behind edges
whose causes it removed. The repair has two parts.

1. **Head reading.** `𝓕ᴴ_{n_l}(Ψ)` collects the edges *performed* by a forgotten
   process located at `n_l`, i.e. with a forgotten key in their head. This is the
   reading that matches the filter `φ` ("edges reading a remembered process are
   kept"), and it no longer removes a fork whose other branch is remembered.
2. **Closure.** The rule removes `𝓕*`, the least set containing `𝓕ᴴ_{n_l}(Ψ)`
   and the kill of `n_l` that is closed under consequences and under failures of
   the locations it reads (`Closed`).

The closure contains `𝒞_{n_{-l}}(Ψ)` (`consOf_subset_forgottenStar`), so the
repaired rule removes at least what the original rule removes, apart from forks
wrongly caught by the head ∪ tail reading.

Soundness is then an instance of the undo lemma `undo_closed`.
-/

namespace RevHoles

variable (I : Set Res)

open Classical in
/-- `𝓕ᴴ_{n_l}(Ψ)`: edges whose head reads a forgotten process located at `n_l`. -/
noncomputable def ForgottenH (G : Graph) (n : ℕ) (l : ℤ) : Graph :=
  G.filter fun e => ∃ k ∈ e.head, k.isKey ∧ LocOf G k n l ∧ ¬ Remembered I G k

/-- The thesis' rule `undo-kill-cooperative` under the *head reading* of `𝓕`
(`k ∈ e` read as `k ∈ e^H`, as in the filter `φ`): only edges performed by a
forgotten process of `n_l` are removed. -/
inductive CoopBwdHead : Graph → Graph → Prop
  | undoStep {G : Graph} {e : Edge} : CanUndo I G e → ¬ IsKill e → CoopBwdHead G (G.erase e)
  | undoKill {G : Graph} {n : ℕ} {l : ℤ} {k : Edge} :
      0 < l → k ∈ G → Res.loc n l ∈ k.head → Res.loc n (-l) ∈ k.tail →
      LocRemembered I G n l → (∀ l', l < l' → ¬ LocRemembered I G n l') →
      CoopBwdHead G (((G \ ForgottenH I G n l).erase k) \ ConsOf G n (-l))

/-- The least set of edges of `G` containing `S` that is closed under
consequences and under failures of read locations. -/
inductive InClosure (G S : Graph) : Edge → Prop
  | seed {e : Edge} : e ∈ S → e ∈ G → InClosure G S e
  | feed {d e : Edge} : InClosure G S d → e ∈ G → Feeds d e → InClosure G S e
  | kill {d k : Edge} {n : ℕ} {l : ℤ} :
      InClosure G S d → ReadsLive d n l → k ∈ G → KillOf k n l → InClosure G S k

open Classical in
/-- The closure of `S` in `G`, as a finite set. -/
noncomputable def closure (G S : Graph) : Graph := G.filter (InClosure G S)

/-- `𝓕*`: what the repaired rule removes when undoing the kill `k` of `n_l`. -/
noncomputable def ForgottenStar (G : Graph) (n : ℕ) (l : ℤ) (k : Edge) : Graph :=
  closure G (insert k (ForgottenH I G n l))

/-- The repaired cooperative backward semantics. -/
inductive CoopBwdFixed : Graph → Graph → Prop
  | undoStep {G : Graph} {e : Edge} : CanUndo I G e → ¬ IsKill e → CoopBwdFixed G (G.erase e)
  | undoKill {G : Graph} {n : ℕ} {l : ℤ} {k : Edge} :
      0 < l → k ∈ G → Res.loc n l ∈ k.head → Res.loc n (-l) ∈ k.tail →
      LocRemembered I G n l → (∀ l', l < l' → ¬ LocRemembered I G n l') →
      CoopBwdFixed G (G \ ForgottenStar I G n l k)

variable {I}

lemma InClosure.mem {G S : Graph} {e : Edge} (h : InClosure G S e) : e ∈ G := by
  cases h with
  | seed _ h => exact h
  | feed _ h _ => exact h
  | kill _ _ h _ => exact h

lemma mem_closure {G S : Graph} {e : Edge} : e ∈ closure G S ↔ InClosure G S e := by
  classical
  simp only [closure, Finset.mem_filter, and_iff_right_iff_imp]
  exact InClosure.mem

lemma closure_closed (G S : Graph) : Closed G (closure G S) where
  sub := fun _ h => (mem_closure.1 h).mem
  feeds := fun _ hd _ he hf => mem_closure.2 (.feed (mem_closure.1 hd) he hf)
  kills := fun _ hd _ _ hr _ hk hkk => mem_closure.2 (.kill (mem_closure.1 hd) hr hk hkk)

lemma subset_closure {G S : Graph} (h : S ⊆ G) : S ⊆ closure G S :=
  fun _ he => mem_closure.2 (.seed he (h he))

lemma Causes.produced {G : Graph} {a b : Res} (h : Causes G a b) : Produced G b := by
  induction h with
  | single h => obtain ⟨e, he, -, hb⟩ := h; exact ⟨e, he, hb⟩
  | tail _ h => obtain ⟨e, he, -, hb⟩ := h; exact ⟨e, he, hb⟩

/-- The repaired set contains `𝒞_{n_{-l}}(Ψ)`, the consequences of the failure. -/
theorem consOf_subset_forgottenStar {G : Graph} (hG : Inv I G) {n : ℕ} {l : ℤ} {k : Edge}
    (hk : k ∈ G) (hk₂ : Res.loc n (-l) ∈ k.tail) :
    ConsOf G n (-l) ⊆ ForgottenStar I G n l k := by
  classical
  have hkS : InClosure G (insert k (ForgottenH I G n l)) k := .seed (by simp) hk
  -- every producer of a consequence of `n_{-l}` is in the closure
  have key : ∀ a, Causes G (Res.loc n (-l)) a → ∀ e ∈ G, a ∈ e.tail →
      InClosure G (insert k (ForgottenH I G n l)) e := by
    intro a ha
    induction ha with
    | single h =>
      obtain ⟨e', he', h₁, h₂⟩ := h
      intro e he hae
      obtain rfl := hG.unique e he e' he' _ hae h₂
      exact .feed hkS he ⟨_, hk₂, h₁⟩
    | @tail b c hb h ih =>
      obtain ⟨e', he', h₁, h₂⟩ := h
      intro e he hce
      obtain rfl := hG.unique e he e' he' _ hce h₂
      obtain ⟨p, hp, hbp⟩ := Causes.produced hb
      exact .feed (ih p hp hbp) he ⟨b, hbp, h₁⟩
  intro e he
  simp only [ConsOf, Finset.mem_filter] at he
  obtain ⟨heG, a, ha, hc⟩ := he
  exact mem_closure.2 (key a hc e heG ha)

/-- The kill being undone is removed. -/
lemma kill_mem_forgottenStar {G : Graph} {n : ℕ} {l : ℤ} {k : Edge} (hk : k ∈ G) :
    k ∈ ForgottenStar I G n l k :=
  mem_closure.2 (.seed (Finset.mem_insert_self _ _) hk)

/-- Every edge performed by a forgotten process of `n_l` is removed. -/
lemma forgottenH_subset {G : Graph} {n : ℕ} {l : ℤ} {k : Edge} :
    ForgottenH I G n l ⊆ ForgottenStar I G n l k := by
  classical
  intro e he
  exact mem_closure.2 (.seed (Finset.mem_insert_of_mem he) (Finset.filter_subset _ _ he))

/-- **Soundness of the repaired cooperative semantics.** If `S ↜co* S'` with the
repaired rule, then `S ↜cp* S'`. -/
theorem coop_fixed_sound {G G' : Graph} (hR : Reachable I G) (h : CoopBwdFixed I G G') :
    Relation.ReflTransGen (CompleteBwd I) G G' := by
  cases h with
  | undoStep hu _ => exact Relation.ReflTransGen.single ⟨_, hu, rfl⟩
  | undoKill => exact undo_closed hR (closure_closed _ _)

end RevHoles
