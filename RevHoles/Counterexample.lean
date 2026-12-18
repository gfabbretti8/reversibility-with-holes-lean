import RevHoles.Progress

/-!
# A counterexample to Theorem 5.7.3 (soundness of the cooperative semantics)

Locations: `⊥ = 0`, `n = 1`, `q = 2`.

```
e1 : ⊥ creates n                     κ0, ⊥₁, n₀   → κ1, n₁
e2 : fork on n                       κ1, n₁       → κ2, κ3
e3 : fork on n                       κ3, n₁       → κ4, κ5
e4 : spawn towards ⊥ (commit) on n   κ2, n₁       → κ6
e5 : spawn arrives on ⊥              κ6, ⊥₁       → κ7
e6 : n creates q                     κ4, n₁, q₀   → κ8, q₁
e7 : fork on q                       κ8, q₁       → κ9, κ10
e8 : q is killed                     κ9, q₁       → κ11, q₋₁
e9 : n is killed                     κ5, n₁       → κ12, n₋₁
```

`n₁` is dead and remembered (κ2 has the live descendant κ7 on `⊥₁`), and no
later incarnation of `n` exists, so `undo-kill-cooperative` applies to `n₁`.
The key κ4 sits on `n₁` and all its descendants live on the dead `q`, so κ4 is
forgotten and `e6 ∈ 𝓕_{n₁}`. But `e7`, which reads κ8 and `q₁` produced by
`e6`, mentions no key located on `n₁`: it survives. The result contains `e7`
without `e6`, which is not head-closed, hence not reachable by complete
backward steps.
-/

namespace RevHoles.Counterexample

open RevHoles

/-- The bootstrap process on `⊥`, the location `⊥` itself, and the "never existed"
markers `m₀` read by the first creation of each location (`Σ(m) = 0`). -/
def I0 : Finset Res := {.key 0, .loc 0 1, .loc 1 0, .loc 2 0}
def I : Set Res := {r | r ∈ I0}

instance : DecidablePred (· ∈ I) := fun r => inferInstanceAs (Decidable (r ∈ I0))

def e1 : Edge := ⟨{.key 0, .loc 0 1, .loc 1 0}, {.key 1, .loc 1 1}⟩
def e2 : Edge := ⟨{.key 1, .loc 1 1}, {.key 2, .key 3}⟩
def e3 : Edge := ⟨{.key 3, .loc 1 1}, {.key 4, .key 5}⟩
def e4 : Edge := ⟨{.key 2, .loc 1 1}, {.key 6}⟩
def e5 : Edge := ⟨{.key 6, .loc 0 1}, {.key 7}⟩
def e6 : Edge := ⟨{.key 4, .loc 1 1, .loc 2 0}, {.key 8, .loc 2 1}⟩
def e7 : Edge := ⟨{.key 8, .loc 2 1}, {.key 9, .key 10}⟩
def e8 : Edge := ⟨{.key 9, .loc 2 1}, {.key 11, .loc 2 (-1)}⟩
def e9 : Edge := ⟨{.key 5, .loc 1 1}, {.key 12, .loc 1 (-1)}⟩

def G1 : Graph := {e1}
def G2 : Graph := insert e2 G1
def G3 : Graph := insert e3 G2
def G4 : Graph := insert e4 G3
def G5 : Graph := insert e5 G4
def G6 : Graph := insert e6 G5
def G7 : Graph := insert e7 G6
def G8 : Graph := insert e8 G7
def G : Graph := insert e9 G8

/-- Decide `ValidStep` on a concrete edge. -/
macro "valid_step" : tactic =>
  `(tactic| exact ⟨by decide, by decide, by decide, readLocsAlive_of_check _ (by decide)⟩)

theorem reachable : Reachable I G := by
  have h1 : Reachable I G1 := by
    have := Reachable.step (I := I) (e := e1) Reachable.empty (by valid_step)
    simpa [G1] using this
  have h2 : Reachable I G2 := Reachable.step h1 (by valid_step)
  have h3 : Reachable I G3 := Reachable.step h2 (by valid_step)
  have h4 : Reachable I G4 := Reachable.step h3 (by valid_step)
  have h5 : Reachable I G5 := Reachable.step h4 (by valid_step)
  have h6 : Reachable I G6 := Reachable.step h5 (by valid_step)
  have h7 : Reachable I G7 := Reachable.step h6 (by valid_step)
  have h8 : Reachable I G8 := Reachable.step h7 (by valid_step)
  exact Reachable.step h8 (by valid_step)

/-! ### `n₁` is remembered -/

/-- κ2 ≺ₚ κ6 ≺ₚ κ7. -/
lemma k2_k7 : Relation.TransGen (ProcStep G) (.key 2) (.key 7) :=
  Relation.TransGen.tail (b := .key 6)
    (Relation.TransGen.single ⟨e4, by decide, by decide, by decide, rfl, rfl⟩)
    ⟨e5, by decide, by decide, by decide, rfl, rfl⟩

/-- κ7 is a process on the alive `⊥₁`. -/
lemma k7_on_bot : LocOf G (.key 7) 0 1 := by
  refine ⟨e5, by decide, by decide, Or.inr ⟨by decide, ?_⟩⟩
  intro m i h; simp [e5] at h

theorem n_remembered : LocRemembered I G 1 1 := by
  refine ⟨.key 2, ⟨e2, by decide, by decide, Or.inr ⟨by decide, ?_⟩⟩, ?_⟩
  · intro m i h; simp [e2] at h
  · exact ⟨.key 7, k2_k7, 0, 1, k7_on_bot, by decide⟩

/-- Bound on the incarnations of `n` that appear in `G`. -/
def nBound : Res → Bool
  | .loc 1 l => decide (l ≤ 1)
  | _ => true

theorem n_later_forgotten : ∀ l', 1 < l' → ¬ LocRemembered I G 1 l' := by
  rintro l' hl ⟨k, ⟨e, he, -, hloc⟩, -⟩
  have hb : ∀ e ∈ G, ∀ r ∈ e.head ∪ e.tail, nBound r = true := by decide
  have hmem : Res.loc 1 l' ∈ e.head ∪ e.tail := by
    rcases hloc with h | ⟨h, -⟩
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ h
  have := hb e he _ hmem
  simp only [nBound, decide_eq_true_eq] at this
  omega

/-! ### κ4 is forgotten, so `e6` is removed -/

/-- Descendants of κ4 stay in this set. -/
def desc4 : Finset Res := {.key 8, .key 9, .key 10, .key 11}

lemma transGen_closed {α : Type*} {r : α → α → Prop} {S : Set α} {a b : α}
    (h : Relation.TransGen r a b) (hstep : ∀ x y, r x y → (x = a ∨ x ∈ S) → y ∈ S) :
    b ∈ S := by
  induction h with
  | single h => exact hstep _ _ h (Or.inl rfl)
  | tail _ h ih => exact hstep _ _ h (Or.inr ih)

/-- Check that no location of an edge producing `k'` is alive. -/
def noAliveLoc (H : Graph) : Res → Bool
  | .loc n l => !decide (Alive I H n l)
  | _ => true

theorem k4_forgotten : ¬ Remembered I G (.key 4) := by
  rintro ⟨k', hc, n, l, ⟨e, he, hk', hloc⟩, halive⟩
  have hdesc : k' ∈ (desc4 : Set Res) := by
    refine transGen_closed hc ?_
    rintro x y ⟨e, he, hx, hy, hxk, hyk⟩ hxS
    have hcl : ∀ e ∈ G, ∀ x ∈ e.head, ∀ y ∈ e.tail,
        x.isKey = true → y.isKey = true → (x = .key 4 ∨ x ∈ desc4) → y ∈ desc4 := by
      decide
    exact hcl e he x hx y hy hxk hyk hxS
  have hchk : ∀ k' ∈ desc4, ∀ e ∈ G, k' ∈ e.tail →
      ∀ r ∈ e.head ∪ e.tail, noAliveLoc G r = true := by decide
  have hmem : Res.loc n l ∈ e.head ∪ e.tail := by
    rcases hloc with h | ⟨h, -⟩
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ h
  have := hchk k' hdesc e he hk' _ hmem
  simp only [noAliveLoc, Bool.not_eq_true', decide_eq_false_iff_not] at this
  exact this halive

/-- κ4 is located on `n₁`. -/
lemma k4_on_n : LocOf G (.key 4) 1 1 := by
  refine ⟨e3, by decide, by decide, Or.inr ⟨by decide, ?_⟩⟩
  intro m i h; simp [e3] at h

theorem e6_forgotten : e6 ∈ Forgotten I G 1 1 := by
  simp only [Forgotten, Finset.mem_filter]
  exact ⟨by decide, .key 4, by decide, rfl, k4_on_n, k4_forgotten⟩

/-! ### `e7` survives -/

lemma mem_e7 : ∀ k ∈ e7.head ∪ e7.tail,
    k = .key 8 ∨ k = .key 9 ∨ k = .key 10 ∨ k = .loc 2 1 := by decide
lemma prod8 : ∀ e ∈ G, Res.key 8 ∈ e.tail → e = e6 := by decide
lemma prod9 : ∀ e ∈ G, Res.key 9 ∈ e.tail → e = e7 := by decide
lemma prod10 : ∀ e ∈ G, Res.key 10 ∈ e.tail → e = e7 := by decide
lemma prodq1 : ∀ e ∈ G, Res.loc 2 1 ∈ e.tail → e = e6 := by decide
lemma no_n_minus : ∀ e ∈ G, Res.loc 1 (-1) ∉ e.head := by decide

/-- No key of `e7` is located on `n₁`. -/
theorem e7_not_forgotten : e7 ∉ Forgotten I G 1 1 := by
  intro h
  simp only [Forgotten, Finset.mem_filter] at h
  obtain ⟨-, k, hk, -, ⟨e, he, hke, hl⟩, -⟩ := h
  rcases mem_e7 k hk with rfl | rfl | rfl | rfl
  · -- κ8 is produced by `e6`, whose tail contains the location `q₁`
    obtain rfl := prod8 e he hke
    rcases hl with h | ⟨-, h⟩
    · exact absurd h (by decide)
    · exact h 2 1 (by decide)
  · obtain rfl := prod9 e he hke
    rcases hl with h | ⟨h, -⟩ <;> exact absurd h (by decide)
  · obtain rfl := prod10 e he hke
    rcases hl with h | ⟨h, -⟩ <;> exact absurd h (by decide)
  · obtain rfl := prodq1 e he hke
    rcases hl with h | ⟨-, h⟩
    · exact absurd h (by decide)
    · exact h 2 1 (by decide)

lemma not_cons {e : Edge} : e ∉ ConsOf G 1 (-1) := by
  intro h
  simp only [ConsOf, Finset.mem_filter] at h
  obtain ⟨-, a, -, hc⟩ := h
  obtain ⟨c, e, he, h₁, -⟩ := hc.exists_step1
  exact no_n_minus e he h₁

/-! ### The literal (head ∪ tail) reading of `𝓕` -/

noncomputable def G' : Graph := ((G \ Forgotten I G 1 1).erase e9) \ ConsOf G 1 (-1)

theorem coop_step : CoopBwd I G G' :=
  CoopBwd.undoKill (k := e9) (by decide) (by decide) (by decide) (by decide)
    n_remembered n_later_forgotten

theorem G'_not_headClosed : ¬ HeadClosed I G' := by
  intro h
  have he7 : e7 ∈ G' := by
    simp only [G', Finset.mem_sdiff, Finset.mem_erase]
    exact ⟨⟨by decide, by decide, e7_not_forgotten⟩, not_cons⟩
  rcases h e7 he7 (.key 8) (by decide) with hI | ⟨p, hp, hpt⟩
  · exact absurd hI (by decide)
  · have hpG : p ∈ G := by
      simp only [G', Finset.mem_sdiff, Finset.mem_erase] at hp
      exact hp.1.2.1
    obtain rfl := prod8 p hpG hpt
    simp only [G', Finset.mem_sdiff, Finset.mem_erase] at hp
    exact hp.1.2.2 e6_forgotten

/-- **Theorem 5.7.3 fails** under the literal reading of `𝓕`. -/
theorem coop_not_sound :
    ∃ (I : Set Res) (G G' : Graph), Reachable I G ∧ CoopBwd I G G' ∧
      ¬ Relation.ReflTransGen (CompleteBwd I) G G' :=
  ⟨I, G, G', reachable, coop_step,
    fun h => G'_not_headClosed (complete_reach_headClosed reachable h)⟩

/-! ### The head reading of `𝓕`

Read `k ∈ e` as `k ∈ e^H`. Then `e2` is kept: it is performed by `κ1`, which is
remembered (`κ1 ≺ₚ κ2 ≺ₚ κ6 ≺ₚ κ7` on the alive `⊥₁`). So `e4` keeps its cause.
But `e6` is still removed (performed by the forgotten `κ4`) and `e7` still
survives. -/

theorem e6_forgottenH : e6 ∈ ForgottenH I G 1 1 := by
  simp only [ForgottenH, Finset.mem_filter]
  exact ⟨by decide, .key 4, by decide, rfl, k4_on_n, k4_forgotten⟩

theorem k1_remembered : Remembered I G (.key 1) :=
  ⟨.key 7, Relation.TransGen.head (b := .key 2)
    ⟨e2, by decide, by decide, by decide, rfl, rfl⟩ k2_k7, 0, 1, k7_on_bot, by decide⟩

lemma head_e2 : ∀ k ∈ e2.head, k = .key 1 ∨ k = .loc 1 1 := by decide
lemma head_e7 : ∀ k ∈ e7.head, k = .key 8 ∨ k = .loc 2 1 := by decide

theorem e2_not_forgottenH : e2 ∉ ForgottenH I G 1 1 := by
  classical
  intro h
  simp only [ForgottenH, Finset.mem_filter] at h
  obtain ⟨-, k, hk, hkey, -, hfor⟩ := h
  rcases head_e2 k hk with rfl | rfl
  · exact hfor k1_remembered
  · exact absurd hkey (by decide)

theorem e7_not_forgottenH : e7 ∉ ForgottenH I G 1 1 := by
  classical
  intro h
  simp only [ForgottenH, Finset.mem_filter] at h
  obtain ⟨-, k, hk, hkey, ⟨e, he, hke, hl⟩, -⟩ := h
  rcases head_e7 k hk with rfl | rfl
  · obtain rfl := prod8 e he hke
    rcases hl with h | ⟨-, h⟩
    · exact absurd h (by decide)
    · exact h 2 1 (by decide)
  · exact absurd hkey (by decide)

noncomputable def Gh : Graph := ((G \ ForgottenH I G 1 1).erase e9) \ ConsOf G 1 (-1)

theorem coop_head_step : CoopBwdHead I G Gh :=
  CoopBwdHead.undoKill (by decide) (by decide) (by decide) (by decide)
    n_remembered n_later_forgotten

/-- Under the head reading, `e2` (the cause of `e4`) is kept. -/
theorem e2_kept : e2 ∈ Gh := by
  simp only [Gh, Finset.mem_sdiff, Finset.mem_erase]
  exact ⟨⟨by decide, by decide, e2_not_forgottenH⟩, not_cons⟩

theorem Gh_not_headClosed : ¬ HeadClosed I Gh := by
  intro h
  have he7 : e7 ∈ Gh := by
    simp only [Gh, Finset.mem_sdiff, Finset.mem_erase]
    exact ⟨⟨by decide, by decide, e7_not_forgottenH⟩, not_cons⟩
  rcases h e7 he7 (.key 8) (by decide) with hI | ⟨p, hp, hpt⟩
  · exact absurd hI (by decide)
  · have hpG : p ∈ G := by
      simp only [Gh, Finset.mem_sdiff, Finset.mem_erase] at hp
      exact hp.1.2.1
    obtain rfl := prod8 p hpG hpt
    simp only [Gh, Finset.mem_sdiff, Finset.mem_erase] at hp
    exact hp.1.2.2 e6_forgottenH

/-- **Theorem 5.7.3 fails** under the head reading of `𝓕`. -/
theorem coop_head_not_sound :
    ∃ (I : Set Res) (G G' : Graph), Reachable I G ∧ CoopBwdHead I G G' ∧
      ¬ Relation.ReflTransGen (CompleteBwd I) G G' :=
  ⟨I, G, Gh, reachable, coop_head_step,
    fun h => Gh_not_headClosed (complete_reach_headClosed reachable h)⟩

/-! ### The repaired rule removes the orphans -/

/-- With the repaired rule, `e7` and `e8` (the work done on `q`) go together with
the creation of `q`. -/
theorem fixed_removes_q : e7 ∈ ForgottenStar I G 1 1 e9 ∧ e8 ∈ ForgottenStar I G 1 1 e9 := by
  have h6 := mem_closure.1 (forgottenH_subset (k := e9) e6_forgottenH)
  have h7 : InClosure G _ e7 := .feed h6 (by decide) ⟨.key 8, by decide, by decide⟩
  exact ⟨mem_closure.2 h7, mem_closure.2 (.feed h7 (by decide) ⟨.key 9, by decide, by decide⟩)⟩

/-! ### The refined rule applies here (its premises are not vacuous) -/

lemma no_read_e9 : ∀ e ∈ G, ∀ a ∈ e9.tail, a ∉ e.head := by decide
lemma prod_e9 : ∀ e ∈ G, ∀ a ∈ e9.tail, a ∈ e.tail → e = e9 := by decide

theorem e9_quiet : Quiet I G e9 := by
  rintro a ha ⟨κ, hκ, hkey, m, i, ⟨e, he, hκe, hloc⟩, hpos, -⟩
  rcases hκ with rfl | hc
  · -- `a` itself: the only key produced by `e9` is κ12, located on `n₋₁`
    obtain rfl := prod_e9 e he _ ha hκe
    rcases hloc with h | ⟨-, h⟩
    · have : Res.loc m i ∈ e9.tail := h
      simp [e9] at this; omega
    · exact h 1 (-1) (by decide)
  · obtain ⟨c, e', he', h1, -⟩ := hc.exists_step1
    exact no_read_e9 e' he' a ha h1

theorem n_rememberedC : LocRememberedC I G 1 1 := by
  refine ⟨.key 2, ⟨e2, by decide, by decide, Or.inr ⟨by decide, ?_⟩⟩, .key 7, Or.inr ?_,
    rfl, 0, 1, k7_on_bot, by decide⟩
  · intro m i h; simp [e2] at h
  · exact Relation.TransGen.tail (b := .key 6)
      (Relation.TransGen.single ⟨e4, by decide, by decide, by decide⟩)
      ⟨e5, by decide, by decide, by decide⟩

theorem gc_step : CoopBwdGC I G (G \ ForgottenD I G 1 1 e9) :=
  CoopBwdGC.undoKill (by decide) (by decide) (by decide) (by decide) n_rememberedC e9_quiet

/-! ### The example is built by concrete `sDπFR` steps -/

def nonneg : Res → Bool
  | .loc _ i => decide (0 ≤ i)
  | _ => true

lemma tails_nonneg : ∀ k ∈ G, ∀ x ∈ k.tail, nonneg x = true ∨ k = e8 ∨ k = e9 := by decide

lemma negTail_G {k : Edge} (hk : k ∈ G) (h : NegTail k) : k = e8 ∨ k = e9 := by
  obtain ⟨n, i, hi, hx⟩ := h
  rcases tails_nonneg k hk _ hx with h | h
  · simp only [nonneg, decide_eq_true_eq] at h; omega
  · exact h

lemma rnd {H : Graph} {e : Edge} (hsub : H ⊆ G)
    (h : ∀ r ∈ e.head, r ∉ e8.tail ∧ r ∉ e9.tail) : ReadsNoDead H e := by
  intro r hr _ k hk hneg hrk
  rcases negTail_G (hsub hk) hneg with rfl | rfl
  · exact (h r hr).1 hrk
  · exact (h r hr).2 hrk

macro "edge_eq" "[" e:ident "]" : tactic =>
  `(tactic| (simp only [$e:ident, Edge.mk.injEq, and_true]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))

macro "rnd_check" : tactic => `(tactic| exact rnd (by decide) (by decide))

theorem creachable : CReachable I G := by
  have h1 : CReachable I G1 := by
    have := CReachable.step (I := I) (e := e1) CReachable.empty (by valid_step)
      (by rw [show e1 = ⟨{.key 0, .loc 0 1, .loc 1 (-0)}, {.key 1, .loc 1 (0 + 1)}⟩ by decide]
          exact .create (by decide) le_rfl (by decide) (Or.inr ⟨by decide, by decide⟩))
      (by rnd_check)
    simpa [G1] using this
  have h2 : CReachable I G2 := .step h1 (by valid_step)
    (by rw [show e2 = ⟨insert (.loc 1 1) {.key 1}, {.key 2, .key 3}⟩ by edge_eq [e2]]
        exact .onLoc (by decide) (by decide) (by decide))
    (by rnd_check)
  have h3 : CReachable I G3 := .step h2 (by valid_step)
    (by rw [show e3 = ⟨insert (.loc 1 1) {.key 3}, {.key 4, .key 5}⟩ by edge_eq [e3]]
        exact .onLoc (by decide) (by decide) (by decide))
    (by rnd_check)
  have h4 : CReachable I G4 := .step h3 (by valid_step)
    (by rw [show e4 = ⟨insert (.loc 1 1) {.key 2}, {.key 6}⟩ by edge_eq [e4]]
        exact .onLoc (by decide) (by decide) (by decide))
    (by rnd_check)
  have h5 : CReachable I G5 := .step h4 (by valid_step) (.spawnS (by decide)) (by rnd_check)
  have h6 : CReachable I G6 := .step h5 (by valid_step)
    (by rw [show e6 = ⟨{.key 4, .loc 1 1, .loc 2 (-0)}, {.key 8, .loc 2 (0 + 1)}⟩ by decide]
        refine .create (by decide) le_rfl (by decide) (Or.inl ?_)
        refine ⟨e3, by decide, by decide, Or.inr ⟨by decide, fun m i h => ?_⟩⟩
        simp [e3] at h)
    (by rnd_check)
  have h7 : CReachable I G7 := .step h6 (by valid_step)
    (by rw [show e7 = ⟨insert (.loc 2 1) {.key 8}, {.key 9, .key 10}⟩ by edge_eq [e7]]
        exact .onLoc (by decide) (by decide) (by decide))
    (by rnd_check)
  have h8 : CReachable I G8 := .step h7 (by valid_step) (.kill (by decide)) (by rnd_check)
  exact .step h8 (by valid_step) (.kill (by decide)) (by rnd_check)

end RevHoles.Counterexample
