import RevHoles.Progress

/-!
# A counterexample to Theorem 5.7.3 (soundness of the cooperative semantics)

Locations: `⊥ = 0`, `n = 1`, `m = 2`, `q = 3`.

```
e1  : ⊥ creates m                     κ1, ⊥₁, m₀   → κ10, m₁
e2  : ⊥ creates n                     κ0, ⊥₁, n₀   → κ2,  n₁
e3  : fork on n                       κ2, n₁       → κ3, κ5
e4  : fork on n                       κ5, n₁       → κ4, κ6
e5  : spawn towards m (commit) on n   κ3, n₁       → κ7
e6  : spawn arrives on m              κ7, m₁       → κ8
e7  : n creates q                     κ4, n₁, q₀   → κ9,  q₁
e8  : fork on q                       κ9, q₁       → κ11, κ12
e9  : q is killed                     κ11, q₁      → κ13, q₋₁
e10 : n is killed                     κ6, n₁       → κ14, n₋₁
```

`n₁` is dead and remembered (κ3 has the live descendant κ8 on `m₁`), and no
later incarnation of `n` exists, so `undo-kill-cooperative` applies to `n₁`.
The key κ4 sits on `n₁` and all its descendants live on the dead `q`, so κ4 is
forgotten and `e7 ∈ 𝓕_{n₁}`. But `e8`, which reads κ9 and `q₁` produced by
`e7`, mentions no key located on `n₁`: it survives. The result contains `e8`
without `e7`, which is not head-closed, hence not reachable by complete
backward steps.
-/

namespace RevHoles.Counterexample

open RevHoles

/-- Bootstrap processes on `⊥`, the location `⊥` itself, and the "never existed"
markers `m₀` read by the first creation of each location (`Σ(m) = 0`). -/
def I0 : Finset Res := {.key 0, .key 1, .loc 0 1, .loc 1 0, .loc 2 0, .loc 3 0}
def I : Set Res := {r | r ∈ I0}

instance : DecidablePred (· ∈ I) := fun r => inferInstanceAs (Decidable (r ∈ I0))

def e1 : Edge := ⟨{.key 1, .loc 0 1, .loc 2 0}, {.key 10, .loc 2 1}⟩
def e2 : Edge := ⟨{.key 0, .loc 0 1, .loc 1 0}, {.key 2, .loc 1 1}⟩
def e3 : Edge := ⟨{.key 2, .loc 1 1}, {.key 3, .key 5}⟩
def e4 : Edge := ⟨{.key 5, .loc 1 1}, {.key 4, .key 6}⟩
def e5 : Edge := ⟨{.key 3, .loc 1 1}, {.key 7}⟩
def e6 : Edge := ⟨{.key 7, .loc 2 1}, {.key 8}⟩
def e7 : Edge := ⟨{.key 4, .loc 1 1, .loc 3 0}, {.key 9, .loc 3 1}⟩
def e8 : Edge := ⟨{.key 9, .loc 3 1}, {.key 11, .key 12}⟩
def e9 : Edge := ⟨{.key 11, .loc 3 1}, {.key 13, .loc 3 (-1)}⟩
def e10 : Edge := ⟨{.key 6, .loc 1 1}, {.key 14, .loc 1 (-1)}⟩

def G1 : Graph := {e1}
def G2 : Graph := insert e2 G1
def G3 : Graph := insert e3 G2
def G4 : Graph := insert e4 G3
def G5 : Graph := insert e5 G4
def G6 : Graph := insert e6 G5
def G7 : Graph := insert e7 G6
def G8 : Graph := insert e8 G7
def G9 : Graph := insert e9 G8
def G : Graph := insert e10 G9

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
  have h9 : Reachable I G9 := Reachable.step h8 (by valid_step)
  exact Reachable.step h9 (by valid_step)

/-! ### `n₁` is remembered -/

theorem n_remembered : LocRemembered I G 1 1 := by
  refine ⟨.key 3, ⟨e3, by decide, by decide, Or.inr ⟨by decide, ?_⟩⟩, ?_⟩
  · intro m i h; simp [e3] at h
  · refine ⟨.key 8, ?_, 2, 1, ⟨e6, by decide, by decide, Or.inr ⟨by decide, ?_⟩⟩, by decide⟩
    · exact Relation.TransGen.tail (b := .key 7)
        (Relation.TransGen.single ⟨e5, by decide, by decide, by decide, rfl, rfl⟩)
        ⟨e6, by decide, by decide, by decide, rfl, rfl⟩
    · intro m i h; simp [e6] at h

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

/-! ### κ4 is forgotten, so `e7` is removed -/

/-- Descendants of κ4 stay in this set. -/
def desc4 : Finset Res := {.key 9, .key 11, .key 12, .key 13}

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

theorem e7_forgotten : e7 ∈ Forgotten I G 1 1 := by
  simp only [Forgotten, Finset.mem_filter]
  refine ⟨by decide, .key 4, by decide, rfl, ⟨e4, by decide, by decide, Or.inr ⟨by decide, ?_⟩⟩,
    k4_forgotten⟩
  intro m i h; simp [e4] at h

/-! ### `e8` survives -/

lemma mem_e8 : ∀ k ∈ e8.head ∪ e8.tail,
    k = .key 9 ∨ k = .key 11 ∨ k = .key 12 ∨ k = .loc 3 1 := by decide
lemma prod9 : ∀ e ∈ G, Res.key 9 ∈ e.tail → e = e7 := by decide
lemma prod11 : ∀ e ∈ G, Res.key 11 ∈ e.tail → e = e8 := by decide
lemma prod12 : ∀ e ∈ G, Res.key 12 ∈ e.tail → e = e8 := by decide
lemma prodq1 : ∀ e ∈ G, Res.loc 3 1 ∈ e.tail → e = e7 := by decide
lemma no_n_minus : ∀ e ∈ G, Res.loc 1 (-1) ∉ e.head := by decide

/-- No key of `e8` is located on `n₁`. -/
theorem e8_not_forgotten : e8 ∉ Forgotten I G 1 1 := by
  intro h
  simp only [Forgotten, Finset.mem_filter] at h
  obtain ⟨-, k, hk, -, ⟨e, he, hke, hl⟩, -⟩ := h
  rcases mem_e8 k hk with rfl | rfl | rfl | rfl
  · -- κ9 is produced by `e7`, whose tail contains the location `q₁`
    obtain rfl := prod9 e he hke
    rcases hl with h | ⟨-, h⟩
    · exact absurd h (by decide)
    · exact h 3 1 (by decide)
  · obtain rfl := prod11 e he hke
    rcases hl with h | ⟨h, -⟩ <;> exact absurd h (by decide)
  · obtain rfl := prod12 e he hke
    rcases hl with h | ⟨h, -⟩ <;> exact absurd h (by decide)
  · obtain rfl := prodq1 e he hke
    rcases hl with h | ⟨-, h⟩
    · exact absurd h (by decide)
    · exact h 3 1 (by decide)

theorem e8_not_cons : e8 ∉ ConsOf G 1 (-1) := by
  intro h
  simp only [ConsOf, Finset.mem_filter] at h
  obtain ⟨-, a, -, hc⟩ := h
  obtain ⟨c, e, he, h₁, -⟩ := hc.exists_step1
  exact no_n_minus e he h₁

/-! ### The cooperative step and its result -/

noncomputable def G' : Graph := ((G \ Forgotten I G 1 1).erase e10) \ ConsOf G 1 (-1)

theorem coop_step : CoopBwd I G G' :=
  CoopBwd.undoKill (k := e10) (by decide) (by decide) (by decide) (by decide)
    n_remembered n_later_forgotten

theorem G'_not_headClosed : ¬ HeadClosed I G' := by
  intro h
  have he8 : e8 ∈ G' := by
    simp only [G', Finset.mem_sdiff, Finset.mem_erase]
    exact ⟨⟨by decide, by decide, e8_not_forgotten⟩, e8_not_cons⟩
  rcases h e8 he8 (.key 9) (by decide) with hI | ⟨p, hp, hpt⟩
  · exact absurd hI (by decide)
  · have hpG : p ∈ G := by
      simp only [G', Finset.mem_sdiff, Finset.mem_erase] at hp
      exact hp.1.2.1
    obtain rfl := prod9 p hpG hpt
    simp only [G', Finset.mem_sdiff, Finset.mem_erase] at hp
    exact hp.1.2.2 e7_forgotten

/-- **Theorem 5.7.3 fails as stated**: there is a reachable graph and a
cooperative backward step from it that the complete semantics cannot match. -/
theorem coop_not_sound :
    ∃ (I : Set Res) (G G' : Graph), Reachable I G ∧ CoopBwd I G G' ∧
      ¬ Relation.ReflTransGen (CompleteBwd I) G G' :=
  ⟨I, G, G', reachable, coop_step,
    fun h => G'_not_headClosed (complete_reach_headClosed reachable h)⟩

/-! ### The repaired rule removes the orphans -/

theorem e7_forgottenH : e7 ∈ ForgottenH I G 1 1 := by
  simp only [ForgottenH, Finset.mem_filter]
  refine ⟨by decide, .key 4, by decide, rfl, ⟨e4, by decide, by decide, Or.inr ⟨by decide, ?_⟩⟩,
    k4_forgotten⟩
  intro m i h; simp [e4] at h

/-- With the repaired rule, `e8` and `e9` (the work done on `q`) go together with
the creation of `q`. -/
theorem fixed_removes_q : e8 ∈ ForgottenStar I G 1 1 e10 ∧ e9 ∈ ForgottenStar I G 1 1 e10 := by
  have h7 := mem_closure.1 (forgottenH_subset (k := e10) e7_forgottenH)
  have h8 : InClosure G _ e8 := .feed h7 (by decide) ⟨.key 9, by decide, by decide⟩
  exact ⟨mem_closure.2 h8, mem_closure.2 (.feed h8 (by decide) ⟨.key 11, by decide, by decide⟩)⟩

/-! ### The refined rule applies here (its premises are not vacuous) -/

lemma no_read_e10 : ∀ e ∈ G, ∀ a ∈ e10.tail, a ∉ e.head := by decide
lemma prod_e10 : ∀ e ∈ G, ∀ a ∈ e10.tail, a ∈ e.tail → e = e10 := by decide

theorem e10_quiet : Quiet I G e10 := by
  rintro a ha ⟨κ, hκ, hkey, m, i, ⟨e, he, hκe, hloc⟩, hpos, -⟩
  rcases hκ with rfl | hc
  · -- `a` itself: the only key produced by `e10` is κ14, located on `n₋₁`
    obtain rfl := prod_e10 e he _ ha hκe
    rcases hloc with h | ⟨-, h⟩
    · have : Res.loc m i ∈ e10.tail := h
      simp [e10] at this; omega
    · exact h 1 (-1) (by decide)
  · obtain ⟨c, e', he', h1, -⟩ := hc.exists_step1
    exact no_read_e10 e' he' a ha h1

theorem n_rememberedC : LocRememberedC I G 1 1 := by
  refine ⟨.key 3, ⟨e3, by decide, by decide, Or.inr ⟨by decide, ?_⟩⟩, .key 8, Or.inr ?_, ?_⟩
  · intro m i h; simp [e3] at h
  · exact Relation.TransGen.tail (b := .key 7)
      (Relation.TransGen.single ⟨e5, by decide, by decide, by decide⟩)
      ⟨e6, by decide, by decide, by decide⟩
  · refine ⟨rfl, 2, 1, ⟨e6, by decide, by decide, Or.inr ⟨by decide, ?_⟩⟩, by decide⟩
    intro m i h; simp [e6] at h

theorem gc_step : CoopBwdGC I G (G \ ForgottenD I G 1 1 e10) :=
  CoopBwdGC.undoKill (by decide) (by decide) (by decide) (by decide) n_rememberedC e10_quiet

/-! ### The counterexample under the head reading of `𝓕`

Read `k ∈ e` as `k ∈ e^H`. Then `e3` is kept: it is performed by `κ2`, which is
remembered (`κ2 ≺ₚ κ3 ≺ₚ κ7 ≺ₚ κ8` on the alive `m₁`). So `e5` keeps its cause.
But `e7` is still removed (performed by the forgotten `κ4`) and `e8` still
survives: the counterexample does not depend on the reading. -/

theorem k2_remembered : Remembered I G (.key 2) := by
  refine ⟨.key 8, ?_, 2, 1, ⟨e6, by decide, by decide, Or.inr ⟨by decide, ?_⟩⟩, by decide⟩
  · exact Relation.TransGen.tail (b := .key 7)
      (Relation.TransGen.tail (b := .key 3)
        (Relation.TransGen.single ⟨e3, by decide, by decide, by decide, rfl, rfl⟩)
        ⟨e5, by decide, by decide, by decide, rfl, rfl⟩)
      ⟨e6, by decide, by decide, by decide, rfl, rfl⟩
  · intro m i h; simp [e6] at h

lemma head_e3 : ∀ k ∈ e3.head, k = .key 2 ∨ k = .loc 1 1 := by decide
lemma head_e8 : ∀ k ∈ e8.head, k = .key 9 ∨ k = .loc 3 1 := by decide

theorem e3_not_forgottenH : e3 ∉ ForgottenH I G 1 1 := by
  classical
  intro h
  simp only [ForgottenH, Finset.mem_filter] at h
  obtain ⟨-, k, hk, hkey, -, hfor⟩ := h
  rcases head_e3 k hk with rfl | rfl
  · exact hfor k2_remembered
  · exact absurd hkey (by decide)

theorem e8_not_forgottenH : e8 ∉ ForgottenH I G 1 1 := by
  classical
  intro h
  simp only [ForgottenH, Finset.mem_filter] at h
  obtain ⟨-, k, hk, hkey, ⟨e, he, hke, hl⟩, -⟩ := h
  rcases head_e8 k hk with rfl | rfl
  · obtain rfl := prod9 e he hke
    rcases hl with h | ⟨-, h⟩
    · exact absurd h (by decide)
    · exact h 3 1 (by decide)
  · exact absurd hkey (by decide)

noncomputable def Gh : Graph := ((G \ ForgottenH I G 1 1).erase e10) \ ConsOf G 1 (-1)

theorem coop_head_step : CoopBwdHead I G Gh :=
  CoopBwdHead.undoKill (by decide) (by decide) (by decide) (by decide)
    n_remembered n_later_forgotten

theorem e3_not_cons : e3 ∉ ConsOf G 1 (-1) := by
  intro h
  simp only [ConsOf, Finset.mem_filter] at h
  obtain ⟨-, a, -, hc⟩ := h
  obtain ⟨c, e, he, h₁, -⟩ := hc.exists_step1
  exact no_n_minus e he h₁

/-- Under the head reading, `e3` (the cause of `e5`) is kept. -/
theorem e3_kept : e3 ∈ Gh := by
  simp only [Gh, Finset.mem_sdiff, Finset.mem_erase]
  exact ⟨⟨by decide, by decide, e3_not_forgottenH⟩, e3_not_cons⟩

theorem Gh_not_headClosed : ¬ HeadClosed I Gh := by
  intro h
  have he8 : e8 ∈ Gh := by
    simp only [Gh, Finset.mem_sdiff, Finset.mem_erase]
    exact ⟨⟨by decide, by decide, e8_not_forgottenH⟩, e8_not_cons⟩
  rcases h e8 he8 (.key 9) (by decide) with hI | ⟨p, hp, hpt⟩
  · exact absurd hI (by decide)
  · have hpG : p ∈ G := by
      simp only [Gh, Finset.mem_sdiff, Finset.mem_erase] at hp
      exact hp.1.2.1
    obtain rfl := prod9 p hpG hpt
    simp only [Gh, Finset.mem_sdiff, Finset.mem_erase] at hp
    exact hp.1.2.2 e7_forgottenH

/-- **Theorem 5.7.3 fails under the head reading too.** -/
theorem coop_head_not_sound :
    ∃ (I : Set Res) (G G' : Graph), Reachable I G ∧ CoopBwdHead I G G' ∧
      ¬ Relation.ReflTransGen (CompleteBwd I) G G' :=
  ⟨I, G, Gh, reachable, coop_head_step,
    fun h => Gh_not_headClosed (complete_reach_headClosed reachable h)⟩

/-! ### The example is built by concrete `sDπFR` steps -/

def nonneg : Res → Bool
  | .loc _ i => decide (0 ≤ i)
  | _ => true

lemma tails_nonneg : ∀ k ∈ G, ∀ x ∈ k.tail, nonneg x = true ∨ k = e9 ∨ k = e10 := by decide

lemma negTail_G {k : Edge} (hk : k ∈ G) (h : NegTail k) : k = e9 ∨ k = e10 := by
  obtain ⟨n, i, hi, hx⟩ := h
  rcases tails_nonneg k hk _ hx with h | h
  · simp only [nonneg, decide_eq_true_eq] at h; omega
  · exact h

lemma rnd {H : Graph} {e : Edge} (hsub : H ⊆ G)
    (h : ∀ r ∈ e.head, r ∉ e9.tail ∧ r ∉ e10.tail) : ReadsNoDead H e := by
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
      (by rw [show e1 = ⟨{.key 1, .loc 0 1, .loc 2 (-0)}, {.key 10, .loc 2 (0 + 1)}⟩ by decide]
          exact .create (by decide) le_rfl (by decide) (Or.inr ⟨by decide, by decide⟩))
      (by rnd_check)
    simpa [G1] using this
  have h2 : CReachable I G2 := .step h1 (by valid_step)
    (by rw [show e2 = ⟨{.key 0, .loc 0 1, .loc 1 (-0)}, {.key 2, .loc 1 (0 + 1)}⟩ by decide]
        exact .create (by decide) le_rfl (by decide) (Or.inr ⟨by decide, by decide⟩))
    (by rnd_check)
  have h3 : CReachable I G3 := .step h2 (by valid_step)
    (by rw [show e3 = ⟨insert (.loc 1 1) {.key 2}, {.key 3, .key 5}⟩ by edge_eq [e3]]
        exact .onLoc (by decide) (by decide) (by decide))
    (by rnd_check)
  have h4 : CReachable I G4 := .step h3 (by valid_step)
    (by rw [show e4 = ⟨insert (.loc 1 1) {.key 5}, {.key 4, .key 6}⟩ by edge_eq [e4]]
        exact .onLoc (by decide) (by decide) (by decide))
    (by rnd_check)
  have h5 : CReachable I G5 := .step h4 (by valid_step)
    (by rw [show e5 = ⟨insert (.loc 1 1) {.key 3}, {.key 7}⟩ by edge_eq [e5]]
        exact .onLoc (by decide) (by decide) (by decide))
    (by rnd_check)
  have h6 : CReachable I G6 := .step h5 (by valid_step) (.spawnS (by decide)) (by rnd_check)
  have h7 : CReachable I G7 := .step h6 (by valid_step)
    (by rw [show e7 = ⟨{.key 4, .loc 1 1, .loc 3 (-0)}, {.key 9, .loc 3 (0 + 1)}⟩ by decide]
        refine .create (by decide) le_rfl (by decide) (Or.inl ?_)
        refine ⟨e4, by decide, by decide, Or.inr ⟨by decide, fun m i h => ?_⟩⟩
        simp [e4] at h)
    (by rnd_check)
  have h8 : CReachable I G8 := .step h7 (by valid_step)
    (by rw [show e8 = ⟨insert (.loc 3 1) {.key 9}, {.key 11, .key 12}⟩ by edge_eq [e8]]
        exact .onLoc (by decide) (by decide) (by decide))
    (by rnd_check)
  have h9 : CReachable I G9 := .step h8 (by valid_step) (.kill (by decide)) (by rnd_check)
  exact .step h9 (by valid_step) (.kill (by decide)) (by rnd_check)

end RevHoles.Counterexample
