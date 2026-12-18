import RevHoles.Progress

/-!
# One view for both semantics

This file gives the repaired theory in one place.

* **Runs.** `Run` is reachability in the calculus: abstract validity (`ValidStep`),
  the concrete edge shapes (`Shape`), and one side condition: the process that
  acts is `Active`, that is, not the `0` left by a failure nor the inert process
  left by a spawn to a failed node.

* **The view.** `View Ψ` is the least subgraph of `Ψ` that contains every failure,
  every edge touching a live location, and every cause of its edges. It replaces
  both thesis filters `ξ` and `φ`.

* **The rule.** `CoopBwdR` undoes a failure by *recursive forgetting*: it removes
  the kill, its consequences, and, for every kill it removes, the work done at
  that node whose outputs nobody remembers.

* **The square.** One argument (`view_removal`) covers every backward step that
  removes a set `D` of edges, provided every edge outside `D` that the removal
  turns into a seed was already in the view. Both semantics meet this condition,
  so `Ψ ↜ Ψ'` implies that `View Ψ` reaches, in at most one step, a graph `H`
  with `View Ψ' ⊆ H` and `H \ View Ψ'` garbage: work on dead nodes that nothing
  outside it depends on.
-/

namespace RevHoles

variable (I : Set Res)

/-! ## Runs of the calculus -/

/-- An edge that touches no location: a spawn to a failed node. -/
def LocFree (e : Edge) : Prop := ∀ r ∈ e.head ∪ e.tail, r.isKey

/-- Process `r` can act: it is neither the `0` left by a failure nor the inert
process left by a spawn to a failed node. -/
def Active (G : Graph) (r : Res) : Prop := ∀ k ∈ G, r ∈ k.tail → ¬ NegTail k ∧ ¬ LocFree k

/-- Graphs reachable in the calculus. -/
inductive Run : Graph → Prop
  | empty : Run ∅
  | step {G : Graph} {e : Edge} : Run G → ValidStep I G e → Shape I G e →
      (∀ r ∈ e.head, r.isKey → Active G r) → Run (insert e G)

variable {I}

lemma Run.creachable {G : Graph} (h : Run I G) : CReachable I G := by
  induction h with
  | empty => exact .empty
  | step _ hs hsh hact ih =>
    exact .step ih hs hsh fun r hr hk k hkG hneg hrk => (hact r hr hk k hkG hrk).1 hneg

lemma Run.reachable {G : Graph} (h : Run I G) : Reachable I G := h.creachable.reachable

/-- Nothing reads what a spawn to a failed node produced. -/
lemma Run.inert {G : Graph} (h : Run I G) : ∀ s ∈ G, LocFree s → ∀ q ∈ G, ¬ Feeds s q := by
  induction h with
  | empty => simp
  | @step G e hG hs _ hact ih =>
    have hinv := hG.reachable.inv
    rintro x hx hfree y hy ⟨a, hax, hay⟩
    rcases Finset.mem_insert.1 hx with hxe | hxG
    · subst hxe
      rcases Finset.mem_insert.1 hy with hye | hyG
      · subst hye
        rcases hs.2.1 a hay with h | h
        · exact (hs.2.2.1 a hax).1 h
        · exact (hs.2.2.1 a hax).2 h
      · rcases hinv.heads y hyG a hay with h | h
        · exact (hs.2.2.1 a hax).1 h
        · exact (hs.2.2.1 a hax).2 h
    · rcases Finset.mem_insert.1 hy with hye | hyG
      · subst hye
        exact (hact a hay (hfree a (Finset.mem_union_right _ hax)) x hxG hax).2 hfree
      · exact ih x hxG hfree y hyG ⟨a, hax, hay⟩

/-! ## The view -/

/-- Seeds of the view: failures, and edges touching a live location. -/
def Seed (G : Graph) (e : Edge) : Prop :=
  IsKill e ∨ ∃ n l, 0 < l ∧ Res.loc n l ∈ e.head ∪ e.tail ∧ ¬ Killed G n l

/-- Downward closure of a predicate under causality. -/
inductive InDown (G : Graph) (P : Edge → Prop) : Edge → Prop
  | seed {e : Edge} : e ∈ G → P e → InDown G P e
  | down {d q : Edge} : InDown G P q → d ∈ G → Feeds d q → InDown G P d

open Classical in
/-- The view `𝒱(Ψ)`: seeds and all their causes. -/
noncomputable def View (G : Graph) : Graph := G.filter (InDown G (Seed G))

lemma InDown.mem {G : Graph} {P : Edge → Prop} {e : Edge} (h : InDown G P e) : e ∈ G := by
  cases h with
  | seed h _ => exact h
  | down _ h _ => exact h

lemma mem_View {G : Graph} {e : Edge} : e ∈ View G ↔ InDown G (Seed G) e := by
  classical
  simp only [View, Finset.mem_filter, and_iff_right_iff_imp]
  exact InDown.mem

lemma View_subset {G : Graph} : View G ⊆ G := fun _ h => (mem_View.1 h).mem

lemma view_seed {G : Graph} {e : Edge} (he : e ∈ G) (hs : Seed G e) : e ∈ View G :=
  mem_View.2 (.seed he hs)

lemma view_down {G : Graph} {d q : Edge} (hq : q ∈ View G) (hd : d ∈ G) (hf : Feeds d q) :
    d ∈ View G :=
  mem_View.2 (.down (mem_View.1 hq) hd hf)

lemma view_kill {G : Graph} {k : Edge} (hk : k ∈ G) (h : IsKill k) : k ∈ View G :=
  view_seed hk (Or.inl h)

lemma view_cases {G : Graph} {e : Edge} (he : e ∈ View G) :
    Seed G e ∨ ∃ q ∈ View G, Feeds e q := by
  cases mem_View.1 he with
  | seed _ h => exact Or.inl h
  | down hq _ hf => exact Or.inr ⟨_, mem_View.2 hq, hf⟩

/-! ## The view sees what the graph remembers -/

lemma killed_view {G : Graph} {n : ℕ} {l : ℤ} : Killed (View G) n l ↔ Killed G n l := by
  constructor
  · exact Killed.mono View_subset
  · rintro ⟨hl, k, hk, h1, h2⟩
    exact ⟨hl, k, view_kill hk ⟨n, l, hl, h1, h2⟩, h1, h2⟩

lemma alive_view {G : Graph} {n : ℕ} {l : ℤ} (h : Alive I G n l) : Alive I (View G) n l := by
  obtain ⟨hl, hprod, hk⟩ := h
  refine ⟨hl, ?_, fun h => hk (killed_view.1 h)⟩
  rcases hprod with h | ⟨p, hp, hpt⟩
  · exact Or.inl h
  · exact Or.inr ⟨p, view_seed hp (Or.inr ⟨n, l, hl, Finset.mem_union_right _ hpt, hk⟩), hpt⟩

lemma alive_of_view {G : Graph} {n : ℕ} {l : ℤ} (h : Alive I (View G) n l) : Alive I G n l := by
  obtain ⟨hl, hprod, hk⟩ := h
  exact ⟨hl, hprod.imp_right (Produced.mono View_subset), fun h => hk (killed_view.2 h)⟩

lemma Causes.last {G : Graph} {a b : Res} (h : Causes G a b) : ∃ z ∈ G, b ∈ z.tail := by
  obtain ⟨c, -, z, hz, -, hb⟩ := Relation.TransGen.tail'_iff.1 h
  exact ⟨z, hz, hb⟩

/-- A causal path to an output of an edge of the view stays in the view. -/
lemma causes_view {G : Graph} (hI : Inv I G) {a b : Res} (h : Causes G a b) :
    ∀ x ∈ View G, b ∈ x.tail → Causes (View G) a b := by
  induction h with
  | single st =>
    intro x hx hb
    obtain ⟨y, hy, ha, hby⟩ := st
    have hyx := hI.unique y hy x (View_subset hx) _ hby hb
    rw [hyx] at ha hby
    exact .single ⟨x, hx, ha, hby⟩
  | @tail c b' hc st ih =>
    intro x hx hb
    obtain ⟨y, hy, hcy, hby⟩ := st
    have hyx := hI.unique y hy x (View_subset hx) _ hby hb
    rw [hyx] at hcy hby
    obtain ⟨z, hz, hcz⟩ := Causes.last hc
    exact .tail (ih z (view_down hx hz ⟨c, hcz, hcy⟩) hcz) ⟨x, hx, hcy, hby⟩

lemma aliveKey_producer {G : Graph} {κ : Res} (h : AliveKey I G κ) :
    ∃ p ∈ View G, κ ∈ p.tail := by
  obtain ⟨-, n, l, ⟨p, hp, hκp, hloc⟩, hl, -, hk⟩ := h
  refine ⟨p, view_seed hp (Or.inr ⟨n, l, hl, ?_, hk⟩), hκp⟩
  rcases hloc with h | ⟨h, -⟩
  · exact Finset.mem_union_right _ h
  · exact Finset.mem_union_left _ h

lemma aliveKey_view {G : Graph} (hI : Inv I G) {κ : Res} :
    AliveKey I (View G) κ ↔ AliveKey I G κ := by
  constructor
  · rintro ⟨hk, n, l, hloc, ha⟩
    exact ⟨hk, n, l, LocOf.mono View_subset hloc, alive_of_view ha⟩
  · intro h
    obtain ⟨p, hp, hκp⟩ := aliveKey_producer h
    obtain ⟨hk, n, l, ⟨p', hp', hκp', hloc⟩, ha⟩ := h
    rw [hI.unique p' hp' p (View_subset hp) κ hκp' hκp] at hloc
    exact ⟨hk, n, l, ⟨p, hp, hκp, hloc⟩, alive_view ha⟩

lemma remC_view {G : Graph} (hI : Inv I G) {r : Res} :
    RememberedC I (View G) r ↔ RememberedC I G r := by
  constructor
  · rintro ⟨κ, hκ, ha⟩
    exact ⟨κ, hκ.imp_right (Causes.mono View_subset), (aliveKey_view hI).1 ha⟩
  · rintro ⟨κ, hκ, ha⟩
    refine ⟨κ, ?_, (aliveKey_view hI).2 ha⟩
    rcases hκ with h | h
    · exact Or.inl h
    · obtain ⟨p, hp, hκp⟩ := aliveKey_producer ha
      exact Or.inr (causes_view hI h p hp hκp)

/-- **The view keeps what is remembered**: every edge with a remembered output. -/
theorem view_keeps_remembered {G : Graph} (hI : Inv I G) {x : Edge} (hx : x ∈ G) {a : Res}
    (ha : a ∈ x.tail) (h : RememberedC I G a) : x ∈ View G := by
  obtain ⟨κ, hκ, hal⟩ := h
  obtain ⟨p, hp, hκp⟩ := aliveKey_producer hal
  rcases hκ with hκa | hc
  · rw [hκa] at hκp
    rw [hI.unique x hx p (View_subset hp) _ ha hκp]
    exact hp
  · obtain ⟨c, ⟨y, hy, hay, -⟩, -⟩ := Relation.TransGen.head'_iff.1 (causes_view hI hc p hp hκp)
    exact view_down hy hx ⟨a, ha, hay⟩

lemma locRem_view {G : Graph} (hI : Inv I G) {n : ℕ} {l : ℤ} :
    LocRememberedC I (View G) n l ↔ LocRememberedC I G n l := by
  constructor
  · rintro ⟨κ, hloc, hr⟩
    exact ⟨κ, LocOf.mono View_subset hloc, (remC_view hI).1 hr⟩
  · rintro ⟨κ, ⟨p, hp, hκp, hloc⟩, hr⟩
    exact ⟨κ, ⟨p, view_keeps_remembered hI hp hκp hr, hκp, hloc⟩, (remC_view hI).2 hr⟩

lemma cons_view {G : Graph} (hI : Inv I G) {x : Edge} (hx : x ∈ View G) :
    x ∈ Cons (View G) ↔ x ∈ Cons G := by
  rw [mem_Cons, mem_Cons]
  constructor
  · rintro ⟨-, n, l, hk, a, ha, hc⟩
    exact ⟨View_subset hx, n, l, killed_view.1 hk, a, ha, Causes.mono View_subset hc⟩
  · rintro ⟨-, n, l, hk, a, ha, hc⟩
    exact ⟨hx, n, l, killed_view.2 hk, a, ha, causes_view hI hc x hx ha⟩

/-! ## The square, once for all removals -/

/-- **Removal.** Let a backward step remove a set `D` of edges from a run `Ψ`. If
every edge outside `D` that is a seed after the removal was already in the view,
then `𝒱(Ψ \ D) ⊆ 𝒱(Ψ) \ D`, and the difference is garbage. -/
theorem view_removal {G D : Graph} (hR : Run I G)
    (hrev : ∀ s ∈ G, s ∉ D → Seed (G \ D) s → s ∈ View G) :
    View (G \ D) ⊆ View G \ D ∧ Garbage (View G \ D) ((View G \ D) \ View (G \ D)) := by
  have hsub : ∀ e, InDown (G \ D) (Seed (G \ D)) e → e ∈ View G := by
    intro e h
    induction h with
    | seed h hs => exact hrev _ (Finset.mem_sdiff.1 h).1 (Finset.mem_sdiff.1 h).2 hs
    | down _ hd hf ih => exact view_down ih (Finset.mem_sdiff.1 hd).1 hf
  have hU : View (G \ D) ⊆ View G \ D := fun s hs =>
    Finset.mem_sdiff.2 ⟨hsub s (mem_View.1 hs), (Finset.mem_sdiff.1 (View_subset hs)).2⟩
  refine ⟨hU, Finset.sdiff_subset, ?_, ?_⟩
  · -- nothing outside the difference reads from it
    intro x hx q hq hf
    obtain ⟨hxH, hxV⟩ := Finset.mem_sdiff.1 hx
    obtain ⟨hxVG, hxD⟩ := Finset.mem_sdiff.1 hxH
    refine Finset.mem_sdiff.2 ⟨hq, fun hqV => hxV ?_⟩
    exact view_down hqV (Finset.mem_sdiff.2 ⟨View_subset hxVG, hxD⟩) hf
  · -- every edge of the difference works on a node whose failure is kept
    intro x hx
    obtain ⟨hxH, hxV⟩ := Finset.mem_sdiff.1 hx
    obtain ⟨hxVG, hxD⟩ := Finset.mem_sdiff.1 hxH
    have hxG := View_subset hxVG
    have hns : ¬ Seed (G \ D) x := fun h => hxV (view_seed (Finset.mem_sdiff.2 ⟨hxG, hxD⟩) h)
    have key : ∀ n l, Res.loc n l ∈ x.head → 0 < l → (∀ i, Res.loc n i ∉ x.tail) →
        ∃ n l, ReadsLive x n l ∧ Killed (G \ D) n l := by
      intro n l hn hl hnt
      refine ⟨n, l, ⟨hn, hl, hnt⟩, ?_⟩
      by_contra hk
      exact hns (Or.inr ⟨n, l, hl, Finset.mem_union_left _ hn, hk⟩)
    obtain ⟨n, l, hrl, hl, k, hk, h1, h2⟩ : ∃ n l, ReadsLive x n l ∧ Killed (G \ D) n l := by
      have hsh := hR.creachable.shapes x hxG
      cases hsh with
      | @onLoc n₀ l₀ H T hl _ hT =>
        exact key n₀ l₀ (by simp) hl fun i hi => by simpa [Res.isKey] using hT _ hi
      | @spawnS κ κ' m₀ g₀ hg => exact key m₀ g₀ (by simp) hg (by simp)
      | spawnF =>
        exfalso
        rcases view_cases hxVG with hs | ⟨q, hq, hf⟩
        · rcases hs with ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> simp at h
        · refine hR.inert _ hxG ?_ q (View_subset hq) hf
          intro r hr
          simp only [Finset.mem_union, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl <;> rfl
      | @kill κ κ' n₀ l₀ hl => exact absurd (Or.inl ⟨n₀, l₀, hl, by simp, by simp⟩) hns
      | @create κ κ' n₀ m₀ l₀ g₀ hl _ hmn _ =>
        refine key n₀ l₀ (by simp) hl fun i hi => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Res.loc.injEq,
          false_or] at hi
        exact hmn hi.1.symm
    have hkV : k ∈ View (G \ D) := view_kill hk ⟨n, l, hl, h1, h2⟩
    exact ⟨x, .refl, hx, n, l, k, hrl, hU hkV, fun h => (Finset.mem_sdiff.1 h).2 hkV, h1, h2⟩

/-- A creation of a location that later failed causes the failure. -/
lemma view_of_creates {G : Graph} {s : Edge} (hs : s ∈ G) {n : ℕ} {l : ℤ}
    (ht : Res.loc n l ∈ s.tail) (hk : Killed G n l) : s ∈ View G := by
  obtain ⟨hl, k, hkG, h1, h2⟩ := hk
  exact view_down (view_kill hkG ⟨n, l, hl, h1, h2⟩) hs ⟨_, ht, h1⟩

/-- Removals without failures revive nothing. -/
lemma rev_of_noKill {G D : Graph} (hD : ∀ x ∈ D, ¬ IsKill x) :
    ∀ s ∈ G, s ∉ D → Seed (G \ D) s → s ∈ View G := by
  rintro s hs - (h | ⟨n, l, hl, hn, hk⟩)
  · exact view_kill hs h
  · refine view_seed hs (Or.inr ⟨n, l, hl, hn, fun h => hk ?_⟩)
    obtain ⟨hl, k, hkG, h1, h2⟩ := h
    exact ⟨hl, k, Finset.mem_sdiff.2 ⟨hkG, fun hkD => hD k hkD ⟨n, l, hl, h1, h2⟩⟩, h1, h2⟩

lemma canUndo_view {G : Graph} {e : Edge} (hu : CanUndo I G e) (he : e ∈ View G) :
    CanUndo I (View G) e :=
  ⟨he, fun n l hn hl hnt => alive_view (hu.2.1 n l hn hl hnt),
    fun a ha b hc => hu.2.2 a ha b (Causes.mono View_subset hc)⟩

/-- The common shape of both squares. -/
def Square (R : Graph → Graph → Prop) (G G' : Graph) : Prop :=
  ∃ H, Relation.ReflGen R (View G) H ∧ View G' ⊆ H ∧ Garbage H (H \ View G')

lemma square_of {R : Graph → Graph → Prop} {G D : Graph} (hR : Run I G)
    (hrev : ∀ s ∈ G, s ∉ D → Seed (G \ D) s → s ∈ View G)
    (hstep : Relation.ReflGen R (View G) (View G \ D)) : Square R G (G \ D) :=
  ⟨_, hstep, (view_removal hR hrev).1, (view_removal hR hrev).2⟩

lemma square_undoStep {R : Graph → Graph → Prop} {G : Graph} {e : Edge} (hR : Run I G)
    (hk : ¬ IsKill e) (hu : CanUndo I G e)
    (hr : ∀ {H}, CanUndo I H e → R H (H.erase e)) : Square R G (G.erase e) := by
  rw [← Finset.sdiff_singleton_eq_erase]
  refine square_of hR (rev_of_noKill fun x hx => by rw [Finset.mem_singleton.1 hx]; exact hk) ?_
  rw [Finset.sdiff_singleton_eq_erase]
  by_cases he : e ∈ View G
  · exact .single (hr (canUndo_view hu he))
  · rw [Finset.erase_eq_of_notMem he]

/-! ## The non-cooperative semantics -/

lemma mem_Cons_of_read {H : Graph} {x : Edge} (hx : x ∈ H) (hne : x.tail.Nonempty) {n : ℕ}
    {l : ℤ} (hk : Killed H n l) (hn : Res.loc n l ∈ x.head) : x ∈ Cons H := by
  obtain ⟨b, hb⟩ := hne
  exact mem_Cons.2 ⟨hx, n, l, hk, b, hb, .single ⟨x, hx, hn, hb⟩⟩

/-- **Lemma 5.4.1, repaired.** `Ψ ↜nc Ψ'` implies that `𝒱(Ψ)` reaches, in at
most one step, some `H ⊇ 𝒱(Ψ')` with `H \ 𝒱(Ψ')` garbage. -/
theorem view_square_nc {G G' : Graph} (hR : Run I G) (h : NCBwd I G G') :
    Square (NCBwd I) G G' := by
  have hI := hR.reachable.inv
  cases h with
  | undoStep hu hk => exact square_undoStep hR hk hu fun h => .undoStep h hk
  | undoFailures =>
    refine square_of hR ?_ ?_
    · rintro s hs hsC (h | ⟨n, l, hl, hn, hk⟩)
      · exact view_kill hs h
      by_cases hkG : Killed G n l
      · rcases Finset.mem_union.1 hn with hh | ht
        · exact absurd (mem_Cons_of_read hs (hI.nonempty s hs) hkG hh) hsC
        · exact view_of_creates hs ht hkG
      · exact view_seed hs (Or.inr ⟨n, l, hl, hn, hkG⟩)
    · have : View G \ Cons (View G) = View G \ Cons G := by
        ext x
        simp only [Finset.mem_sdiff]
        constructor
        · rintro ⟨hx, hc⟩; exact ⟨hx, fun h => hc ((cons_view hI hx).2 h)⟩
        · rintro ⟨hx, hc⟩; exact ⟨hx, fun h => hc ((cons_view hI hx).1 h)⟩
      rw [← this]
      exact .single .undoFailures

/-! ## The cooperative semantics: recursive forgetting -/

variable (I)

open Classical in
/-- `𝓕_{m_g}(Ψ)`: work done at `m_g` whose outputs nobody remembers. -/
noncomputable def Fgt (G : Graph) (m : ℕ) (g : ℤ) : Graph :=
  G.filter fun e => Res.loc m g ∈ e.head ∧ ∀ a ∈ e.tail, ¬ RememberedC I G a

/-- `𝓡(k)`: the kill `k`, its consequences, and the forgotten work of every node
whose kill it contains. -/
inductive InRC (G : Graph) (k : Edge) : Edge → Prop
  | kill : k ∈ G → InRC G k k
  | feed {d e : Edge} : InRC G k d → e ∈ G → Feeds d e → InRC G k e
  | forget {kk e : Edge} {m : ℕ} {g : ℤ} : InRC G k kk → 0 < g → KillOf kk m g →
      e ∈ Fgt I G m g → InRC G k e

open Classical in
noncomputable def RClosure (G : Graph) (k : Edge) : Graph := G.filter (InRC I G k)

/-- The cooperative semantics with recursive forgetting. -/
inductive CoopBwdR : Graph → Graph → Prop
  | undoStep {G : Graph} {e : Edge} : CanUndo I G e → ¬ IsKill e → CoopBwdR G (G.erase e)
  | undoKill {G : Graph} {n : ℕ} {l : ℤ} {k : Edge} :
      0 < l → k ∈ G → Res.loc n l ∈ k.head → Res.loc n (-l) ∈ k.tail →
      LocRememberedC I G n l → Quiet I G k → CoopBwdR G (G \ RClosure I G k)

variable {I}

lemma mem_Fgt {G : Graph} {m : ℕ} {g : ℤ} {e : Edge} :
    e ∈ Fgt I G m g ↔ e ∈ G ∧ Res.loc m g ∈ e.head ∧ ∀ a ∈ e.tail, ¬ RememberedC I G a := by
  classical
  simp only [Fgt, Finset.mem_filter]

lemma InRC.mem {G : Graph} {k e : Edge} (h : InRC I G k e) : e ∈ G := by
  cases h with
  | kill h => exact h
  | feed _ h _ => exact h
  | forget _ _ _ h => exact (mem_Fgt.1 h).1

lemma mem_RClosure {G : Graph} {k e : Edge} : e ∈ RClosure I G k ↔ InRC I G k e := by
  classical
  simp only [RClosure, Finset.mem_filter, and_iff_right_iff_imp]
  exact InRC.mem

lemma remC_back {G : Graph} {b a : Res} (hs : Step1 G b a) (h : RememberedC I G a) :
    RememberedC I G b := by
  obtain ⟨κ, hκ, ha⟩ := h
  refine ⟨κ, Or.inr ?_, ha⟩
  rcases hκ with rfl | hc
  · exact .single hs
  · exact .head hs hc

/-- **Soundness up to garbage**: the complete semantics reaches the result, up to
garbage. -/
theorem coopR_sound_mod_garbage {G G' : Graph} (hR : Reachable I G) (h : CoopBwdR I G G') :
    ∃ H, Relation.ReflTransGen (CompleteBwd I) G H ∧ G' ⊆ H ∧ Garbage H (H \ G') := by
  cases h with
  | undoStep hu _ =>
    exact ⟨_, .single ⟨_, hu, rfl⟩, subset_refl _, ⟨by simp, by simp, by simp⟩⟩
  | @undoKill n l k =>
    have hDG : RClosure I G k ⊆ G := fun _ h => (mem_RClosure.1 h).mem
    exact sound_mod_garbage hR hDG fun d hd e he hf =>
      mem_RClosure.2 (.feed (mem_RClosure.1 hd) he hf)

/-- **The rule removes nothing remembered**: no output of a removed edge is
remembered. -/
theorem coopR_quiet {G : Graph} {k : Edge} (hk : Quiet I G k) :
    ∀ e ∈ RClosure I G k, Quiet I G e := by
  intro e he
  have h := mem_RClosure.1 he
  clear he
  induction h with
  | kill _ => exact hk
  | feed _ he hf ih =>
    intro a ha hr
    obtain ⟨b, hb, hbe⟩ := hf
    exact ih b hb (remC_back ⟨_, he, hbe, ha⟩ hr)
  | forget _ _ _ hf => exact (mem_Fgt.1 hf).2.2

/-- **Progress**: whenever `n_l` is dead and remembered and no later incarnation
of `n` is, the rule fires. -/
theorem coopR_progress {G : Graph} (hR : Run I G) {n : ℕ} {l : ℤ} {k : Edge}
    (hl : 0 < l) (hk : k ∈ G) (hk₁ : Res.loc n l ∈ k.head) (hk₂ : Res.loc n (-l) ∈ k.tail)
    (hrem : LocRememberedC I G n l) (hlater : ∀ l', l < l' → ¬ LocRememberedC I G n l') :
    CoopBwdR I G (G \ RClosure I G k) :=
  .undoKill hl hk hk₁ hk₂ hrem (quiet_of_no_later hR.creachable hl hk hk₂ hlater)

lemma rclosure_view {G : Graph} (hI : Inv I G) {k x : Edge} (hx : x ∈ View G) :
    x ∈ RClosure I (View G) k ↔ x ∈ RClosure I G k := by
  rw [mem_RClosure, mem_RClosure]
  constructor
  · intro h
    clear hx
    induction h with
    | kill hk => exact .kill (View_subset hk)
    | feed _ he hf ih => exact .feed ih (View_subset he) hf
    | forget _ hg hko hf ih =>
      obtain ⟨he, hh, hq⟩ := mem_Fgt.1 hf
      exact .forget ih hg hko
        (mem_Fgt.2 ⟨View_subset he, hh, fun a ha h => hq a ha ((remC_view hI).2 h)⟩)
  · intro h
    revert hx
    induction h with
    | kill _ => exact fun hx => .kill hx
    | feed hd _ hf ih => exact fun hx => .feed (ih (view_down hx hd.mem hf)) hx hf
    | @forget kk e m g hkk hg hko hf ih =>
      intro hx
      have hkkV : kk ∈ View G := view_kill hkk.mem ⟨m, g, hg, hko.1, hko.2⟩
      obtain ⟨-, hh, hq⟩ := mem_Fgt.1 hf
      exact .forget (ih hkkV) hg hko
        (mem_Fgt.2 ⟨hx, hh, fun a ha h => hq a ha ((remC_view hI).1 h)⟩)

/-- **Lemma 5.5.1, repaired.** `Ψ ↜co Ψ'` implies that `𝒱(Ψ)` reaches, in at
most one step, some `H ⊇ 𝒱(Ψ')` with `H \ 𝒱(Ψ')` garbage. -/
theorem view_square_coop {G G' : Graph} (hR : Run I G) (h : CoopBwdR I G G') :
    Square (CoopBwdR I) G G' := by
  have hI := hR.reachable.inv
  cases h with
  | undoStep hu hk => exact square_undoStep hR hk hu fun h => .undoStep h hk
  | @undoKill n l k hl hk hk₁ hk₂ hrem hq =>
    refine square_of hR ?_ ?_
    · rintro s hs hsD (h | ⟨m, g, hg, hm, hkm⟩)
      · exact view_kill hs h
      by_cases hkG : Killed G m g
      · rcases Finset.mem_union.1 hm with hh | ht
        · -- `s` worked at a revived node, and was not forgotten: it is remembered
          obtain ⟨-, kk, hkk, h1, h2⟩ := hkG
          have hkkD : kk ∈ RClosure I G k := by
            by_contra hkkD
            exact hkm ⟨hg, kk, Finset.mem_sdiff.2 ⟨hkk, hkkD⟩, h1, h2⟩
          by_contra hsV
          refine hsD (mem_RClosure.2 (.forget (mem_RClosure.1 hkkD) hg ⟨h1, h2⟩
            (mem_Fgt.2 ⟨hs, hh, fun a ha hr => hsV (view_keeps_remembered hI hs ha hr)⟩)))
        · exact view_of_creates hs ht hkG
      · exact view_seed hs (Or.inr ⟨m, g, hg, hm, hkG⟩)
    · have : View G \ RClosure I (View G) k = View G \ RClosure I G k := by
        ext x
        simp only [Finset.mem_sdiff]
        constructor
        · rintro ⟨hx, hc⟩; exact ⟨hx, fun h => hc ((rclosure_view hI hx).2 h)⟩
        · rintro ⟨hx, hc⟩; exact ⟨hx, fun h => hc ((rclosure_view hI hx).1 h)⟩
      rw [← this]
      exact .single (.undoKill hl (view_kill hk ⟨n, l, hl, hk₁, hk₂⟩) hk₁ hk₂
        ((locRem_view hI).2 hrem) fun a ha h => hq a ha ((remC_view hI).1 h))

end RevHoles
