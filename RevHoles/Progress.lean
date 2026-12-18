import RevHoles.CooperativeGC

/-!
# Progress: the refined rule fires whenever the thesis says it should

`CoopBwdGC` undoes the kill `k` of `n_l` when `n_l` is remembered and `k` is
*quiet* (nothing it produced is remembered). The thesis instead asks that no later
incarnation `n_{l'}`, `l' > l`, be remembered. We show that, in the concrete
calculus, the thesis condition implies quietness, so the refined rule can always
fire when the thesis rule can (with "remembered" over full causality).

For this we need the concrete edge shapes of `sDπFR` (Figure "Reduction Rules"):

| rule | head | tail |
|---|---|---|
| msg, bang, new, fork, spawn-c, create-f | keys, `n_l` | keys |
| spawn-s | `κ`, `m_g` | `κ'` |
| spawn-f | `κ` | `κ'` |
| kill | `κ`, `n_l` | `κ'`, `n_{-l}` |
| create-s | `κ`, `n_l`, `m_{-g}` | `κ'`, `m_{g+1}` |

with `l, g` positive where they denote live incarnations (`g ≥ 0` in create-s,
`0` meaning "never existed"), and the creator `κ` of create-s running on `n_l`.
The process left by a kill is `0`, so it never acts (`ReadsNoDead`).
-/

namespace RevHoles

variable (I : Set Res)

/-- The concrete edge shapes of `sDπFR`, relative to the graph they extend. -/
inductive Shape (G : Graph) : Edge → Prop
  | onLoc {n : ℕ} {l : ℤ} {H T : Finset Res} : 0 < l → (∀ r ∈ H, r.isKey) →
      (∀ r ∈ T, r.isKey) → Shape G ⟨insert (.loc n l) H, T⟩
  | spawnS {κ κ' m : ℕ} {g : ℤ} : 0 < g → Shape G ⟨{.key κ, .loc m g}, {.key κ'}⟩
  | spawnF {κ κ' : ℕ} : Shape G ⟨{.key κ}, {.key κ'}⟩
  | kill {κ κ' n : ℕ} {l : ℤ} : 0 < l → Shape G ⟨{.key κ, .loc n l}, {.key κ', .loc n (-l)}⟩
  | create {κ κ' n m : ℕ} {l g : ℤ} : 0 < l → 0 ≤ g → m ≠ n →
      (LocOf G (.key κ) n l ∨ (Res.key κ ∈ I ∧ Res.loc n l ∈ I)) →
      Shape G ⟨{.key κ, .loc n l, .loc m (-g)}, {.key κ', .loc m (g + 1)}⟩

/-- The edge records a failure: it writes a dead incarnation. -/
def NegTail (k : Edge) : Prop := ∃ n i, i < 0 ∧ Res.loc n i ∈ k.tail

/-- The process left behind by a kill is `0`: no step reads it. -/
def ReadsNoDead (G : Graph) (e : Edge) : Prop :=
  ∀ r ∈ e.head, r.isKey → ∀ k ∈ G, NegTail k → r ∉ k.tail

/-- Graphs reachable by concrete `sDπFR` steps. -/
inductive CReachable : Graph → Prop
  | empty : CReachable ∅
  | step {G : Graph} {e : Edge} : CReachable G → ValidStep I G e → Shape I G e →
      ReadsNoDead G e → CReachable (insert e G)

variable {I}

/-! ## Invariants -/

lemma LocOf.mono {G H : Graph} (h : G ⊆ H) {k : Res} {n : ℕ} {l : ℤ} (hl : LocOf G k n l) :
    LocOf H k n l := by
  obtain ⟨e, he, hk, hloc⟩ := hl
  exact ⟨e, h he, hk, hloc⟩

lemma Shape.mono {G H : Graph} (h : G ⊆ H) {e : Edge} (hs : Shape I G e) : Shape I H e := by
  cases hs with
  | onLoc h₁ h₂ h₃ => exact .onLoc h₁ h₂ h₃
  | spawnS h₁ => exact .spawnS h₁
  | spawnF => exact .spawnF
  | kill h₁ => exact .kill h₁
  | create h₁ h₂ h₃ h₄ => exact .create h₁ h₂ h₃ (h₄.imp_left (LocOf.mono h))

lemma CReachable.reachable {G : Graph} (h : CReachable I G) : Reachable I G := by
  induction h with
  | empty => exact .empty
  | step _ hs _ _ ih => exact .step ih hs

lemma CReachable.shapes {G : Graph} (h : CReachable I G) : ∀ e ∈ G, Shape I G e := by
  induction h with
  | empty => simp
  | @step G e _ _ hs _ ih =>
    have hsub : G ⊆ insert e G := Finset.subset_insert e G
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hs.mono hsub
    · exact (ih x hx).mono hsub

/-- No edge reads the process left behind by a kill. -/
lemma CReachable.inert {G : Graph} (h : CReachable I G) :
    ∀ e ∈ G, ∀ k ∈ G, NegTail k → ∀ r ∈ e.head, r.isKey → r ∉ k.tail := by
  induction h with
  | empty => simp
  | @step G e hG hs _ hnd ih =>
    have hinv := hG.reachable.inv
    intro x hx y hy hneg r hr hkey hry
    rcases Finset.mem_insert.1 hx with hxe | hxG
    · subst hxe
      rcases Finset.mem_insert.1 hy with hye | hyG
      · -- `r` read and written by the same edge
        subst hye
        rcases hs.2.1 r hr with h | h
        · exact (hs.2.2.1 r hry).1 h
        · exact (hs.2.2.1 r hry).2 h
      · exact hnd r hr hkey y hyG hneg hry
    · rcases Finset.mem_insert.1 hy with hye | hyG
      · -- `r` existed before `y` wrote it
        subst hye
        rcases hinv.heads x hxG r hr with h | h
        · exact (hs.2.2.1 r hry).1 h
        · exact (hs.2.2.1 r hry).2 h
      · exact ih x hxG y hyG hneg r hr hkey hry

/-! ## The process left by a kill is never alive, and never acts -/

lemma kill_key_dead {G : Graph} (hinv : Inv I G) {κ κ' n : ℕ} {l : ℤ} (hl : 0 < l)
    (hk : (⟨{.key κ, .loc n l}, {.key κ', .loc n (-l)}⟩ : Edge) ∈ G) :
    ¬ AliveKey I G (.key κ') := by
  rintro ⟨-, m, i, ⟨e, he, hκe, hloc⟩, hpos, -⟩
  obtain rfl := hinv.unique e he _ hk _ hκe (by simp)
  rcases hloc with h | ⟨-, h⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Res.loc.injEq,
      false_or] at h
    omega
  · exact h n (-l) (by simp)

lemma kill_key_inert {G : Graph} (hR : CReachable I G) {κ κ' n : ℕ} {l : ℤ} (hl : 0 < l)
    (hk : (⟨{.key κ, .loc n l}, {.key κ', .loc n (-l)}⟩ : Edge) ∈ G) {b : Res} :
    ¬ Causes G (.key κ') b := by
  intro hc
  obtain ⟨c, e, he, h₁, -⟩ := hc.exists_step1
  exact hR.inert e he _ hk ⟨n, -l, by omega, by simp⟩ _ h₁ rfl (by simp)

/-! ## Alive consequences of a failure are remembered by a later incarnation -/

/-- Some incarnation of `n` later than `l` is remembered. -/
def Later (I : Set Res) (G : Graph) (n : ℕ) (l : ℤ) : Prop :=
  ∃ l', l < l' ∧ LocRememberedC I G n l'

/-- `r` is a failure `n_{-l'}` with `l' ≥ l`, or a later incarnation `n_{l'}`. -/
def Trail (G : Graph) (n : ℕ) (l : ℤ) (r : Res) : Prop :=
  (∃ l', l ≤ l' ∧ r = .loc n (-l')) ∨ (∃ l', l < l' ∧ r = .loc n l' ∧ Produced G r)

lemma remC_of {G : Graph} {c κs : Res} (hcs : c = κs ∨ Causes G c κs)
    (hal : AliveKey I G κs) : RememberedC I G c :=
  ⟨κs, hcs.imp (fun h => h.symm) id, hal⟩

lemma causes_of_step {G : Graph} {a c κs : Res} (st : Step1 G a c)
    (hcs : c = κs ∨ Causes G c κs) : Causes G a κs := by
  rcases hcs with rfl | h
  · exact .single st
  · exact .head st h

/-- One step along a causal path starting from the trail of `n`'s failure. -/
lemma trail_step {G : Graph} (hR : CReachable I G) {n : ℕ} {l : ℤ} (hl : 0 < l)
    {κs : Res} (hal : AliveKey I G κs) {e : Edge} (he : e ∈ G) {r c : Res}
    (hr : r ∈ e.head) (hc : c ∈ e.tail) (hcs : c = κs ∨ Causes G c κs)
    (IH : Trail G n l c → Later I G n l) (htr : Trail G n l r) : Later I G n l := by
  have hinv := hR.reachable.inv
  have hremc := remC_of hcs hal
  have hprod : Produced G c := ⟨e, he, hc⟩
  have hs := hR.shapes e he
  cases hs with
  | @onLoc n₀ l₀ H T hl₀ hH hT =>
    -- tail processes run on the location read
    have hT' := hT c hc
    rcases htr with ⟨l', hll, rfl⟩ | ⟨l', hll, rfl, -⟩
    · simp only [Finset.mem_insert, Res.loc.injEq] at hr
      rcases hr with ⟨-, h⟩ | h
      · omega
      · exact absurd (hH _ h) (by simp [Res.isKey])
    · simp only [Finset.mem_insert, Res.loc.injEq] at hr
      rcases hr with ⟨rfl, rfl⟩ | h
      · refine ⟨l', hll, c, ⟨_, he, hc, Or.inr ⟨by simp, fun m i h => ?_⟩⟩, hremc⟩
        exact absurd (hT _ h) (by simp [Res.isKey])
      · exact absurd (hH _ h) (by simp [Res.isKey])
  | @spawnS κ κ' m g hg =>
    simp only [Finset.mem_singleton] at hc
    subst hc
    rcases htr with ⟨l', hll, rfl⟩ | ⟨l', hll, rfl, -⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Res.loc.injEq,
        false_or] at hr
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Res.loc.injEq,
        false_or] at hr
      obtain ⟨rfl, rfl⟩ := hr
      refine ⟨l', hll, _, ⟨_, he, by simp, Or.inr ⟨by simp, fun m i h => ?_⟩⟩, hremc⟩
      simp at h
  | spawnF =>
    rcases htr with ⟨l', -, rfl⟩ | ⟨l', -, rfl, -⟩ <;> simp at hr
  | @kill κ κ' n₀ l₀ hl₀ =>
    rcases htr with ⟨l', hll, rfl⟩ | ⟨l', hll, rfl, -⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Res.loc.injEq,
        false_or] at hr
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Res.loc.injEq,
        false_or] at hr
      obtain ⟨rfl, rfl⟩ := hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · -- the process left by the kill: neither alive nor acting
        rcases hcs with rfl | h
        · exact absurd hal (kill_key_dead hinv hl₀ he)
        · exact absurd h (kill_key_inert hR hl₀ he)
      · exact IH (Or.inl ⟨l', hll.le, rfl⟩)
  | @create κ κ' n₀ m l₀ g hl₀ hg hmn hloc =>
    rcases htr with ⟨l', hll, rfl⟩ | ⟨l', hll, rfl, hpr⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Res.loc.injEq,
        false_or] at hr
      rcases hr with ⟨-, h⟩ | ⟨rfl, h⟩
      · omega
      · -- recreation of `n`: its process runs on `n_{l'+1}`
        have hg' : g = l' := by omega
        subst hg'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact ⟨g + 1, by omega, _, ⟨_, he, by simp, Or.inl (by simp)⟩, hremc⟩
        · exact IH (Or.inr ⟨g + 1, by omega, rfl, hprod⟩)
    · simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Res.loc.injEq,
        false_or] at hr
      rcases hr with ⟨rfl, rfl⟩ | ⟨-, h⟩
      · -- the creator runs on `n_{l'}` and caused the alive process
        have hcause : Causes G (.key κ) κs := causes_of_step ⟨_, he, by simp, hc⟩ hcs
        rcases hloc with hloc | ⟨-, hI⟩
        · exact ⟨l', hll, _, hloc, κs, Or.inr hcause, hal⟩
        · obtain ⟨p, hp, hpt⟩ := hpr
          exact absurd hI (hinv.tails_notI p hp _ hpt)
      · omega

/-- Every alive process caused by the trail of `n`'s failure is remembered by a
later incarnation of `n`. -/
theorem trail_later {G : Graph} (hR : CReachable I G) {n : ℕ} {l : ℤ} (hl : 0 < l)
    {κs : Res} (hal : AliveKey I G κs) :
    ∀ r, Causes G r κs → Trail G n l r → Later I G n l := by
  intro r hc
  induction hc using Relation.TransGen.head_induction_on with
  | single h =>
    obtain ⟨e, he, hr, hc⟩ := h
    refine trail_step hR hl hal he hr hc (Or.inl rfl) (fun htr => ?_)
    -- `κs` is a process, not a location
    rcases htr with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ <;> exact absurd hal.1 (by simp [Res.isKey])
  | head h' h IH =>
    obtain ⟨e, he, hr, hc⟩ := h'
    exact trail_step hR hl hal he hr hc (Or.inr h) IH

/-! ## Progress -/

/-- If no later incarnation of `n` is remembered, the failure of `n_l` is quiet. -/
theorem quiet_of_no_later {G : Graph} (hR : CReachable I G) {n : ℕ} {l : ℤ} {k : Edge}
    (hl : 0 < l) (hk : k ∈ G) (hk₂ : Res.loc n (-l) ∈ k.tail)
    (hlater : ∀ l', l < l' → ¬ LocRememberedC I G n l') : Quiet I G k := by
  have hinv := hR.reachable.inv
  have hnl : ¬ Later I G n l := fun ⟨l', h₁, h₂⟩ => hlater l' h₁ h₂
  have hs := hR.shapes k hk
  cases hs with
  | onLoc _ _ hT => exact absurd (hT _ hk₂) (by simp [Res.isKey])
  | spawnS => simp at hk₂
  | spawnF => simp at hk₂
  | @create κ κ' n₀ m l₀ g _ hg _ _ =>
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Res.loc.injEq,
      false_or] at hk₂
    omega
  | @kill κ κ' n₀ l₀ hl₀ =>
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Res.loc.injEq,
      false_or] at hk₂
    obtain ⟨rfl, hll⟩ := hk₂
    have hll' : l₀ = l := by omega
    subst hll'
    intro a ha ⟨κs, hκs, hal⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · rcases hκs with rfl | h
      · exact kill_key_dead hinv hl₀ hk hal
      · exact kill_key_inert hR hl₀ hk h
    · rcases hκs with rfl | h
      · exact absurd hal.1 (by simp [Res.isKey])
      · exact hnl (trail_later hR hl₀ hal _ h (Or.inl ⟨l₀, le_rfl, rfl⟩))

/-- **Progress.** In the concrete calculus, whenever the thesis' conditions hold
(`n_l` is dead and remembered, and no later incarnation of `n` is remembered), the
refined rule `undo-kill-cooperative` fires. -/
theorem progress {G : Graph} (hR : CReachable I G) {n : ℕ} {l : ℤ} {k : Edge}
    (hl : 0 < l) (hk : k ∈ G) (hk₁ : Res.loc n l ∈ k.head) (hk₂ : Res.loc n (-l) ∈ k.tail)
    (hrem : LocRememberedC I G n l) (hlater : ∀ l', l < l' → ¬ LocRememberedC I G n l') :
    CoopBwdGC I G (G \ ForgottenD I G n l k) :=
  .undoKill hl hk hk₁ hk₂ hrem (quiet_of_no_later hR hl hk hk₂ hlater)

end RevHoles
