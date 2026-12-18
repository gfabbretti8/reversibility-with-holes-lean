import RevHoles.FiltersRepaired

/-!
# Repaired cooperative filter

Lemma 5.5.1 fails (`Filters.lean`), and so does its natural repair under the rule
of `CooperativeGC.lean`: undoing a failure may remove the kill of another node
`m` performed by a forgotten process, which *revives* `m` together with work
nobody remembers (`tools/revival_check.py`).

**Rule** (`CoopBwdR`, recursive forgetting). Undoing the kill `k` of a remembered
`n_l` whose failure is quiet removes `𝓡(k)`, the least set that contains `k`, is
closed under consequences, and contains the forgotten work `𝓕ᵗ_{m_g}` of every
node `m_g` whose kill it contains. An edge is forgotten work of `m_g` if it
involves a process located at `m_g` and no remembered process.

**Filter** (`PhiPlus`). `Φ(Ψ)` keeps every kill, every edge involving a process on
an alive location, and every cause of a kept edge. It keeps every edge
involving a remembered process (`phiPlus_keeps_remembered`).

**Reachability** (`LReachable`). The concrete steps of `CReachable`, plus two
facts of the calculus: a process is consumed at most once, and a spawn to a
failed node (an edge touching no location) leaves an inert process.

**Theorems.**
* `coopR_sound_mod_garbage`: the rule is sound up to garbage.
* `coopR_quiet`: it removes nothing remembered.
* `coopR_progress`: it fires whenever the thesis says it should.
* `phiPlus_square`: if `Ψ ↜co Ψ'` then `Φ(Ψ) ↜co* H` with `Φ(Ψ') ⊆ H` and
  `H \ Φ(Ψ')` garbage. Garbage cannot be avoided: a spawn from a dead node can
  be forgotten without any rule being able to remove it.
-/

namespace RevHoles

variable (I : Set Res)

/-! ## Reachability with linear processes and inert failed spawns -/

/-- An edge touching no location: a spawn to a failed node. -/
def LocFree (e : Edge) : Prop := ∀ r ∈ e.head ∪ e.tail, r.isKey

inductive LReachable : Graph → Prop
  | empty : LReachable ∅
  | step {G : Graph} {e : Edge} : LReachable G → ValidStep I G e → Shape I G e →
      ReadsNoDead G e →
      (∀ r ∈ e.head, r.isKey → ∀ x ∈ G, r ∉ x.head) →
      (∀ s ∈ G, LocFree s → ∀ r ∈ s.tail, r ∉ e.head) →
      LReachable (insert e G)

variable {I}

lemma LReachable.creachable {G : Graph} (h : LReachable I G) : CReachable I G := by
  induction h with
  | empty => exact .empty
  | step _ hs hsh hnd _ _ ih => exact .step ih hs hsh hnd

lemma LReachable.reachable {G : Graph} (h : LReachable I G) : Reachable I G :=
  h.creachable.reachable

/-- A process is consumed at most once. -/
lemma LReachable.linear {G : Graph} (h : LReachable I G) :
    ∀ x ∈ G, ∀ y ∈ G, ∀ r, r.isKey → r ∈ x.head → r ∈ y.head → x = y := by
  induction h with
  | empty => simp
  | @step G e _ _ _ _ hlin _ ih =>
    intro x hx y hy r hr hrx hry
    rcases Finset.mem_insert.1 hx with hxe | hxG <;> rcases Finset.mem_insert.1 hy with hye | hyG
    · rw [hxe, hye]
    · rw [hxe] at hrx; exact absurd hry (hlin r hrx hr y hyG)
    · rw [hye] at hry; exact absurd hrx (hlin r hry hr x hxG)
    · exact ih x hxG y hyG r hr hrx hry

/-- Nothing reads the process left by a spawn to a failed node. -/
lemma LReachable.inert {G : Graph} (h : LReachable I G) :
    ∀ s ∈ G, LocFree s → ∀ q ∈ G, ¬ Feeds s q := by
  induction h with
  | empty => simp
  | @step G e hG hs _ _ _ hin ih =>
    have hinv := hG.reachable.inv
    intro s hsG hfree q hq ⟨r, hrs, hrq⟩
    obtain ⟨-, hhd, htl, -⟩ := hs
    rcases Finset.mem_insert.1 hsG with hse | hsG'
    · rw [hse] at hrs
      rcases Finset.mem_insert.1 hq with hqe | hq'
      · rw [hqe] at hrq
        rcases hhd r hrq with h | h
        · exact (htl r hrs).1 h
        · exact (htl r hrs).2 h
      · rcases hinv.heads q hq' r hrq with h | h
        · exact (htl r hrs).1 h
        · exact (htl r hrs).2 h
    · rcases Finset.mem_insert.1 hq with hqe | hq'
      · rw [hqe] at hrq; exact hin s hsG' hfree r hrs hrq
      · exact ih s hsG' hfree q hq' ⟨r, hrs, hrq⟩

/-! ## The filter `Φ` -/

variable (I)

/-- Seeds of `Φ`: failure records, and edges involving a process on an alive
location. -/
def PhiSeed (G : Graph) (e : Edge) : Prop :=
  IsKill e ∨ ∃ κ ∈ e.head ∪ e.tail, AliveKey I G κ

/-- The least set containing the edges of `G` satisfying `P` that is closed under
causes. -/
inductive InDown (G : Graph) (P : Edge → Prop) : Edge → Prop
  | seed {e : Edge} : e ∈ G → P e → InDown G P e
  | down {d q : Edge} : InDown G P q → d ∈ G → Feeds d q → InDown G P d

open Classical in
/-- `Φ(Ψ)`. -/
noncomputable def PhiPlus (G : Graph) : Graph := G.filter (InDown G (PhiSeed I G))

variable {I}

lemma InDown.mem {G : Graph} {P : Edge → Prop} {e : Edge} (h : InDown G P e) : e ∈ G := by
  cases h with
  | seed h _ => exact h
  | down _ h _ => exact h

lemma mem_PhiPlus {G : Graph} {e : Edge} : e ∈ PhiPlus I G ↔ InDown G (PhiSeed I G) e := by
  classical
  simp only [PhiPlus, Finset.mem_filter, and_iff_right_iff_imp]
  exact InDown.mem

lemma PhiPlus_subset {G : Graph} : PhiPlus I G ⊆ G := fun _ h => (mem_PhiPlus.1 h).mem

lemma phi_seed {G : Graph} {e : Edge} (he : e ∈ G) (hs : PhiSeed I G e) : e ∈ PhiPlus I G :=
  mem_PhiPlus.2 (.seed he hs)

lemma phi_down {G : Graph} {d q : Edge} (hq : q ∈ PhiPlus I G) (hd : d ∈ G) (hf : Feeds d q) :
    d ∈ PhiPlus I G :=
  mem_PhiPlus.2 (.down (mem_PhiPlus.1 hq) hd hf)

lemma phi_kill {G : Graph} {k : Edge} (hk : k ∈ G) (h : IsKill k) : k ∈ PhiPlus I G :=
  phi_seed hk (Or.inl h)

lemma phi_cases {G : Graph} {e : Edge} (he : e ∈ PhiPlus I G) :
    PhiSeed I G e ∨ ∃ q ∈ PhiPlus I G, Feeds e q := by
  cases mem_PhiPlus.1 he with
  | seed _ h => exact Or.inl h
  | down hq _ hf => exact Or.inr ⟨_, mem_PhiPlus.2 hq, hf⟩

lemma phi_min {G P : Graph} (hseed : ∀ e ∈ G, PhiSeed I G e → e ∈ P)
    (hdown : ∀ q ∈ P, ∀ d ∈ G, Feeds d q → d ∈ P) : PhiPlus I G ⊆ P := by
  have : ∀ e, InDown G (PhiSeed I G) e → e ∈ P := by
    intro e h
    induction h with
    | seed h hs => exact hseed _ h hs
    | down _ hd hf ih => exact hdown _ ih _ hd hf
  exact fun e he => this e (mem_PhiPlus.1 he)

/-! ## `Φ(Ψ)` sees what `Ψ` remembers -/

lemma Causes.last {G : Graph} {a b : Res} (h : Causes G a b) : ∃ z ∈ G, b ∈ z.tail := by
  obtain ⟨c, -, z, hz, -, hb⟩ := Relation.TransGen.tail'_iff.1 h
  exact ⟨z, hz, hb⟩

lemma causes_phi {G : Graph} (hI : Inv I G) {a b : Res} (h : Causes G a b) :
    ∀ x ∈ PhiPlus I G, b ∈ x.tail → Causes (PhiPlus I G) a b := by
  induction h with
  | single st =>
    intro x hx hb
    obtain ⟨y, hy, ha, hby⟩ := st
    have hyx := hI.unique y hy x (PhiPlus_subset hx) _ hby hb
    rw [hyx] at ha hby
    exact .single ⟨x, hx, ha, hby⟩
  | @tail c b' hc st ih =>
    intro x hx hb
    obtain ⟨y, hy, hcy, hby⟩ := st
    have hyx := hI.unique y hy x (PhiPlus_subset hx) _ hby hb
    rw [hyx] at hcy hby
    obtain ⟨z, hz, hcz⟩ := Causes.last hc
    exact .tail (ih z (phi_down hx hz ⟨c, hcz, hcy⟩) hcz) ⟨x, hx, hcy, hby⟩

lemma aliveKey_producer {G : Graph} {κ : Res} (h : AliveKey I G κ) :
    ∃ p ∈ PhiPlus I G, κ ∈ p.tail := by
  obtain ⟨hk, n, l, ⟨p, hp, hκp, hloc⟩, ha⟩ := h
  exact ⟨p, phi_seed hp (Or.inr ⟨κ, Finset.mem_union_right _ hκp, hk, n, l,
    ⟨p, hp, hκp, hloc⟩, ha⟩), hκp⟩

lemma killed_phi {G : Graph} {n : ℕ} {l : ℤ} : Killed (PhiPlus I G) n l ↔ Killed G n l := by
  constructor
  · exact Killed.mono PhiPlus_subset
  · rintro ⟨hl, k, hk, h1, h2⟩
    exact ⟨hl, k, phi_kill hk ⟨n, l, hl, h1, h2⟩, h1, h2⟩

lemma alive_phi_of {G : Graph} {p : Edge} (hp : p ∈ PhiPlus I G) {n : ℕ} {l : ℤ}
    (hloc : Res.loc n l ∈ p.tail ∨ Res.loc n l ∈ p.head) (ha : Alive I G n l) :
    Alive I (PhiPlus I G) n l := by
  obtain ⟨hl, hprod, hk⟩ := ha
  refine ⟨hl, ?_, fun h => hk (killed_phi.1 h)⟩
  rcases hloc with h | h
  · exact Or.inr ⟨p, hp, h⟩
  · rcases hprod with h' | ⟨r, hr, hrt⟩
    · exact Or.inl h'
    · exact Or.inr ⟨r, phi_down hp hr ⟨_, hrt, h⟩, hrt⟩

lemma aliveKey_phi {G : Graph} (hI : Inv I G) {κ : Res} :
    AliveKey I (PhiPlus I G) κ ↔ AliveKey I G κ := by
  constructor
  · rintro ⟨hk, n, l, hloc, hl, hprod, hkill⟩
    exact ⟨hk, n, l, LocOf.mono PhiPlus_subset hloc, hl,
      hprod.imp_right (Produced.mono PhiPlus_subset), fun h => hkill (killed_phi.2 h)⟩
  · intro h
    obtain ⟨p, hp, hκp⟩ := aliveKey_producer h
    obtain ⟨hk, n, l, ⟨p', hp', hκp', hloc⟩, ha⟩ := h
    have hpp : p' = p := hI.unique p' hp' p (PhiPlus_subset hp) κ hκp' hκp
    rw [hpp] at hloc
    refine ⟨hk, n, l, ⟨p, hp, hκp, hloc⟩, alive_phi_of hp ?_ ha⟩
    rcases hloc with h | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h

lemma remC_phi {G : Graph} (hI : Inv I G) {r : Res} :
    RememberedC I (PhiPlus I G) r ↔ RememberedC I G r := by
  constructor
  · rintro ⟨κ, hκ, ha⟩
    exact ⟨κ, hκ.imp_right (Causes.mono PhiPlus_subset), (aliveKey_phi hI).1 ha⟩
  · rintro ⟨κ, hκ, ha⟩
    refine ⟨κ, ?_, (aliveKey_phi hI).2 ha⟩
    rcases hκ with h | h
    · exact Or.inl h
    · obtain ⟨p, hp, hκp⟩ := aliveKey_producer ha
      exact Or.inr (causes_phi hI h p hp hκp)

lemma locOf_phi {G : Graph} (hI : Inv I G) {x : Edge} {κ : Res} {m : ℕ} {g : ℤ}
    (hx : x ∈ PhiPlus I G) (hκ : κ ∈ x.head ∪ x.tail) (h : LocOf G κ m g) :
    LocOf (PhiPlus I G) κ m g := by
  obtain ⟨p, hp, hκp, hloc⟩ := h
  refine ⟨p, ?_, hκp, hloc⟩
  rcases Finset.mem_union.1 hκ with hh | ht
  · exact phi_down hx hp ⟨κ, hκp, hh⟩
  · rw [hI.unique p hp x (PhiPlus_subset hx) κ hκp ht]
    exact hx

/-- `Φ` keeps every edge involving a remembered process. -/
theorem phiPlus_keeps_remembered {G : Graph} (hL : LReachable I G) {x : Edge} (hx : x ∈ G)
    {κ : Res} (hκ : κ ∈ x.head ∪ x.tail) (hk : κ.isKey) (hrem : RememberedC I G κ) :
    x ∈ PhiPlus I G := by
  have hI := hL.reachable.inv
  obtain ⟨κ', hκ', ha⟩ := hrem
  rcases hκ' with h | hc
  · subst h
    exact phi_seed hx (Or.inr ⟨_, hκ, ha⟩)
  · obtain ⟨p, hp, hκp⟩ := aliveKey_producer ha
    obtain ⟨c, ⟨y, hy, hκy, -⟩, -⟩ := Relation.TransGen.head'_iff.1 (causes_phi hI hc p hp hκp)
    rcases Finset.mem_union.1 hκ with hh | ht
    · rw [hL.linear x hx y (PhiPlus_subset hy) κ hk hh hκy]
      exact hy
    · exact phi_down hy hx ⟨κ, ht, hκy⟩

/-! ## The rule: recursive forgetting -/

variable (I)

open Classical in
/-- `𝓕ᵗ_{m_g}(Ψ)`: edges involving a process located at `m_g` and no remembered
process. -/
noncomputable def Fgt (G : Graph) (m : ℕ) (g : ℤ) : Graph :=
  G.filter fun e => (∃ κ ∈ e.head ∪ e.tail, κ.isKey ∧ LocOf G κ m g) ∧
    ∀ κ ∈ e.head ∪ e.tail, κ.isKey → ¬ RememberedC I G κ

/-- `𝓡(k)`: generated by `k`, closed under consequences and under forgetting the
work of every node whose kill it contains. -/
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

lemma mem_Fgt {G : Graph} {m : ℕ} {g : ℤ} {e : Edge} : e ∈ Fgt I G m g ↔ e ∈ G ∧
    (∃ κ ∈ e.head ∪ e.tail, κ.isKey ∧ LocOf G κ m g) ∧
      ∀ κ ∈ e.head ∪ e.tail, κ.isKey → ¬ RememberedC I G κ := by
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

/-- **Soundness up to garbage** of the rule with recursive forgetting. -/
theorem coopR_sound_mod_garbage {G G' : Graph} (hR : Reachable I G) (h : CoopBwdR I G G') :
    ∃ H, Relation.ReflTransGen (CompleteBwd I) G H ∧ G' ⊆ H ∧ Garbage H (H \ G') := by
  cases h with
  | undoStep hu _ =>
    exact ⟨_, .single ⟨_, hu, rfl⟩, subset_refl _, ⟨by simp, by simp, by simp⟩⟩
  | @undoKill n l k =>
    have hDG : RClosure I G k ⊆ G := fun _ h => (mem_RClosure.1 h).mem
    exact sound_mod_garbage hR hDG fun d hd e he hf =>
      mem_RClosure.2 (.feed (mem_RClosure.1 hd) he hf)

/-- **Progress** for recursive forgetting. In the concrete calculus, whenever the
thesis' conditions hold (`n_l` is dead and remembered, and no later incarnation of
`n` is remembered), `undo-kill-recursive` fires. -/
theorem coopR_progress {G : Graph} (hR : CReachable I G) {n : ℕ} {l : ℤ} {k : Edge}
    (hl : 0 < l) (hk : k ∈ G) (hk₁ : Res.loc n l ∈ k.head) (hk₂ : Res.loc n (-l) ∈ k.tail)
    (hrem : LocRememberedC I G n l) (hlater : ∀ l', l < l' → ¬ LocRememberedC I G n l') :
    CoopBwdR I G (G \ RClosure I G k) :=
  .undoKill hl hk hk₁ hk₂ hrem (quiet_of_no_later hR hl hk hk₂ hlater)

lemma remC_back {G : Graph} {b a : Res} (hs : Step1 G b a) (h : RememberedC I G a) :
    RememberedC I G b := by
  obtain ⟨κ, hκ, ha⟩ := h
  refine ⟨κ, Or.inr ?_, ha⟩
  rcases hκ with rfl | hc
  · exact .single hs
  · exact .head hs hc

lemma head_key_of_tail_loc {G : Graph} {x : Edge} (hsh : Shape I G x) {a : Res}
    (ha : a ∈ x.tail) (hk : a.isKey = false) : ∃ κ ∈ x.head, κ.isKey := by
  cases hsh with
  | onLoc _ _ hT => simp [hT _ ha] at hk
  | spawnS _ => simp at ha; subst ha; simp [Res.isKey] at hk
  | spawnF => simp at ha; subst ha; simp [Res.isKey] at hk
  | @kill κ κ' n l _ => exact ⟨.key κ, by simp, rfl⟩
  | @create κ κ' n m l g _ _ _ _ => exact ⟨.key κ, by simp, rfl⟩

/-- **Nothing remembered is removed.** -/
theorem coopR_quiet {G : Graph} (hC : CReachable I G) {k : Edge} (hk : Quiet I G k) :
    ∀ e ∈ RClosure I G k, Quiet I G e := by
  intro e he
  have h := mem_RClosure.1 he
  clear he
  induction h with
  | kill _ => exact hk
  | feed _ he' hf ih =>
    intro a ha hra
    obtain ⟨b, hb, hbe⟩ := hf
    exact ih b hb (remC_back ⟨_, he', hbe, ha⟩ hra)
  | @forget kk x m g _ _ _ hfg _ =>
    obtain ⟨hxG, -, hall⟩ := mem_Fgt.1 hfg
    intro a ha hra
    cases hkey : a.isKey
    · obtain ⟨κ, hκ, hκk⟩ := head_key_of_tail_loc (hC.shapes x hxG) ha hkey
      exact hall κ (Finset.mem_union_left _ hκ) hκk (remC_back ⟨x, hxG, hκ, ha⟩ hra)
    · exact hall a (Finset.mem_union_right _ ha) hkey hra

/-! ## The square -/

lemma fgt_phi {G : Graph} (hI : Inv I G) {m : ℕ} {g : ℤ} {e : Edge} :
    e ∈ Fgt I (PhiPlus I G) m g ↔ e ∈ Fgt I G m g ∧ e ∈ PhiPlus I G := by
  simp only [mem_Fgt, remC_phi hI]
  constructor
  · rintro ⟨he, ⟨κ, hκ, hk, hloc⟩, hall⟩
    exact ⟨⟨PhiPlus_subset he, ⟨κ, hκ, hk, LocOf.mono PhiPlus_subset hloc⟩, hall⟩, he⟩
  · rintro ⟨⟨-, ⟨κ, hκ, hk, hloc⟩, hall⟩, he⟩
    exact ⟨he, ⟨κ, hκ, hk, locOf_phi hI he hκ hloc⟩, hall⟩

/-- The rule computes the same removed set on `Φ(Ψ)` as on `Ψ`, restricted to
`Φ(Ψ)`. -/
lemma rclosure_phi {G : Graph} (hI : Inv I G) {k : Edge} (hk : k ∈ PhiPlus I G) :
    RClosure I (PhiPlus I G) k = RClosure I G k ∩ PhiPlus I G := by
  ext e
  simp only [mem_RClosure, Finset.mem_inter]
  constructor
  · intro h
    refine ⟨?_, h.mem⟩
    induction h with
    | kill _ => exact .kill (PhiPlus_subset hk)
    | feed _ he hf ih => exact .feed ih (PhiPlus_subset he) hf
    | forget _ hg hkk he ih => exact .forget ih hg hkk ((fgt_phi hI).1 he).1
  · rintro ⟨h, he⟩
    induction h with
    | kill _ => exact .kill hk
    | feed hd _ hf ih => exact .feed (ih (phi_down he hd.mem hf)) he hf
    | @forget kk e' m g hkk hg hkill hfg ih =>
      exact .forget (ih (phi_kill hkk.mem ⟨m, g, hg, hkill.1, hkill.2⟩)) hg hkill
        ((fgt_phi hI).2 ⟨hfg, he⟩)

lemma phi_erase_subset {G : Graph} {e : Edge} (hnk : ¬ IsKill e) :
    PhiPlus I (G.erase e) ⊆ PhiPlus I G := by
  apply phi_min
  · intro x hx hs
    have hxG := Finset.mem_of_mem_erase hx
    refine phi_seed hxG ?_
    rcases hs with h | ⟨κ, hκ, hk, n, l, hloc, hl, hprod, hkill⟩
    · exact Or.inl h
    · exact Or.inr ⟨κ, hκ, hk, n, l, LocOf.mono (Finset.erase_subset _ _) hloc, hl,
        hprod.imp_right (Produced.mono (Finset.erase_subset _ _)),
        fun h => hkill ((killed_erase hnk).2 h)⟩
  · intro q hq d hd hf
    exact phi_down hq (Finset.mem_of_mem_erase hd) hf

/-- Undoing a failure adds nothing to `Φ`: a process on a revived node either
involves a remembered process, or its edge is forgotten work and was removed. -/
lemma phi_rclosure_subset {G : Graph} (hL : LReachable I G) {k : Edge} :
    PhiPlus I (G \ RClosure I G k) ⊆ PhiPlus I G := by
  apply phi_min
  · intro x hx hs
    obtain ⟨hxG, hxD⟩ := Finset.mem_sdiff.1 hx
    rcases hs with h | ⟨κ, hκ, hk, m, g, hloc, hg, hprod, hkill⟩
    · exact phi_seed hxG (Or.inl h)
    have hlocG := LocOf.mono Finset.sdiff_subset hloc
    by_cases hK : Killed G m g
    · obtain ⟨-, kk, hkk, h1, h2⟩ := hK
      have hkkD : kk ∈ RClosure I G k := by
        by_contra hn
        exact hkill ⟨hg, kk, Finset.mem_sdiff.2 ⟨hkk, hn⟩, h1, h2⟩
      have : ∃ κr ∈ x.head ∪ x.tail, κr.isKey ∧ RememberedC I G κr := by
        by_contra hn
        push Not at hn
        exact hxD (mem_RClosure.2 (.forget (mem_RClosure.1 hkkD) hg ⟨h1, h2⟩
          (mem_Fgt.2 ⟨hxG, ⟨κ, hκ, hk, hlocG⟩, hn⟩)))
      obtain ⟨κr, hκr, hkr, hrem⟩ := this
      exact phiPlus_keeps_remembered hL hxG hκr hkr hrem
    · exact phi_seed hxG (Or.inr ⟨κ, hκ, hk, m, g, hlocG, hg,
        hprod.imp_right (Produced.mono Finset.sdiff_subset), hK⟩)
  · intro q hq d hd hf
    exact phi_down hq (Finset.mem_sdiff.1 hd).1 hf

/-- An edge kept in `Ψ` but not in `Ψ'` acts on a location that is dead in `Ψ'`. -/
lemma not_phi_anchor {G G1 : Graph} (hL : LReachable I G) (hG1 : G1 ⊆ G)
    (hcl : ∀ d ∈ G, d ∉ G1 → ∀ q ∈ G, Feeds d q → q ∉ G1)
    {x : Edge} (hx1 : x ∈ G1) (hxΦ : x ∈ PhiPlus I G) (hn : x ∉ PhiPlus I G1) :
    ∃ n l, ReadsLive x n l ∧ Killed G1 n l := by
  have hI := hL.reachable.inv
  have hxG := hG1 hx1
  have hns : ¬ PhiSeed I G1 x := fun h => hn (phi_seed hx1 h)
  have hprod1 : ∀ p ∈ G, ∀ r ∈ p.tail, r ∈ x.head → p ∈ G1 := fun p hp r hr hrx => by
    by_contra h
    exact hcl p hp h x hxG ⟨r, hr, hrx⟩ hx1
  have halive : ∀ a b, Res.loc a b ∈ x.head → 0 < b → ¬ Killed G1 a b → Alive I G1 a b := by
    intro a b hab hb hk
    refine ⟨hb, ?_, hk⟩
    rcases hI.heads x hxG _ hab with h | ⟨p, hp, hpt⟩
    · exact Or.inl h
    · exact Or.inr ⟨p, hprod1 p hp _ hpt hab, hpt⟩
  have hnonempty := hI.nonempty x hxG
  have hinert := hL.inert x hxG
  cases hL.creachable.shapes x hxG with
  | @onLoc a b H T hb hH hT =>
    by_cases hk : Killed G1 a b
    · refine ⟨a, b, ⟨by simp, hb, fun i hi => ?_⟩, hk⟩
      simpa [Res.isKey] using hT _ hi
    · obtain ⟨κ', hκ'⟩ := hnonempty
      exact absurd (Or.inr ⟨κ', Finset.mem_union_right _ hκ', hT _ hκ', a, b,
        ⟨_, hx1, hκ', Or.inr ⟨by simp, fun m i hi => by simpa [Res.isKey] using hT _ hi⟩⟩,
        halive a b (by simp) hb hk⟩) hns
  | @spawnS κ κ' m g hg =>
    by_cases hk : Killed G1 m g
    · exact ⟨m, g, ⟨by simp, hg, by simp⟩, hk⟩
    · exact absurd (Or.inr ⟨.key κ', by simp, rfl, m, g,
        ⟨_, hx1, by simp, Or.inr ⟨by simp, by simp⟩⟩, halive m g (by simp) hg hk⟩) hns
  | @spawnF κ κ' =>
    exfalso
    rcases phi_cases hxΦ with hs | ⟨q, hq, hf⟩
    · rcases hs with ⟨n, l, _, h1, -⟩ | ⟨κ0, hκ0, hk0, a, b, ⟨p, hp, hκp, hloc⟩, ha⟩
      · simp at h1
      · simp only [Finset.mem_union, Finset.mem_singleton] at hκ0
        rcases hκ0 with h0 | h0
        · subst h0
          have hp1 := hprod1 p hp _ hκp (by simp)
          refine hns (Or.inr ⟨.key κ, by simp, rfl, a, b, ⟨p, hp1, hκp, hloc⟩, ?_⟩)
          obtain ⟨hb, hpr, hkG⟩ := ha
          refine ⟨hb, ?_, fun h => hkG (Killed.mono hG1 h)⟩
          rcases hloc with h | ⟨h, -⟩
          · exact Or.inr ⟨p, hp1, h⟩
          · rcases hpr with h' | ⟨r, hr, hrt⟩
            · exact Or.inl h'
            · refine Or.inr ⟨r, ?_, hrt⟩
              by_contra hr1
              exact hcl r hr hr1 p hp ⟨_, hrt, h⟩ hp1
        · subst h0
          have := hI.unique p hp _ hxG _ hκp (by simp)
          subst this
          rcases hloc with h | ⟨h, -⟩ <;> simp at h
    · refine hinert ?_ q (PhiPlus_subset hq) hf
      intro r hr
      simp only [Finset.mem_union, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> rfl
  | @kill κ κ' n l hl =>
    exact absurd (Or.inl ⟨n, l, hl, by simp, by simp⟩) hns
  | @create κ κ' n m l g hl hg hmn _ =>
    by_cases hk : Killed G1 n l
    · refine ⟨n, l, ⟨by simp, hl, fun i hi => ?_⟩, hk⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Res.loc.injEq, reduceCtorEq,
        false_or] at hi
      exact hmn hi.1.symm
    · by_cases hk2 : Killed G1 m (g + 1)
      · obtain ⟨hpos, kk, hkk, h1, h2⟩ := hk2
        exact absurd (phi_down (phi_kill hkk ⟨m, g + 1, hpos, h1, h2⟩) hx1 ⟨_, by simp, h1⟩) hn
      · exact absurd (Or.inr ⟨.key κ', by simp, rfl, m, g + 1,
          ⟨_, hx1, by simp, Or.inl (by simp)⟩, ⟨by omega, Or.inr ⟨_, hx1, by simp⟩, hk2⟩⟩) hns

lemma phi_garbage {G G1 : Graph} (hL : LReachable I G) (hG1 : G1 ⊆ G)
    (hcl : ∀ d ∈ G, d ∉ G1 → ∀ q ∈ G, Feeds d q → q ∉ G1)
    (hsub : PhiPlus I G1 ⊆ PhiPlus I G) :
    Garbage (PhiPlus I G ∩ G1) ((PhiPlus I G ∩ G1) \ PhiPlus I G1) := by
  refine ⟨Finset.sdiff_subset, ?_, ?_⟩
  · intro x hx q hq hf
    refine Finset.mem_sdiff.2 ⟨hq, fun hq1 => (Finset.mem_sdiff.1 hx).2 ?_⟩
    exact phi_down hq1 (Finset.mem_inter.1 (Finset.mem_sdiff.1 hx).1).2 hf
  · intro x hx
    obtain ⟨hxH, hxn⟩ := Finset.mem_sdiff.1 hx
    obtain ⟨hxΦ, hx1⟩ := Finset.mem_inter.1 hxH
    obtain ⟨n, l, hr, hpos, k, hk, h1, h2⟩ := not_phi_anchor hL hG1 hcl hx1 hxΦ hxn
    have hkΦ1 : k ∈ PhiPlus I G1 := phi_kill hk ⟨n, l, hpos, h1, h2⟩
    exact ⟨x, .refl, hx, n, l, k, hr, Finset.mem_inter.2 ⟨hsub hkΦ1, hk⟩,
      fun h => (Finset.mem_sdiff.1 h).2 hkΦ1, h1, h2⟩

/-- **Lemma 5.5.1, repaired.** With the rule of recursive forgetting and the filter
`Φ`, a cooperative step of `Ψ` is matched by `Φ(Ψ)` in at most one step, up to
garbage: `Φ(Ψ) ↜co* H`, `Φ(Ψ') ⊆ H` and `H \ Φ(Ψ')` is garbage. -/
theorem phiPlus_square {G G1 : Graph} (hL : LReachable I G) (h : CoopBwdR I G G1) :
    ∃ H, Relation.ReflTransGen (CoopBwdR I) (PhiPlus I G) H ∧ PhiPlus I G1 ⊆ H ∧
      Garbage H (H \ PhiPlus I G1) := by
  have hI := hL.reachable.inv
  cases h with
  | @undoStep e hu hnk =>
    have hsub := phi_erase_subset (I := I) (G := G) hnk
    refine ⟨PhiPlus I G ∩ G.erase e, ?_,
      fun x hx => Finset.mem_inter.2 ⟨hsub hx, PhiPlus_subset hx⟩, ?_⟩
    · by_cases he : e ∈ PhiPlus I G
      · have heq : PhiPlus I G ∩ G.erase e = (PhiPlus I G).erase e := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_erase]
          constructor
          · rintro ⟨h1, h2, -⟩
            exact ⟨h2, h1⟩
          · rintro ⟨h2, h1⟩
            exact ⟨h1, h2, PhiPlus_subset h1⟩
        rw [heq]
        refine .single (CoopBwdR.undoStep ⟨he, ?_,
          fun a ha b hc => hu.2.2 a ha b (Causes.mono PhiPlus_subset hc)⟩ hnk)
        intro n l hn hl hnt
        obtain ⟨-, hprod, hk⟩ := hu.2.1 n l hn hl hnt
        refine ⟨hl, ?_, fun h => hk (killed_phi.1 h)⟩
        rcases hprod with h | ⟨p, hp, hpt⟩
        · exact Or.inl h
        · exact Or.inr ⟨p, phi_down he hp ⟨_, hpt, hn⟩, hpt⟩
      · have heq : PhiPlus I G ∩ G.erase e = PhiPlus I G := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_erase]
          constructor
          · exact fun h => h.1
          · intro h
            exact ⟨h, fun hxe => he (hxe ▸ h), PhiPlus_subset h⟩
        simp only [heq]
        exact .refl
    · refine phi_garbage hL (Finset.erase_subset _ _) ?_ hsub
      intro d hd hd1 q hq ⟨a, ha, haq⟩ _
      have hde : d = e := by
        by_contra hne
        exact hd1 (Finset.mem_erase.2 ⟨hne, hd⟩)
      subst hde
      obtain ⟨b, hb⟩ := hI.nonempty q hq
      exact hu.2.2 a ha b (.single ⟨q, hq, haq, hb⟩)
  | @undoKill n l k hl hk h1 h2 hrem hq =>
    have hkΦ : k ∈ PhiPlus I G := phi_kill hk ⟨n, l, hl, h1, h2⟩
    have hsub := phi_rclosure_subset hL (k := k)
    have heq : PhiPlus I G \ RClosure I (PhiPlus I G) k =
        PhiPlus I G ∩ (G \ RClosure I G k) := by
      rw [rclosure_phi hI hkΦ]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro ⟨hx, hn⟩
        exact ⟨hx, PhiPlus_subset hx, fun h => hn ⟨h, hx⟩⟩
      · rintro ⟨hx, -, hn⟩
        exact ⟨hx, fun h => hn h.1⟩
    refine ⟨PhiPlus I G ∩ (G \ RClosure I G k), ?_,
      fun x hx => Finset.mem_inter.2 ⟨hsub hx, PhiPlus_subset hx⟩, ?_⟩
    · rw [← heq]
      refine .single (CoopBwdR.undoKill hl hkΦ h1 h2 ?_ ?_)
      · obtain ⟨κ, ⟨p, hp, hκp, hloc⟩, hr⟩ := hrem
        have hpΦ : p ∈ PhiPlus I G := by
          obtain ⟨κ', hκ', ha⟩ := hr
          obtain ⟨p', hp', hκp'⟩ := aliveKey_producer ha
          rcases hκ' with h | hc
          · rw [h] at hκp'
            rw [hI.unique p hp p' (PhiPlus_subset hp') _ hκp hκp']
            exact hp'
          · obtain ⟨c, ⟨y, hy, hκy, -⟩, -⟩ :=
              Relation.TransGen.head'_iff.1 (causes_phi hI hc p' hp' hκp')
            exact phi_down hy hp ⟨κ, hκp, hκy⟩
        exact ⟨κ, ⟨p, hpΦ, hκp, hloc⟩, (remC_phi hI).2 hr⟩
      · intro a ha hra
        exact hq a ha ((remC_phi hI).1 hra)
    · refine phi_garbage hL Finset.sdiff_subset ?_ hsub
      intro d hd hd1 q hq' hf hq1
      have hdD : d ∈ RClosure I G k := by
        by_contra hn
        exact hd1 (Finset.mem_sdiff.2 ⟨hd, hn⟩)
      exact (Finset.mem_sdiff.1 hq1).2 (mem_RClosure.2 (.feed (mem_RClosure.1 hdD) hq' hf))

end RevHoles
