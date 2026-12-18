import RevHoles.Progress
import RevHoles.NonCooperative

/-!
# Repaired non-cooperative filter

Lemma 5.4.1 fails because `ξ` may drop a failure record that a later backward
step makes relevant again (`Filters.lean`). The repaired filter `ξ⁺` never drops
a failure record: it keeps

* every kill edge, and
* every edge that touches an alive location.

**Theorem** (`xiPlus_square`). If `Ψ ↜nc Ψ'` then `ξ⁺(Ψ) ↜nc* ξ⁺(Ψ')`.

An ordinary step commutes with `ξ⁺` in at most one step. For `undo-failures`,
the filtered graph first runs `undo-failures` itself and then undoes, one by one
from the leaves, the edges that the full graph saw as consequences of a failure
but the filtered graph does not, because their link to the failure went through
an edge `ξ⁺` dropped.
-/

namespace RevHoles

variable {I : Set Res}

/-! ## Reachable graphs are acyclic -/

lemma no_step_from_fresh {G : Graph} {e : Edge} (hG : Inv I G) (hs : ValidStep I G e)
    {y z : Res} (hy : y ∈ e.tail) : ¬ Step1 (insert e G) y z := by
  rintro ⟨x, hx, hyx, -⟩
  obtain ⟨-, hhd, htl, -⟩ := hs
  rcases Finset.mem_insert.1 hx with rfl | hx
  · rcases hhd y hyx with h | h
    · exact (htl y hy).1 h
    · exact (htl y hy).2 h
  · rcases hG.heads x hx y hyx with h | h
    · exact (htl y hy).1 h
    · exact (htl y hy).2 h

lemma causes_insert {G : Graph} {e : Edge} (hG : Inv I G) (hs : ValidStep I G e)
    {a b : Res} (h : Causes (insert e G) a b) : Causes G a b ∨ b ∈ e.tail := by
  induction h with
  | single h =>
    obtain ⟨x, hx, h1, h2⟩ := h
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Or.inr h2
    · exact Or.inl (.single ⟨x, hx, h1, h2⟩)
  | tail _ hst ih =>
    rcases ih with ih | ih
    · obtain ⟨x, hx, h1, h2⟩ := hst
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact Or.inr h2
      · exact Or.inl (.tail ih ⟨x, hx, h1, h2⟩)
    · exact absurd hst (no_step_from_fresh hG hs ih)

/-- Causality is irreflexive on reachable graphs. -/
theorem Reachable.acyclic {G : Graph} (hR : Reachable I G) : ∀ a, ¬ Causes G a a := by
  induction hR with
  | empty =>
    intro a h
    obtain ⟨c, x, hx, -⟩ := h.exists_step1
    simp at hx
  | @step G e hG hs ih =>
    intro a h
    rcases causes_insert hG.inv hs h with h' | ha
    · exact ih a h'
    · obtain ⟨c, hst, -⟩ := Relation.TransGen.head'_iff.1 h
      exact no_step_from_fresh hG.inv hs ha hst

/-! ## Undoing an upward-closed set of edges, leaves first -/

/-- `a` feeds `b`, both in `H`. -/
def FeedsIn (H : Graph) (a b : Edge) : Prop := a ∈ H ∧ b ∈ H ∧ Feeds a b

lemma feedsIn_causes {H : Graph} {x y : Edge} (h : Relation.TransGen (FeedsIn H) x y) :
    ∀ s ∈ x.head, ∀ t ∈ y.tail, Causes H s t := by
  induction h with
  | single h =>
    obtain ⟨hx, hy, a, ha, hay⟩ := h
    intro s hs t ht
    exact .tail (.single ⟨_, hx, hs, ha⟩) ⟨_, hy, hay, ht⟩
  | tail _ h ih =>
    obtain ⟨-, hy, a, ha, hay⟩ := h
    intro s hs t ht
    exact .tail (ih s hs a ha) ⟨_, hy, hay, ht⟩

lemma feedsIn_irrefl {H : Graph} (hac : ∀ a, ¬ Causes H a a) {x : Edge}
    (h : Relation.TransGen (FeedsIn H) x x) : False := by
  obtain ⟨y, ⟨hx, hy, a, ha, hay⟩, hr⟩ := Relation.TransGen.head'_iff.1 h
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 hr with rfl | hr
  · exact hac a (.single ⟨_, hx, hay, ha⟩)
  · exact hac a (feedsIn_causes hr a hay a ha)

open Classical in
lemma exists_leaf {H L : Graph} (hac : ∀ a, ¬ Causes H a a) (hL : L.Nonempty) (hLH : L ⊆ H)
    (hup : ∀ x ∈ L, ∀ q ∈ H, Feeds x q → q ∈ L) : ∃ x ∈ L, ∀ q ∈ H, ¬ Feeds x q := by
  obtain ⟨x, hxL, hmin⟩ := L.exists_min_image
    (fun x => (H.filter fun y => Relation.TransGen (FeedsIn H) x y).card) hL
  refine ⟨x, hxL, fun q hq hf => ?_⟩
  have hqL := hup x hxL q hq hf
  have hlt : (H.filter fun y => Relation.TransGen (FeedsIn H) q y).card <
      (H.filter fun y => Relation.TransGen (FeedsIn H) x y).card := by
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset ?_).2 ⟨q, ?_, ?_⟩
    · intro y hy
      simp only [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, .head ⟨hLH hxL, hq, hf⟩ hy.2⟩
    · simp only [Finset.mem_filter]
      exact ⟨hq, .single ⟨hLH hxL, hq, hf⟩⟩
    · simp only [Finset.mem_filter, not_and]
      exact fun _ h => feedsIn_irrefl hac h
  exact absurd (hmin q hqL) (not_le.2 hlt)

/-- If `H \ T` is closed upward, contains no failure and only reads alive
locations, ordinary steps remove it, leaves first. -/
lemma peel {T : Graph} : ∀ (k : ℕ) (H : Graph), (H \ T).card = k → T ⊆ H →
    (∀ a, ¬ Causes H a a) →
    (∀ x ∈ H \ T, ∀ q ∈ H, Feeds x q → q ∈ H \ T) →
    (∀ x ∈ H \ T, ¬ IsKill x ∧ ReadLocsAlive I H x) →
    Relation.ReflTransGen (NCBwd I) H T := by
  intro k
  induction k with
  | zero =>
    intro H hk hTH _ _ _
    have h0 : H \ T = ∅ := Finset.card_eq_zero.1 hk
    have : H = T := le_antisymm (Finset.sdiff_eq_empty_iff_subset.1 h0) hTH
    subst this
    exact .refl
  | succ k ih =>
    intro H hk hTH hac hup hx
    have hne : (H \ T).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨x, hxL, hleaf⟩ := exists_leaf hac hne Finset.sdiff_subset hup
    have hxH := (Finset.mem_sdiff.1 hxL).1
    have hxT := (Finset.mem_sdiff.1 hxL).2
    have hcan : CanUndo I H x := by
      refine ⟨hxH, (hx x hxL).2, fun a ha b hc => ?_⟩
      obtain ⟨c, q, hq, haq, -⟩ := hc.exists_step1
      exact hleaf q hq ⟨a, ha, haq⟩
    refine .head (NCBwd.undoStep hcan (hx x hxL).1) (ih _ ?_ ?_ ?_ ?_ ?_)
    · rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem hxL, hk]
      simp
    · intro y hy
      exact Finset.mem_erase.2 ⟨fun h => hxT (h ▸ hy), hTH hy⟩
    · intro a h
      exact hac a (Causes.mono (Finset.erase_subset _ _) h)
    · intro y hy q hq hf
      rw [Finset.erase_sdiff_comm] at hy ⊢
      have hy' := Finset.mem_of_mem_erase hy
      have hq' := Finset.mem_of_mem_erase hq
      exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hq).1, hup y hy' q hq' hf⟩
    · intro y hy
      rw [Finset.erase_sdiff_comm] at hy
      have hy' := Finset.mem_of_mem_erase hy
      obtain ⟨hk, hra⟩ := hx y hy'
      refine ⟨hk, fun n l hn hl hnt => ?_⟩
      obtain ⟨-, hprod, hkill⟩ := hra n l hn hl hnt
      refine ⟨hl, ?_, fun h => hkill (Killed.mono (Finset.erase_subset _ _) h)⟩
      rcases hprod with h | ⟨p, hp, hpt⟩
      · exact Or.inl h
      · refine Or.inr ⟨p, Finset.mem_erase.2 ⟨?_, hp⟩, hpt⟩
        rintro rfl
        exact hleaf y (Finset.mem_sdiff.1 hy').1 ⟨_, hpt, hn⟩

/-! ## The repaired filter `ξ⁺` -/

/-- `ξ⁺` keeps failure records and edges touching an alive location. -/
def XiPlusKeep (G : Graph) (e : Edge) : Prop :=
  IsKill e ∨ ∃ n l, 0 < l ∧ Res.loc n l ∈ e.head ∪ e.tail ∧ ¬ Killed G n l

open Classical in
noncomputable def XiPlus (G : Graph) : Graph := G.filter (XiPlusKeep G)

lemma mem_XiPlus {G : Graph} {e : Edge} : e ∈ XiPlus G ↔ e ∈ G ∧ XiPlusKeep G e := by
  classical
  simp [XiPlus]

lemma XiPlus_subset {G : Graph} : XiPlus G ⊆ G := fun _ h => (mem_XiPlus.1 h).1

lemma xiPlus_killed {G : Graph} {n : ℕ} {l : ℤ} : Killed (XiPlus G) n l ↔ Killed G n l := by
  constructor
  · exact Killed.mono XiPlus_subset
  · rintro ⟨hl, k, hk, h1, h2⟩
    exact ⟨hl, k, mem_XiPlus.2 ⟨hk, Or.inl ⟨n, l, hl, h1, h2⟩⟩, h1, h2⟩

lemma readLocsAlive_xiPlus {G : Graph} {e : Edge} (h : ReadLocsAlive I G e) :
    ReadLocsAlive I (XiPlus G) e := by
  intro n l hn hl hnt
  obtain ⟨-, hprod, hk⟩ := h n l hn hl hnt
  refine ⟨hl, ?_, fun h => hk (xiPlus_killed.1 h)⟩
  rcases hprod with h | ⟨p, hp, hpt⟩
  · exact Or.inl h
  · exact Or.inr ⟨p, mem_XiPlus.2 ⟨hp, Or.inr ⟨n, l, hl, Finset.mem_union_right _ hpt, hk⟩⟩, hpt⟩

lemma killed_erase {G : Graph} {e : Edge} (he : ¬ IsKill e) {n : ℕ} {l : ℤ} :
    Killed (G.erase e) n l ↔ Killed G n l := by
  constructor
  · exact Killed.mono (Finset.erase_subset _ _)
  · rintro ⟨hl, k, hk, h1, h2⟩
    refine ⟨hl, k, Finset.mem_erase.2 ⟨?_, hk⟩, h1, h2⟩
    rintro rfl
    exact he ⟨n, l, hl, h1, h2⟩

lemma xiPlus_erase {G : Graph} {e : Edge} (he : ¬ IsKill e) :
    XiPlus (G.erase e) = (XiPlus G).erase e := by
  ext x
  simp only [mem_XiPlus, Finset.mem_erase, XiPlusKeep, killed_erase he]
  tauto

lemma xiPlus_undoStep {G : Graph} {e : Edge} (hu : CanUndo I G e) (hk : ¬ IsKill e) :
    Relation.ReflTransGen (NCBwd I) (XiPlus G) (XiPlus (G.erase e)) := by
  rw [xiPlus_erase hk]
  by_cases he : e ∈ XiPlus G
  · exact .single (NCBwd.undoStep ⟨he, readLocsAlive_xiPlus hu.2.1,
      fun a ha b hc => hu.2.2 a ha b (Causes.mono XiPlus_subset hc)⟩ hk)
  · exact (Finset.erase_eq_self.2 he).symm ▸ .refl

/-- `𝒞` is closed under consequences in any subgraph of a reachable graph. -/
lemma Cons.closed' {G H : Graph} (hG : Inv I G) (hHG : H ⊆ G) {e q : Edge} (he : e ∈ Cons H)
    (hq : q ∈ H) {a : Res} (ha : a ∈ e.tail) (haq : a ∈ q.head) : q ∈ Cons H := by
  rw [mem_Cons] at he ⊢
  obtain ⟨heH, n, l, hk, a₀, ha₀, hc⟩ := he
  refine ⟨hq, n, l, hk, ?_⟩
  obtain ⟨b, hb⟩ := hG.nonempty q (hHG hq)
  refine ⟨b, hb, ?_⟩
  have hca : Causes H (Res.loc n l) a := by
    obtain ⟨y, hxy, e', he', hy', ha₀'⟩ := Relation.TransGen.tail'_iff.1 hc
    obtain rfl := hG.unique e' (hHG he') e (hHG heH) a₀ ha₀' ha₀
    exact Relation.TransGen.tail' hxy ⟨e', heH, hy', ha⟩
  exact Relation.TransGen.tail hca ⟨q, hq, haq, hb⟩

lemma mem_Cons_of_read {H : Graph} {x : Edge} (hx : x ∈ H) (hne : x.tail.Nonempty) {n : ℕ}
    {l : ℤ} (hk : Killed H n l) (hn : Res.loc n l ∈ x.head) : x ∈ Cons H := by
  obtain ⟨b, hb⟩ := hne
  exact mem_Cons.2 ⟨hx, n, l, hk, b, hb, .single ⟨x, hx, hn, hb⟩⟩

lemma Cons_mono {G H : Graph} (h : H ⊆ G) : Cons H ⊆ Cons G := by
  intro x hx
  obtain ⟨hxH, n, l, hk, a, ha, hc⟩ := mem_Cons.1 hx
  exact mem_Cons.2 ⟨h hxH, n, l, Killed.mono h hk, a, ha, Causes.mono h hc⟩

/-- In the concrete calculus, an edge that writes a live location and is not a
failure is a creation: it reads the live location of its parent. -/
lemma pos_head_of_pos_tail {G : Graph} {e : Edge} (hsh : Shape I G e) (hnk : ¬ IsKill e)
    {n : ℕ} {l : ℤ} (ht : Res.loc n l ∈ e.tail) (_hl : 0 < l) :
    ∃ n' l', 0 < l' ∧ Res.loc n' l' ∈ e.head := by
  cases hsh with
  | onLoc _ _ hT => simpa [Res.isKey] using hT _ ht
  | spawnS _ => simp at ht
  | spawnF => simp at ht
  | @kill κ κ' n₀ l₀ h => exact absurd ⟨n₀, l₀, h, by simp, by simp⟩ hnk
  | @create κ κ' n₀ m₀ l₀ g₀ h _ _ _ => exact ⟨n₀, l₀, h, by simp⟩

/-- `undo-failures` commutes with `ξ⁺`. -/
theorem xiPlus_undoFailures {G : Graph} (hC : CReachable I G) :
    Relation.ReflTransGen (NCBwd I) (XiPlus G) (XiPlus (G \ Cons G)) := by
  have hR := hC.reachable
  have hI := hR.inv
  have hFG : XiPlus G ⊆ G := XiPlus_subset
  have hcons : ∀ {x}, x ∈ G → IsKill x → x ∈ Cons G := fun hx ⟨n, l, hl, h1, h2⟩ =>
    Cons.kill_mem hx hl h1 h2
  have hconsF : ∀ {x}, x ∈ XiPlus G → IsKill x → x ∈ Cons (XiPlus G) :=
    fun hx ⟨n, l, hl, h1, h2⟩ => Cons.kill_mem hx hl h1 h2
  -- the target
  have hT : ∀ {e}, e ∈ XiPlus (G \ Cons G) → e ∈ G ∧ e ∉ Cons G ∧ XiPlusKeep G e := by
    intro e he
    obtain ⟨he, hkeep⟩ := mem_XiPlus.1 he
    obtain ⟨heG, heC⟩ := Finset.mem_sdiff.1 he
    refine ⟨heG, heC, ?_⟩
    rcases hkeep with hk | ⟨n, l, hl, hnl, -⟩
    · exact absurd (hcons heG hk) heC
    have hnk : ¬ IsKill e := fun hk => heC (hcons heG hk)
    -- a live location in the head
    obtain ⟨n', l', hl', hh⟩ : ∃ n' l', 0 < l' ∧ Res.loc n' l' ∈ e.head := by
      rcases Finset.mem_union.1 hnl with h | h
      · exact ⟨n, l, hl, h⟩
      · exact pos_head_of_pos_tail (hC.shapes e heG) hnk h hl
    refine Or.inr ⟨n', l', hl', Finset.mem_union_left _ hh, fun hk => heC ?_⟩
    exact mem_Cons_of_read heG (hI.nonempty e heG) hk hh
  refine .head NCBwd.undoFailures (peel _ _ rfl ?_ ?_ ?_ ?_)
  · -- the target is reached
    intro e he
    obtain ⟨heG, heC, hkeep⟩ := hT he
    exact Finset.mem_sdiff.2 ⟨mem_XiPlus.2 ⟨heG, hkeep⟩, fun h => heC (Cons_mono hFG h)⟩
  · intro a h
    exact hR.acyclic a (Causes.mono (Finset.sdiff_subset.trans hFG) h)
  · -- what is left is a consequence of a failure in `Ψ`, and so is what it feeds
    intro x hx q hq hf
    obtain ⟨hxH, hxT⟩ := Finset.mem_sdiff.1 hx
    obtain ⟨hxF, hxC⟩ := Finset.mem_sdiff.1 hxH
    obtain ⟨hxG, hkeep⟩ := mem_XiPlus.1 hxF
    have hxCG : x ∈ Cons G := by
      by_contra hxCG
      refine hxT (mem_XiPlus.2 ⟨Finset.mem_sdiff.2 ⟨hxG, hxCG⟩, ?_⟩)
      rcases hkeep with hk | ⟨n, l, hl, hnl, hnk⟩
      · exact absurd (hcons hxG hk) hxCG
      · exact Or.inr ⟨n, l, hl, hnl, fun h => hnk (Killed.mono Finset.sdiff_subset h)⟩
    obtain ⟨a, ha, haq⟩ := hf
    have hqG := hFG (Finset.mem_sdiff.1 hq).1
    have hqC := Cons.closed hI hxCG hqG ha haq
    exact Finset.mem_sdiff.2 ⟨hq, fun h => (hT h).2.1 hqC⟩
  · intro x hx
    obtain ⟨hxH, -⟩ := Finset.mem_sdiff.1 hx
    obtain ⟨hxF, hxC⟩ := Finset.mem_sdiff.1 hxH
    have hxG := hFG hxF
    refine ⟨fun hk => hxC (hconsF hxF hk), fun n l hn hl hnt => ?_⟩
    have hnk : ¬ Killed G n l := fun hk =>
      hxC (mem_Cons_of_read hxF (hI.nonempty x hxG) (xiPlus_killed.2 hk) hn)
    refine ⟨hl, ?_, fun hk => hnk (Killed.mono (Finset.sdiff_subset.trans hFG) hk)⟩
    rcases hI.heads x hxG _ hn with h | ⟨p, hp, hpt⟩
    · exact Or.inl h
    · have hpF : p ∈ XiPlus G :=
        mem_XiPlus.2 ⟨hp, Or.inr ⟨n, l, hl, Finset.mem_union_right _ hpt, hnk⟩⟩
      refine Or.inr ⟨p, Finset.mem_sdiff.2 ⟨hpF, fun hpC => hxC ?_⟩, hpt⟩
      exact Cons.closed' hI hFG hpC hxF hpt hn

/-- **Lemma 5.4.1, repaired.** With failure records kept, the filter commutes with
the non-cooperative semantics: `Ψ ↜nc Ψ'` implies `ξ⁺(Ψ) ↜nc* ξ⁺(Ψ')`. -/
theorem xiPlus_square {G G' : Graph} (hC : CReachable I G) (h : NCBwd I G G') :
    Relation.ReflTransGen (NCBwd I) (XiPlus G) (XiPlus G') := by
  cases h with
  | undoStep hu hk => exact xiPlus_undoStep hu hk
  | undoFailures => exact xiPlus_undoFailures hC

end RevHoles
