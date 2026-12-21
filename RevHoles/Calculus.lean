import RevHoles.CalculusSyntax
import RevHoles.Unified

/-!
# Every sDπFR step is a step of `Run`

`sreach_run`: every causal graph built by the forward semantics of sDπFR
(`SReach`, from a well-formed initial system) is a `Run`. So every theorem
proved for runs (soundness up to garbage, progress, the view squares) holds for
the graphs of the calculus.

The proof is an invariant (`SInv`) of reachable systems:

* the graph is a run;
* keys in the configuration are distinct, and include every key of the graph;
* each item agrees with the edge that produced its key: the `0` left by a kill,
  the empty message left by a failed spawn, and the location of a process;
* `Σ(Ψ)` is a function, it coincides with the decidable `Cur`, and every
  incarnation of a location that exists has incRank at most that of the current
  one (so kills and creations write fresh incarnations).
-/

namespace RevHoles

/-! ## Ranks of incarnations: `0 < 1 < −1 < 2 < −2 < …` -/

/-- Incarnations in the order in which a location goes through them. -/
def incRank (v : ℤ) : ℤ := if 0 < v then 2 * v - 1 else -2 * v

lemma rank_kill {l : ℤ} (hl : 0 < l) : incRank l < incRank (-l) := by
  unfold incRank; split_ifs <;> omega

lemma rank_create {g : ℤ} (hg : 0 ≤ g) : incRank (-g) < incRank (g + 1) := by
  unfold incRank; split_ifs <;> omega

/-! ## Facts about the reduction rules -/

section Rules

variable {net : ℕ → ℤ → Prop} {fr : ℕ → Prop} {Ls : List Item} {R W : Finset Res} {L' : List Item}

lemma LStep.R_net (h : LStep net fr Ls R W L') : ∀ r ∈ R, ∃ n v, r = .loc n v ∧ net n v := by
  cases h <;> simp_all

lemma LStep.W_cases (h : LStep net fr Ls R W L') :
    W = ∅ ∨ ∃ n c w, W = {.loc n w} ∧ Res.loc n c ∈ R ∧ net n c ∧ incRank c < incRank w := by
  cases h with
  | kill hn hl => exact Or.inr ⟨_, _, _, rfl, by simp, hn, rank_kill hl⟩
  | createS _ _ hm hg => exact Or.inr ⟨_, _, _, rfl, by simp, hm, rank_create hg⟩
  | _ => exact Or.inl rfl

lemma LStep.neg (h : LStep net fr Ls R W L') :
    (∃ n i, i < 0 ∧ Res.loc n i ∈ W) → ∃ n l, L' = [.proc .nil n l] := by
  cases h with
  | kill => exact fun _ => ⟨_, _, rfl⟩
  | createS _ _ _ hg =>
    rintro ⟨n, i, hi, h⟩
    simp only [Finset.mem_singleton, Res.loc.injEq] at h
    omega
  | _ => simp

lemma LStep.free (h : LStep net fr Ls R W L') : R = ∅ → W = ∅ ∧ L' = [.emsg] := by
  cases h <;> simp

lemma LStep.out (h : LStep net fr Ls R W L') :
    ∀ P n l, Item.proc P n l ∈ L' → ¬ (∃ n i, i < 0 ∧ Res.loc n i ∈ W) →
      Res.loc n l ∈ W ∨ (Res.loc n l ∈ R ∧ W = ∅) := by
  cases h <;> simp_all <;> rintro P n l (⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩) <;> exact ⟨rfl, rfl⟩

lemma LStep.inputs (h : LStep net fr Ls R W L') :
    ∀ it ∈ Ls, it ≠ .emsg ∧ ∀ n l, it ≠ .proc .nil n l := by
  cases h <;> simp

lemma LStep.ne_nil (h : LStep net fr Ls R W L') : L' ≠ [] := by
  cases h <;> simp

end Rules

/-! ## Membership in the added edge -/

lemma mem_keysF {L : List (ℕ × Item)} {r : Res} : r ∈ keysF L ↔ ∃ p ∈ L, r = .key p.1 := by
  simp [keysF, eq_comm]

lemma mem_mkEdge_head {L : List (ℕ × Item)} {R W : Finset Res} {ks : List ℕ} {r : Res} :
    r ∈ (mkEdge L R ks W).head ↔ r ∈ keysF L ∨ r ∈ R := by
  simp [mkEdge]

lemma mem_mkEdge_tail {L : List (ℕ × Item)} {R W : Finset Res} {ks : List ℕ} {r : Res} :
    r ∈ (mkEdge L R ks W).tail ↔ (∃ κ ∈ ks, r = .key κ) ∨ r ∈ W := by
  simp [mkEdge, eq_comm]

/-! ## Causality after adding a leaf -/

lemma causes_insert_leaf {G : Graph} {e : Edge} (hleaf : ∀ r ∈ e.tail, ∀ d ∈ G, r ∉ d.head)
    (hself : ∀ r ∈ e.tail, r ∉ e.head) {a b : Res} (h : Causes (insert e G) a b) :
    Causes G a b ∨ b ∈ e.tail := by
  induction h with
  | single h =>
    obtain ⟨d, hd, h1, h2⟩ := h
    rcases Finset.mem_insert.1 hd with rfl | hd
    · exact Or.inr h2
    · exact Or.inl (.single ⟨d, hd, h1, h2⟩)
  | tail _ h ih =>
    obtain ⟨d, hd, h1, h2⟩ := h
    rcases ih with ih | ih
    · rcases Finset.mem_insert.1 hd with rfl | hd
      · exact Or.inr h2
      · exact Or.inl (.tail ih ⟨d, hd, h1, h2⟩)
    · rcases Finset.mem_insert.1 hd with rfl | hd
      · exact absurd h1 (hself _ ih)
      · exact absurd h1 (hleaf _ ih d hd)

lemma locName_eq {r : Res} {n : ℕ} : r.locName = some n ↔ ∃ i, r = .loc n i := by
  cases r <;> simp [Res.locName]

/-! ## The network after a step -/

section Net

variable {net₀ : ℕ → ℤ} {G : Graph} {e : Edge} {n : ℕ}

lemma netIs_other (hleaf : ∀ r ∈ e.tail, ∀ d ∈ G, r ∉ d.head)
    (hself : ∀ r ∈ e.tail, r ∉ e.head) (hn : ∀ i, Res.loc n i ∉ e.tail) {v : ℤ} :
    NetIs net₀ (insert e G) n v ↔ NetIs net₀ G n v := by
  constructor
  · rintro (⟨d, hd, hvd, hnc⟩ | ⟨hno, h0⟩)
    · rcases Finset.mem_insert.1 hd with rfl | hd
      · exact absurd hvd (hn v)
      · exact Or.inl ⟨d, hd, hvd, fun v' h => hnc v' (h.mono (Finset.subset_insert _ _))⟩
    · exact Or.inr ⟨fun d hd => hno d (Finset.mem_insert_of_mem hd), h0⟩
  · rintro (⟨d, hd, hvd, hnc⟩ | ⟨hno, h0⟩)
    · refine Or.inl ⟨d, Finset.mem_insert_of_mem hd, hvd, fun v' h => ?_⟩
      rcases causes_insert_leaf hleaf hself h with h | h
      · exact hnc v' h
      · exact hn v' h
    · refine Or.inr ⟨fun d hd => ?_, h0⟩
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact hn
      · exact hno d hd

lemma netIs_written (hleaf : ∀ r ∈ e.tail, ∀ d ∈ G, r ∉ d.head)
    (hself : ∀ r ∈ e.tail, r ∉ e.head) {c w : ℤ} (hw : Res.loc n w ∈ e.tail)
    (honly : ∀ i, Res.loc n i ∈ e.tail → i = w) (hc : Res.loc n c ∈ e.head)
    (hcG : NetIs net₀ G n c) (huniq : ∀ v, NetIs net₀ G n v → v = c) {v : ℤ} :
    NetIs net₀ (insert e G) n v ↔ v = w := by
  constructor
  · rintro (⟨d, hd, hvd, hnc⟩ | ⟨hno, _⟩)
    · rcases Finset.mem_insert.1 hd with rfl | hd
      · exact honly v hvd
      · have hv : NetIs net₀ G n v :=
          Or.inl ⟨d, hd, hvd, fun v' h => hnc v' (h.mono (Finset.subset_insert _ _))⟩
        have := huniq v hv
        subst this
        exact absurd (.single ⟨e, Finset.mem_insert_self _ _, hc, hw⟩) (hnc w)
    · exact absurd hw (hno e (Finset.mem_insert_self _ _) w)
  · rintro rfl
    refine Or.inl ⟨e, Finset.mem_insert_self _ _, hw, fun v' h => ?_⟩
    obtain ⟨_, d, hd, h1, _⟩ := h.exists_step1
    rcases Finset.mem_insert.1 hd with rfl | hd
    · exact hself _ hw h1
    · exact hleaf _ hw d hd h1

lemma cur_other (hn : ∀ i, Res.loc n i ∉ e.tail) {v : ℤ} :
    Cur net₀ (insert e G) n v ↔ Cur net₀ G n v := by
  have hn' : ∀ r ∈ e.tail, r.locName ≠ some n := fun r hr h => by
    obtain ⟨i, rfl⟩ := locName_eq.1 h
    exact hn i hr
  constructor
  · rintro (⟨d, hd, hvd, hsup⟩ | ⟨hno, h0⟩)
    · rcases Finset.mem_insert.1 hd with rfl | hd
      · exact absurd hvd (hn v)
      · exact Or.inl ⟨d, hd, hvd, fun d' hd' => hsup d' (Finset.mem_insert_of_mem hd')⟩
    · exact Or.inr ⟨fun d hd => hno d (Finset.mem_insert_of_mem hd), h0⟩
  · rintro (⟨d, hd, hvd, hsup⟩ | ⟨hno, h0⟩)
    · refine Or.inl ⟨d, Finset.mem_insert_of_mem hd, hvd, fun d' hd' => ?_⟩
      rcases Finset.mem_insert.1 hd' with rfl | hd'
      · exact fun _ => hn'
      · exact hsup d' hd'
    · refine Or.inr ⟨fun d hd => ?_, h0⟩
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact hn'
      · exact hno d hd

lemma cur_written {c w : ℤ} (hw : Res.loc n w ∈ e.tail)
    (honly : ∀ i, Res.loc n i ∈ e.tail → i = w) (hc : Res.loc n c ∈ e.head)
    (hfresh : ∀ d ∈ G, Res.loc n w ∉ d.head) (hself : Res.loc n w ∉ e.head)
    (huniq : ∀ v, Cur net₀ G n v → v = c) {v : ℤ} :
    Cur net₀ (insert e G) n v ↔ v = w := by
  constructor
  · rintro (⟨d, hd, hvd, hsup⟩ | ⟨hno, _⟩)
    · rcases Finset.mem_insert.1 hd with rfl | hd
      · exact honly v hvd
      · have := huniq v (Or.inl ⟨d, hd, hvd, fun d' hd' => hsup d' (Finset.mem_insert_of_mem hd')⟩)
        subst this
        exact absurd (by simp [Res.locName]) (hsup e (Finset.mem_insert_self _ _) hc _ hw)
    · exact absurd (by simp [Res.locName]) (hno e (Finset.mem_insert_self _ _) _ hw)
  · rintro rfl
    refine Or.inl ⟨e, Finset.mem_insert_self _ _, hw, fun d hd hwd => ?_⟩
    rcases Finset.mem_insert.1 hd with rfl | hd
    · exact absurd hwd hself
    · exact absurd hwd (hfresh d hd)

end Net

/-! ## The invariant -/

section Inv

variable {net₀ : ℕ → ℤ} {K : List ℕ}

/-- The item `p` agrees with the graph: it is an initial item, or it agrees with
the edge that produced its key. -/
def Agree (net₀ : ℕ → ℤ) (K : List ℕ) (G : Graph) (p : ℕ × Item) : Prop :=
  (Res.key p.1 ∈ Init net₀ K ∧ (∀ e ∈ G, Res.key p.1 ∉ e.tail) ∧ InitItem net₀ p.2) ∨
    (∃ e ∈ G, Res.key p.1 ∈ e.tail ∧ (NegTail e → ∃ n l, p.2 = .proc .nil n l) ∧
      (LocFree e → p.2 = .emsg) ∧
      ∀ P n l, p.2 = .proc P n l → ¬ NegTail e → LocOf G (.key p.1) n l)

/-- Invariant of systems reachable in sDπFR. -/
structure SInv (net₀ : ℕ → ℤ) (K : List ℕ) (S : Sys) : Prop where
  run : Run (Init net₀ K) S.G
  nodup : (S.N.map Prod.fst).Nodup
  initK : ∀ κ ∈ K, κ ∈ S.N.map Prod.fst
  prodK : ∀ e ∈ S.G, ∀ κ, Res.key κ ∈ e.tail → κ ∈ S.N.map Prod.fst
  agree : ∀ p ∈ S.N, Agree net₀ K S.G p
  uniq : ∀ n v v', NetIs net₀ S.G n v → NetIs net₀ S.G n v' → v = v'
  cur : ∀ n v, NetIs net₀ S.G n v ↔ Cur net₀ S.G n v
  rank : ∀ n c v, NetIs net₀ S.G n c →
    (Res.loc n v ∈ Init net₀ K ∨ Produced S.G (.loc n v)) → incRank v ≤ incRank c

lemma netIs_exists {G : Graph} {n : ℕ} {v : ℤ} (h : NetIs net₀ G n v) :
    Res.loc n v ∈ Init net₀ K ∨ Produced G (.loc n v) := by
  rcases h with ⟨e, he, hv, _⟩ | ⟨_, h0⟩
  · exact Or.inr ⟨e, he, hv⟩
  · exact Or.inl h0

lemma netIs_alive {G : Graph} {n : ℕ} {l : ℤ} (h : NetIs net₀ G n l) (hl : 0 < l) :
    Alive (Init net₀ K) G n l := by
  refine ⟨hl, netIs_exists h, ?_⟩
  rintro ⟨_, k, hk, h1, h2⟩
  rcases h with ⟨_, _, _, hnc⟩ | ⟨hno, _⟩
  · exact hnc (-l) (.single ⟨k, hk, h1, h2⟩)
  · exact hno k hk (-l) h2

theorem SInv.init {N₀ : List (ℕ × Item)} (h0 : InitOK net₀ N₀) :
    SInv net₀ (N₀.map Prod.fst) ⟨∅, N₀⟩ := by
  have hnet : ∀ n v, NetIs net₀ ∅ n v ↔ net₀ n = v := fun n v => by simp [NetIs]
  refine ⟨.empty, h0.1, fun κ h => h, by simp, fun p hp => ?_, ?_, ?_, ?_⟩
  · refine Or.inl ⟨?_, by simp, h0.2 p hp⟩
    show p.1 ∈ N₀.map Prod.fst
    exact List.mem_map_of_mem hp
  · intro n v v' h h'
    rw [hnet] at h h'
    rw [← h, ← h']
  · intro n v
    rw [hnet]
    simp [Cur]
  · intro n c v hc hv
    rw [hnet] at hc
    rcases hv with hv | ⟨_, he, _⟩
    · have hv : net₀ n = v := hv
      rw [← hv, hc]
    · simp at he

end Inv

/-! ## Shapes -/

section Shapes

variable {net₀ : ℕ → ℤ} {K : List ℕ}

lemma map_snd_eq_one {L : List (ℕ × Item)} {a : Item} (h : L.map Prod.snd = [a]) :
    ∃ κ, L = [(κ, a)] := by
  rcases L with _ | ⟨⟨κ, b⟩, _ | _⟩ <;> simp_all

lemma length_eq_one {ks : List ℕ} {L' : List Item} {a : Item} (hL : L' = [a])
    (h : ks.length = L'.length) : ∃ κ, ks = [κ] := by
  subst hL
  rcases ks with _ | ⟨κ, _ | _⟩ <;> simp_all

lemma shape_onLoc {I : Set Res} {G : Graph} {L : List (ℕ × Item)} {ks : List ℕ}
    {n : ℕ} {l : ℤ} (hl : 0 < l) :
    Shape I G (mkEdge L {.loc n l} ks ∅) := by
  have : mkEdge L {.loc n l} ks ∅ = ⟨insert (.loc n l) (keysF L), (ks.map Res.key).toFinset⟩ := by
    simp only [mkEdge, Finset.union_empty, Finset.union_comm (keysF L), ← Finset.insert_eq]
  rw [this]
  refine Shape.onLoc hl (fun r hr => ?_) (fun r hr => ?_)
  · obtain ⟨p, _, rfl⟩ := mem_keysF.1 hr; rfl
  · simp only [List.mem_toFinset, List.mem_map] at hr
    obtain ⟨κ, _, rfl⟩ := hr; rfl

lemma SInv.shape {G : Graph} {N L : List (ℕ × Item)} {R W : Finset Res} {L' : List Item}
    {ks : List ℕ} (hS : SInv net₀ K ⟨G, N⟩) (hsub : L.Subperm N)
    (hl : LStep (NetIs net₀ G) (FreshName net₀ G N) (L.map Prod.snd) R W L') (hlen : ks.length = L'.length) :
    Shape (Init net₀ K) G (mkEdge L R ks W) := by
  generalize hLs : L.map Prod.snd = Ls at hl
  cases hl with
  | msg _ hl _ => exact shape_onLoc hl
  | bang _ hl => exact shape_onLoc hl
  | new _ hl _ => exact shape_onLoc hl
  | fork _ hl => exact shape_onLoc hl
  | spawnC _ hl => exact shape_onLoc hl
  | createF _ hl => exact shape_onLoc hl
  | spawnF =>
    rename_i m P
    obtain ⟨κ, rfl⟩ := map_snd_eq_one hLs
    obtain ⟨κ', rfl⟩ := length_eq_one rfl hlen
    have : mkEdge [(κ, Item.smsg m P)] ∅ [κ'] ∅ = ⟨{.key κ}, {.key κ'}⟩ := by
      simp [mkEdge, keysF]
    rw [this]; exact .spawnF
  | spawnS hm hg =>
    rename_i m P g
    obtain ⟨κ, rfl⟩ := map_snd_eq_one hLs
    obtain ⟨κ', rfl⟩ := length_eq_one rfl hlen
    have : mkEdge [(κ, Item.smsg m P)] {.loc m g} [κ'] ∅ =
        ⟨{.key κ, .loc m g}, {.key κ'}⟩ := by
      simp only [mkEdge, Edge.mk.injEq]; constructor <;> ext r <;> simp [keysF]
    rw [this]; exact .spawnS hg
  | kill hn hl =>
    rename_i n l
    obtain ⟨κ, rfl⟩ := map_snd_eq_one hLs
    obtain ⟨κ', rfl⟩ := length_eq_one rfl hlen
    have : mkEdge [(κ, Item.proc .kill n l)] {.loc n l} [κ'] {.loc n (-l)} =
        ⟨{.key κ, .loc n l}, {.key κ', .loc n (-l)}⟩ := by
      simp only [mkEdge, Edge.mk.injEq]; constructor <;> ext r <;> simp [keysF]
    rw [this]; exact .kill hl
  | createS hn hl hm hg =>
    rename_i m n P l g
    obtain ⟨κ, rfl⟩ := map_snd_eq_one hLs
    obtain ⟨κ', rfl⟩ := length_eq_one rfl hlen
    have : mkEdge [(κ, Item.proc (.create m P) n l)] {.loc n l, .loc m (-g)} [κ']
        {.loc m (g + 1)} = ⟨{.key κ, .loc n l, .loc m (-g)}, {.key κ', .loc m (g + 1)}⟩ := by
      simp only [mkEdge, Edge.mk.injEq]; constructor <;> ext r <;> simp [keysF]; tauto
    rw [this]
    have hmn : m ≠ n := by
      rintro rfl
      have := hS.uniq m _ _ hn hm
      omega
    refine .create hl hg hmn ?_
    have hp : (κ, Item.proc (.create m P) n l) ∈ N := hsub.subset (by simp)
    rcases hS.agree _ hp with ⟨hk, _, hi⟩ | ⟨e0, he0, hk0, hneg, _, hloc⟩
    · right
      refine ⟨hk, ?_⟩
      rcases hi with ⟨P', n', h, _⟩ | ⟨_, _, h⟩ | h
      · simp only [Item.proc.injEq] at h
        show net₀ n = l
        rw [h.2.1, h.2.2]
      · simp at h
      · simp at h
    · left
      refine hloc _ _ _ rfl fun hng => ?_
      obtain ⟨_, _, h⟩ := hneg hng
      simp at h

end Shapes

/-! ## One step preserves the invariant -/

section Step

variable {net₀ : ℕ → ℤ} {K : List ℕ}

/-- The edge added by an sDπFR step is a step of `Run`, and the invariant is
preserved. -/
theorem SInv.step {S S' : Sys} (hS : SInv net₀ K S) (hf : SFwd net₀ S S') :
    (∃ e, S'.G = insert e S.G ∧ ValidStep (Init net₀ K) S.G e ∧ Shape (Init net₀ K) S.G e ∧
      ∀ r ∈ e.head, r.isKey → Active S.G r) ∧ SInv net₀ K S' := by
  obtain ⟨hsub, hact, hl, hnd, hlen, hfresh⟩ := hf
  rename_i G N L R W L' ks
  set e := mkEdge L R ks W with he_def
  set I := Init net₀ K
  have hinv := hS.run.reachable.inv
  have hRnet := hl.R_net
  have hRloc : ∀ r ∈ R, ¬ r.isKey := fun r hr => by
    obtain ⟨_, _, rfl, _⟩ := hRnet r hr; simp [Res.isKey]
  have hWloc : ∀ r ∈ W, ∃ n w, r = .loc n w := fun r hr => by
    rcases hl.W_cases with rfl | ⟨n, _, w, rfl, _⟩
    · simp at hr
    · exact ⟨n, w, Finset.mem_singleton.1 hr⟩
  have hks : ∀ κ ∈ ks, Res.key κ ∉ I ∧ ¬ Produced G (.key κ) := fun κ hκ =>
    ⟨fun h => (hfresh κ hκ).1 (hS.initK κ h),
     fun ⟨d, hd, h⟩ => (hfresh κ hκ).1 (hS.prodK d hd κ h)⟩
  -- the head of `e`
  have hhead : ∀ r ∈ e.head, r ∈ I ∨ Produced G r := fun r hr => by
    rcases mem_mkEdge_head.1 hr with hr | hr
    · obtain ⟨p, hp, rfl⟩ := mem_keysF.1 hr
      rcases hS.agree p (hsub.subset hp) with ⟨hk, _⟩ | ⟨d, hd, hk, _⟩
      · exact Or.inl hk
      · exact Or.inr ⟨d, hd, hk⟩
    · obtain ⟨_, _, rfl, hn⟩ := hRnet r hr
      exact netIs_exists hn
  -- the tail of `e`
  have htail : ∀ r ∈ e.tail, r ∉ I ∧ ¬ Produced G r := fun r hr => by
    rcases mem_mkEdge_tail.1 hr with ⟨κ, hκ, rfl⟩ | hr
    · exact hks κ hκ
    · rcases hl.W_cases with rfl | ⟨n, c, w, rfl, _, hc, hlt⟩
      · simp at hr
      · rw [Finset.mem_singleton] at hr
        subst hr
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have := hS.rank n c w hc (Or.inl h); omega
        · have := hS.rank n c w hc (Or.inr h); omega
  have hvalid : ValidStep I G e := by
    refine ⟨?_, hhead, htail, ?_⟩
    · obtain ⟨κ, hκ⟩ := List.exists_mem_of_ne_nil ks (by
        intro h; rw [h] at hlen; exact hl.ne_nil (List.length_eq_zero_iff.1 hlen.symm))
      exact ⟨.key κ, mem_mkEdge_tail.2 (Or.inl ⟨κ, hκ, rfl⟩)⟩
    · intro n l hn hl0 _
      rcases mem_mkEdge_head.1 hn with hn | hn
      · obtain ⟨_, _, h⟩ := mem_keysF.1 hn; simp at h
      · obtain ⟨_, _, h, hnet⟩ := hRnet _ hn
        simp only [Res.loc.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact netIs_alive hnet hl0
  have hactive : ∀ r ∈ e.head, r.isKey → Active G r := fun r hr hk k hkG hrk => by
    rcases mem_mkEdge_head.1 hr with hr | hr
    · obtain ⟨p, hp, rfl⟩ := mem_keysF.1 hr
      have hin := hl.inputs p.2 (List.mem_map_of_mem hp)
      rcases hS.agree p (hsub.subset hp) with ⟨_, hno, _⟩ | ⟨d, hd, hkd, hneg, hfree, _⟩
      · exact absurd hrk (hno k hkG)
      · have := hinv.unique k hkG d hd _ hrk hkd
        subst this
        refine ⟨fun h => ?_, fun h => hin.1 (hfree h)⟩
        obtain ⟨n, l, h⟩ := hneg h
        exact hin.2 n l h
    · exact absurd hk (hRloc r hr)
  have hshape := hS.shape hsub hl hlen
  refine ⟨⟨e, rfl, hvalid, hshape, hactive⟩, ?_⟩
  -- the new invariant
  have hsubG : G ⊆ insert e G := Finset.subset_insert _ _
  have hleaf : ∀ r ∈ e.tail, ∀ d ∈ G, r ∉ d.head := fun r hr d hd h => by
    rcases hinv.heads d hd r h with h' | h'
    · exact (htail r hr).1 h'
    · exact (htail r hr).2 h'
  have hself : ∀ r ∈ e.tail, r ∉ e.head := fun r hr h => by
    rcases hhead r h with h' | h'
    · exact (htail r hr).1 h'
    · exact (htail r hr).2 h'
  have hzip : (ks.zip L').map Prod.fst = ks := List.map_fst_zip (le_of_eq hlen)
  have hkeysN : (N ++ ks.zip L').map Prod.fst = N.map Prod.fst ++ ks := by
    rw [List.map_append, hzip]
  have htailkey : ∀ κ, Res.key κ ∈ e.tail → κ ∈ ks := fun κ h => by
    rcases mem_mkEdge_tail.1 h with ⟨κ', hκ', h⟩ | h
    · simp only [Res.key.injEq] at h; rwa [h]
    · obtain ⟨_, _, h⟩ := hWloc _ h; simp at h
  -- the network, location by location
  have hnet : ∀ n, (∀ v, NetIs net₀ (insert e G) n v ↔ NetIs net₀ G n v) ∧
      (∀ v, Cur net₀ (insert e G) n v ↔ Cur net₀ G n v) ∧
      (∀ v, Produced (insert e G) (.loc n v) ↔ Produced G (.loc n v)) ∨
      ∃ c w, NetIs net₀ G n c ∧ incRank c < incRank w ∧
        (∀ v, NetIs net₀ (insert e G) n v ↔ v = w) ∧
        (∀ v, Cur net₀ (insert e G) n v ↔ v = w) ∧
        (∀ v, Produced (insert e G) (.loc n v) ↔ Produced G (.loc n v) ∨ v = w) := by
    intro n
    have other : (∀ i, Res.loc n i ∉ e.tail) →
        (∀ v, NetIs net₀ (insert e G) n v ↔ NetIs net₀ G n v) ∧
        (∀ v, Cur net₀ (insert e G) n v ↔ Cur net₀ G n v) ∧
        (∀ v, Produced (insert e G) (.loc n v) ↔ Produced G (.loc n v)) := fun hn =>
      ⟨fun v => netIs_other hleaf hself hn, fun v => cur_other hn, fun v => by
        constructor
        · rintro ⟨d, hd, h⟩
          rcases Finset.mem_insert.1 hd with rfl | hd
          · exact absurd h (hn v)
          · exact ⟨d, hd, h⟩
        · exact Produced.mono hsubG⟩
    rcases hl.W_cases with hW | ⟨n0, c, w, hW, hcR, hc, hlt⟩
    · refine Or.inl (other fun i hi => ?_)
      rcases mem_mkEdge_tail.1 hi with ⟨_, _, h⟩ | h
      · simp at h
      · rw [hW] at h; simp at h
    · by_cases hn : n = n0
      · subst hn
        have hw : Res.loc n w ∈ e.tail := mem_mkEdge_tail.2 (Or.inr (by rw [hW]; simp))
        have honly : ∀ i, Res.loc n i ∈ e.tail → i = w := fun i hi => by
          rcases mem_mkEdge_tail.1 hi with ⟨_, _, h⟩ | h
          · simp at h
          · rw [hW] at h; simp at h; exact h
        have hce : Res.loc n c ∈ e.head := mem_mkEdge_head.2 (Or.inr hcR)
        have huN : ∀ v, NetIs net₀ G n v → v = c := fun v h => hS.uniq n v c h hc
        refine Or.inr ⟨c, w, hc, hlt, fun v => netIs_written hleaf hself hw honly hce hc huN,
          fun v => cur_written hw honly hce (fun d hd => hleaf _ hw d hd) (hself _ hw)
            (fun v h => huN v ((hS.cur n v).2 h)), fun v => ?_⟩
        constructor
        · rintro ⟨d, hd, h⟩
          rcases Finset.mem_insert.1 hd with rfl | hd
          · exact Or.inr (honly v h)
          · exact Or.inl ⟨d, hd, h⟩
        · rintro (h | rfl)
          · exact Produced.mono hsubG h
          · exact ⟨e, Finset.mem_insert_self _ _, hw⟩
      · refine Or.inl (other fun i hi => ?_)
        rcases mem_mkEdge_tail.1 hi with ⟨_, _, h⟩ | h
        · simp at h
        · rw [hW] at h; simp at h; exact hn h.1
  refine ⟨.step hS.run hvalid hshape hactive, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ((N ++ ks.zip L').map Prod.fst).Nodup
    rw [hkeysN, List.nodup_append]
    exact ⟨hS.nodup, hnd, fun a ha b hb hab => (hfresh b hb).1 (hab ▸ ha)⟩
  · intro κ hκ
    show κ ∈ (N ++ ks.zip L').map Prod.fst
    rw [hkeysN]; exact List.mem_append_left _ (hS.initK κ hκ)
  · intro d hd κ hκ
    show κ ∈ (N ++ ks.zip L').map Prod.fst
    rw [hkeysN]
    rcases Finset.mem_insert.1 hd with rfl | hd
    · exact List.mem_append_right _ (htailkey κ hκ)
    · exact List.mem_append_left _ (hS.prodK d hd κ hκ)
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · rcases hS.agree p hp with ⟨hk, hno, hi⟩ | ⟨d, hd, hk, hneg, hfree, hloc⟩
      · refine Or.inl ⟨hk, fun d hd h => ?_, hi⟩
        rcases Finset.mem_insert.1 hd with rfl | hd
        · exact (hfresh p.1 (htailkey p.1 h)).1 (List.mem_map_of_mem hp)
        · exact hno d hd h
      · exact Or.inr ⟨d, hsubG hd, hk, hneg, hfree,
          fun P n l h hn => (hloc P n l h hn).mono hsubG⟩
    · obtain ⟨κ', it'⟩ := p
      have hκ' : κ' ∈ ks := (List.of_mem_zip hp).1
      have hit' : it' ∈ L' := (List.of_mem_zip hp).2
      have hneg' : NegTail e → ∃ n i, i < 0 ∧ Res.loc n i ∈ W := fun ⟨n, i, hi, h⟩ => by
        rcases mem_mkEdge_tail.1 h with ⟨_, _, h⟩ | h
        · simp at h
        · exact ⟨n, i, hi, h⟩
      refine Or.inr ⟨e, Finset.mem_insert_self _ _, mem_mkEdge_tail.2 (Or.inl ⟨κ', hκ', rfl⟩),
        fun hn => ?_, fun hfr => ?_, fun P n l h hn => ?_⟩
      · obtain ⟨n, l, hL⟩ := hl.neg (hneg' hn)
        rw [hL] at hit'
        exact ⟨n, l, List.mem_singleton.1 hit'⟩
      · have hR : R = ∅ := Finset.eq_empty_of_forall_notMem fun r hr =>
          hRloc r hr (hfr r (Finset.mem_union_left _ (mem_mkEdge_head.2 (Or.inr hr))))
        have := (hl.free hR).2
        rw [this] at hit'
        exact List.mem_singleton.1 hit'
      · subst h
        have hnW : ¬ ∃ n i, i < 0 ∧ Res.loc n i ∈ W := fun h' => by
          obtain ⟨n', i, hi, h'⟩ := h'
          exact hn ⟨n', i, hi, mem_mkEdge_tail.2 (Or.inr h')⟩
        refine ⟨e, Finset.mem_insert_self _ _, mem_mkEdge_tail.2 (Or.inl ⟨κ', hκ', rfl⟩), ?_⟩
        rcases hl.out P n l hit' hnW with h | ⟨h, hW⟩
        · exact Or.inl (mem_mkEdge_tail.2 (Or.inr h))
        · refine Or.inr ⟨mem_mkEdge_head.2 (Or.inr h), fun m i hi => ?_⟩
          rcases mem_mkEdge_tail.1 hi with ⟨_, _, h⟩ | h
          · simp at h
          · rw [hW] at h; simp at h
  · intro n v v' h h'
    rcases hnet n with ⟨hN, _, _⟩ | ⟨_, w, _, _, hN, _, _⟩
    · exact hS.uniq n v v' ((hN v).1 h) ((hN v').1 h')
    · rw [(hN v).1 h, (hN v').1 h']
  · intro n v
    rcases hnet n with ⟨hN, hC, _⟩ | ⟨_, w, _, _, hN, hC, _⟩
    · rw [hN, hC]; exact hS.cur n v
    · rw [hN, hC]
  · intro n c' v hc' hv
    rcases hnet n with ⟨hN, _, hP⟩ | ⟨c, w, hc, hlt, hN, _, hP⟩
    · rw [hN] at hc'
      rw [hP] at hv
      exact hS.rank n c' v hc' hv
    · rw [(hN c').1 hc']
      rcases hv with hv | hv
      · have := hS.rank n c v hc (Or.inl hv); omega
      · rcases (hP v).1 hv with hv | rfl
        · have := hS.rank n c v hc (Or.inr hv); omega
        · exact le_refl _

end Step

/-! ## The main results -/

variable {net₀ : ℕ → ℤ} {N₀ : List (ℕ × Item)}

theorem SReach.inv (h0 : InitOK net₀ N₀) {S : Sys} (h : SReach net₀ N₀ S) :
    SInv net₀ (N₀.map Prod.fst) S := by
  induction h with
  | init => exact SInv.init h0
  | step _ hf ih => exact (ih.step hf).2

/-- **Direction (a).** Every graph built by the forward semantics of sDπFR is a
run. -/
theorem sreach_run (h0 : InitOK net₀ N₀) {S : Sys} (h : SReach net₀ N₀ S) :
    Run (Init net₀ (N₀.map Prod.fst)) S.G :=
  (SReach.inv h0 h).run

/-- Each forward step of sDπFR adds exactly one edge, and that edge satisfies the
conditions of a `Run` step: `ValidStep`, one of the `Shape`s, and an active
process. -/
theorem sfwd_edge (h0 : InitOK net₀ N₀) {S S' : Sys} (h : SReach net₀ N₀ S)
    (hf : SFwd net₀ S S') :
    ∃ e, S'.G = insert e S.G ∧ ValidStep (Init net₀ (N₀.map Prod.fst)) S.G e ∧
      Shape (Init net₀ (N₀.map Prod.fst)) S.G e ∧ ∀ r ∈ e.head, r.isKey → Active S.G r :=
  ((SReach.inv h0 h).step hf).1

end RevHoles

namespace RevHoles

/-! ## Building reductions on concrete systems -/

lemma LStep.mono {net net' : ℕ → ℤ → Prop} {fr : ℕ → Prop} (hn : ∀ n v, net n v → net' n v)
    {Ls : List Item} {R W : Finset Res} {L' : List Item} (h : LStep net fr Ls R W L') :
    LStep net' fr Ls R W L' := by
  cases h with
  | msg a b c => exact .msg (hn _ _ a) b c
  | bang a b => exact .bang (hn _ _ a) b
  | new a b c => exact .new (hn _ _ a) b c
  | fork a b => exact .fork (hn _ _ a) b
  | spawnC a b => exact .spawnC (hn _ _ a) b
  | spawnF => exact .spawnF
  | spawnS a b => exact .spawnS (hn _ _ a) b
  | kill a b => exact .kill (hn _ _ a) b
  | createS a b c d => exact .createS (hn _ _ a) b (hn _ _ c) d
  | createF a b => exact .createF (hn _ _ a) b

/-- One `fwd-step`, with decidable premises: the network is read through `Cur`,
and activeness through "no edge reads the key". -/
lemma SReach.fwd {net₀ : ℕ → ℤ} {N₀ : List (ℕ × Item)} (h0 : InitOK net₀ N₀) {G : Graph}
    {N : List (ℕ × Item)} (h : SReach net₀ N₀ ⟨G, N⟩) (L : List (ℕ × Item))
    {R W : Finset Res} {L' : List Item} (ks : List ℕ)
    (hl : LStep (Cur net₀ G) (FreshName net₀ G N) (L.map Prod.snd) R W L') (hsub : L.Subperm N)
    (hact : ∀ p ∈ L, ∀ d ∈ G, Res.key p.1 ∉ d.head) (hnd : ks.Nodup)
    (hlen : ks.length = L'.length)
    (hfresh : ∀ κ ∈ ks, κ ∉ N.map Prod.fst ∧ ∀ e ∈ G, Res.key κ ∉ e.head ∪ e.tail) :
    SReach net₀ N₀ ⟨insert (mkEdge L R ks W) G, N ++ ks.zip L'⟩ := by
  have hinv := SReach.inv h0 h
  refine .step h (.step hsub (fun p hp b hc => ?_) (hl.mono fun n v hv => (hinv.cur n v).2 hv)
    hnd hlen hfresh)
  obtain ⟨_, d, hd, h1, _⟩ := hc.exists_step1
  exact hact p hp d hd h1

end RevHoles
