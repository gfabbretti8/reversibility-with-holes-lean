import RevHoles.Calculus
import RevHoles.Counterexample
import RevHoles.UnifiedExample

/-!
# The counterexamples are reductions of sDπFR

**Direction (b).** Each graph used to refute a result of the thesis is produced
by the forward semantics of sDπFR, from a well-formed initial system whose
initial resources are exactly the `I` of the counterexample. The process terms
are given explicitly.
-/

namespace RevHoles

lemma initItem_bot (P : Proc) : InitItem botNet (.proc P 0 1) :=
  Or.inl ⟨P, 0, rfl, by decide⟩

namespace XiCounterexample

/-- κ0 creates `n` and kills it; κ1 recreates `n`. -/
def N0 : List (ℕ × Item) := [(0, .proc (.create 1 .kill) 0 1), (1, .proc (.create 1 .nil) 0 1)]

lemma init_ok : InitOK botNet N0 := by
  refine ⟨by decide, fun p hp => ?_⟩
  simp only [N0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact initItem_bot _

lemma init_res : Init botNet (N0.map Prod.fst) = I := rfl

theorem sreach : ∃ N, SReach botNet N0 ⟨G, N⟩ := by
  have h0 := init_ok
  have s1 := SReach.fwd h0 (.init) [(0, .proc (.create 1 .kill) 0 1)] [2]
    (LStep.createS (g := 0) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have s2 := SReach.fwd h0 s1 [(2, .proc .kill 1 (0 + 1))] [3]
    (LStep.kill (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have s3 := SReach.fwd h0 s2 [(1, .proc (.create 1 .nil) 0 1)] [4]
    (LStep.createS (g := 1) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨G', N', hG, hs⟩ : ∃ G' N', G' = G ∧ SReach botNet N0 ⟨G', N'⟩ :=
    ⟨_, _, by decide, s3⟩
  subst hG
  exact ⟨N', hs⟩

/-- **Lemma 5.4.1 fails for a graph of sDπFR.** -/
theorem xi_square_fails_calculus :
    InitOK botNet N0 ∧ Init botNet (N0.map Prod.fst) = I ∧ (∃ N, SReach botNet N0 ⟨G, N⟩) ∧
      NCBwd I G G1 ∧ ¬ Relation.ReflTransGen (NCBwd I) (Xi I G G) (Xi I G1 G1) :=
  ⟨init_ok, init_res, sreach, xi_square_fails.2⟩

end XiCounterexample

namespace PhiCounterexample

/-- κ0 creates `n`, whose process forks into a spawn towards `⊥` and a kill;
κ1 recreates `n`. -/
def P0 : Proc := .create 1 (.par (.spawn 0 .nil) .kill)

def N0 : List (ℕ × Item) := [(0, .proc P0 0 1), (1, .proc (.create 1 .nil) 0 1)]

lemma init_ok : InitOK botNet N0 := by
  refine ⟨by decide, fun p hp => ?_⟩
  simp only [N0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact initItem_bot _

lemma init_res : Init botNet (N0.map Prod.fst) = I := rfl

theorem sreach : ∃ N, SReach botNet N0 ⟨G, N⟩ := by
  have h0 := init_ok
  -- e1: κ0 creates n
  have s1 := SReach.fwd h0 (.init) [(0, .proc P0 0 1)] [2]
    (LStep.createS (g := 0) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  -- e2: fork on n
  have s2 := SReach.fwd h0 s1 [(2, .proc (.par (.spawn 0 .nil) .kill) 1 1)] [3, 4]
    (LStep.fork (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  -- e3: spawn towards ⊥ leaves n
  have s3 := SReach.fwd h0 s2 [(3, .proc (.spawn 0 .nil) 1 1)] [5]
    (LStep.spawnC (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  -- e4: n is killed
  have s4 := SReach.fwd h0 s3 [(4, .proc .kill 1 1)] [6]
    (LStep.kill (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  -- e5: κ1 recreates n
  have s5 := SReach.fwd h0 s4 [(1, .proc (.create 1 .nil) 0 1)] [7]
    (LStep.createS (g := 1) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  -- e6: the spawn arrives on ⊥
  have s6 := SReach.fwd h0 s5 [(5, .smsg 0 .nil)] [8]
    (LStep.spawnS (g := 1) (by decide) (by decide)) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨G', N', hG, hs⟩ : ∃ G' N', G' = G ∧ SReach botNet N0 ⟨G', N'⟩ :=
    ⟨_, _, by decide, s6⟩
  subst hG
  exact ⟨N', hs⟩

/-- **Lemma 5.5.1, as written, fails for a graph of sDπFR.** -/
theorem phi_square_fails_calculus :
    InitOK botNet N0 ∧ Init botNet (N0.map Prod.fst) = I ∧ (∃ N, SReach botNet N0 ⟨G, N⟩) ∧
      CoopBwd I G G1 ∧ ¬ Relation.ReflTransGen (CoopBwd I) (Phi I G G) (Phi I G1 G1) :=
  ⟨init_ok, init_res, sreach, phi_square_fails.2⟩

end PhiCounterexample

namespace Counterexample

/-- κ0 creates `n`; on `n` a process spawns towards `⊥`, another creates `q`, on
which one process kills `q`; a last process kills `n`. -/
def Pq : Proc := .create 2 (.par .kill .nil)
def Pn : Proc := .par (.spawn 0 .nil) (.par Pq .kill)
def N0 : List (ℕ × Item) := [(0, .proc (.create 1 Pn) 0 1)]

lemma init_ok : InitOK botNet N0 := by
  refine ⟨by decide, fun p hp => ?_⟩
  simp only [N0, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp; exact initItem_bot _

lemma init_res : Init botNet (N0.map Prod.fst) = I := rfl

theorem sreach : ∃ N, SReach botNet N0 ⟨G, N⟩ := by
  have h0 := init_ok
  -- e1: κ0 creates n
  have s1 := SReach.fwd h0 (.init) [(0, .proc (.create 1 Pn) 0 1)] [1]
    (LStep.createS (g := 0) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  -- e2, e3: forks on n
  have s2 := SReach.fwd h0 s1 [(1, .proc Pn 1 1)] [2, 3]
    (LStep.fork (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have s3 := SReach.fwd h0 s2 [(3, .proc (.par Pq .kill) 1 1)] [4, 5]
    (LStep.fork (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  -- e4, e5: the spawn leaves n and arrives on ⊥
  have s4 := SReach.fwd h0 s3 [(2, .proc (.spawn 0 .nil) 1 1)] [6]
    (LStep.spawnC (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have s5 := SReach.fwd h0 s4 [(6, .smsg 0 .nil)] [7]
    (LStep.spawnS (g := 1) (by decide) (by decide)) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  -- e6: n creates q
  have s6 := SReach.fwd h0 s5 [(4, .proc Pq 1 1)] [8]
    (LStep.createS (g := 0) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  -- e7: fork on q; e8: q is killed
  have s7 := SReach.fwd h0 s6 [(8, .proc (.par .kill .nil) 2 1)] [9, 10]
    (LStep.fork (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have s8 := SReach.fwd h0 s7 [(9, .proc .kill 2 1)] [11]
    (LStep.kill (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  -- e9: n is killed
  have s9 := SReach.fwd h0 s8 [(5, .proc .kill 1 1)] [12]
    (LStep.kill (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  obtain ⟨G', N', hG, hs⟩ : ∃ G' N', G' = G ∧ SReach botNet N0 ⟨G', N'⟩ :=
    ⟨_, _, by decide, s9⟩
  subst hG
  exact ⟨N', hs⟩

/-- **Theorem 5.7.3 fails for a graph of sDπFR**: the literal cooperative rule
reaches a graph that no sequence of complete backward steps reaches. -/
theorem coop_not_sound_calculus :
    InitOK botNet N0 ∧ Init botNet (N0.map Prod.fst) = I ∧ (∃ N, SReach botNet N0 ⟨G, N⟩) ∧
      CoopBwd I G G' ∧ ¬ Relation.ReflTransGen (CompleteBwd I) G G' :=
  ⟨init_ok, init_res, sreach, coop_step,
    fun h => G'_not_headClosed (complete_reach_headClosed reachable h)⟩

end Counterexample

end RevHoles

namespace RevHoles

/-! ## The repaired theory applies to sDπFR

By direction (a), the theorems about runs hold for every graph of the calculus. -/

variable {net₀ : ℕ → ℤ} {N₀ : List (ℕ × Item)}

theorem view_square_nc_calculus (h0 : InitOK net₀ N₀) {S : Sys} (h : SReach net₀ N₀ S)
    {G' : Graph} (hs : NCBwd (Init net₀ (N₀.map Prod.fst)) S.G G') :
    Square (NCBwd (Init net₀ (N₀.map Prod.fst))) S.G G' :=
  view_square_nc (sreach_run h0 h) hs

theorem view_square_coop_calculus (h0 : InitOK net₀ N₀) {S : Sys} (h : SReach net₀ N₀ S)
    {G' : Graph} (hs : CoopBwdR (Init net₀ (N₀.map Prod.fst)) S.G G') :
    Square (CoopBwdR (Init net₀ (N₀.map Prod.fst))) S.G G' :=
  view_square_coop (sreach_run h0 h) hs

theorem coopR_sound_mod_garbage_calculus (h0 : InitOK net₀ N₀) {S : Sys}
    (h : SReach net₀ N₀ S) {G' : Graph} (hs : CoopBwdR (Init net₀ (N₀.map Prod.fst)) S.G G') :
    ∃ H, Relation.ReflTransGen (CompleteBwd (Init net₀ (N₀.map Prod.fst))) S.G H ∧ G' ⊆ H ∧
      Garbage H (H \ G') :=
  coopR_sound_mod_garbage (sreach_run h0 h).reachable hs

end RevHoles
