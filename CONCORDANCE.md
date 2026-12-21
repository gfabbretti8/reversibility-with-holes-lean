# Concordance: thesis Chapter 5 ↔ Lean

Each entry puts a thesis definition (file and line in `~/phd/manuscript/chapter5/`)
next to the Lean definition that formalizes it, with a verdict:

- **=** same definition, up to notation;
- **≈** same on reachable graphs, argued below but **not proved in Lean**;
- **!** a reading or choice of ours: check that you accept it;
- **✗** dropped from the model.

The Lean kernel checks the proofs. It does not check this table. If an entry
marked ! or ≈ is wrong, the theorems that use it may say nothing about the
thesis.

## A. Graphs and causality

| # | Thesis | Lean | | Notes |
|---|---|---|---|---|
| 1 | Hyperedge `H → T`, `H ∩ T = ∅` (`fwd-rev.tex:44`) | `Edge`, `Graph = Finset Edge` (`Graph.lean:40`); `Inv.no_self` | = | Resources are `key κ` and `loc n λ` (`Res`, `Graph.lean:34`). |
| 2 | Causality `≺_Ψ` (`fwd-rev.tex:79`, Fig. "Resources Causality Relation") | `Causes` = `TransGen Step1` (`Graph.lean:52`) | = | |
| 3 | Process causality `≺p` (`cooperative.tex:31`) | `ProcCauses` (`Cooperative.lean:37`) | = | Lean also requires both ends to be keys; the thesis rule is stated over keys `κ`. |
| 4 | `keys(Ψ)` (`fwd-rev.tex:133`) | freshness premise of `SFwd` (`CalculusSyntax.lean`) | = | The backward rules' `keys(e^T) = κ` premises are dropped (see 5). |

## B. States

| # | Thesis | Lean | | Notes |
|---|---|---|---|---|
| 5 | A system is a graph, a configuration and restrictions: `Ψ ▷ κ:L`, `νu.S` (`fwd-rev.tex:145`) | Forward: `Sys` = graph + list of keyed items (`CalculusSyntax.lean`). Backward: the graph alone | **!** | Forward: configurations are modelled; picking a sub-multiset (`List.Subperm`) stands for `par` and `str`; restrictions `νu.S` are not part of `Sys`: `new` picks a fresh name instead (8g). Backward: the premises `keys(e^T) = κ` are dropped and the rules act on graphs. Justification: `fwd-step` keeps `κ:L` in the configuration, and each backward rule's effect on the configuration is determined by the edges it removes. The backward part is not proved in Lean. Every backward statement `S ⇝ S'` is read as `Ψ ⇝ Ψ'`. |
| 6 | `Σ(Ψ)` (`fwd-rev.tex:140`) and `Σ ⊢ n_λ : alive` (`calculus.tex:168`); the graph-level `alive`/`dead` are commented out (`fwd-rev.tex:100`) | `NetIs` (`CalculusSyntax.lean`), used by the forward semantics; `Alive` (`Graph.lean:70`), used by the backward rules; dead = `Killed` (`Graph.lean:59`) | **!** | `NetIs` is the thesis' `Σ(Ψ)`, plus an initial network `net₀`: `Σ` reads only tails, so `Σ(∅)` is empty and literally no location, `⊥` included, is ever alive. The initial network of the examples, `botNet`, is the thesis' `0̂` (`chapter4/calculus.tex:34`). On sDπFR graphs `Σ` is a function (`SInv.uniq`) and **`Alive` is exactly `Σ`-alive** (`alive_iff_sigma`, `Adequacy.lean`). **Dead:** Chapter 5 never defines `Ψ ⊢ n_λ : dead` for graphs. `Killed` ("was ever killed") follows the commented-out definition (`fwd-rev.tex:109`). The choice matters: read as "currently dead", `Σ(Ψ)(n) = −λ`, Theorem 5.7.2 is false (`DeadNow.consNow_unsound`, `Readings.lean`). |
| 7 | Well-formed and reachable systems (`fwd-rev.tex:256`, `281`) | `InitOK`, `SReach` (`CalculusSyntax.lean`); initial resources `Init net₀ K` | = | `SReach` starts from `∅ ▷ N₀`. `InitOK` allows initial processes on any initially alive location (the thesis: on `⊥`), so it is more general. The counterexamples put every initial process on `⊥`. |

## C. Forward semantics

| # | Thesis | Lean | | Notes |
|---|---|---|---|---|
| 8 | `fwd-step` (`fwd-rev.tex:174`) over the rules of `calculus.tex:192–270` | `SFwd`, `LStep` (`CalculusSyntax.lean`) | = | Transcribed, except for the entries below: active reducing processes, fresh keys, edge `(R ∪ κ̃, W ∪ κ̃')`, old processes kept. **Proved:** every edge `SFwd` adds is a `Run` edge (`sreach_run`, `sfwd_edge`), so every theorem about runs holds for the calculus. **Proved:** every counterexample graph is an explicit `SReach` reduction (`*_calculus`, `CalculusExamples.lean`). The graph-level `ValidStep`, `Shape` and `Run` are wider than the calculus (an `onLoc` edge may consume three processes); that only matters for refutations, which are now checked against the calculus. |
| 8a | `msg`, `bang`, `fork`, `spawn-c`, `create-f` | `LStep` cases; edges are `Shape.onLoc` | = | `msg` requires equal arities (well-sortedness). |
| 8b | `spawn-f` (no premise) | `LStep.spawnF`; `Shape.spawnF` | = | A spawn may fail even when the target is alive, as in the thesis. |
| 8c | `spawn-s` | `LStep.spawnS`; `Shape.spawnS` | = | |
| 8d | `kill` | `LStep.kill`; `Shape.kill` | = | Leaves `0` at `n_λ`, which never reduces. As in the Chapter 5 rule, nothing forbids killing `⊥`; Chapter 4 has the premise `n ≠ ⊙`. Lean is thus more general; no counterexample kills `⊥`. |
| 8e | `create-s`: premises `Σ ⊢ m : dead`, `Σ(m) = −γ` | `LStep.createS` with `Σ(m) = −γ`, `0 ≤ γ`; `Shape.create` | **!** | For a never-created `m`, `Σ(m) = 0`, which is literally not dead, so the rule as written can only recreate. The text says "provided it never existed or was crashed", with "`0` by convention if the location was not present" (`calculus.tex:378–381`), so we allow `γ = 0`: the new location reads `m_0`. Examples 27 and 28 create fresh locations this way. |
| 8g | `new` (`calculus.tex:211`), with `par`'s `ũ ∩ fn(M) = ∅` | `LStep.new`, `FreshName` (`CalculusSyntax.lean`) | = | The bound name is replaced by a fresh one, up to α-conversion. `ν` also binds **location** names (`w ∈ N ∪ C`), which edges do mention, so freshness matters: without it `νn.create n` could re-create an unrelated dead location. `NuExample.nu_creates_new` (`Hygiene.lean`) shows a restricted location is a new one. |
| 8f | α-conversion, capture-avoiding substitution, `if` | — | **✗** | Substitution shadows bound names but does not rename them. **Proved:** if no name is both free and bound in the initial system, which α-conversion always allows, this holds in every reachable system (`SReach.hygienic`), so nothing is ever captured. The thesis has no reduction rule for `if`, so `if` never reduces, as in the thesis. |

## D. Backward semantics

| # | Thesis | Lean | | Notes |
|---|---|---|---|---|
| 9 | `undo-step` (`fwd-rev.tex:300`) | `NCBwd.undoStep`, `CoopBwd.undoStep`: `CanUndo ∧ ¬IsKill` | = | Premise `keys(e^T) = κ` dropped (see 5). |
| 10 | `undo-step-complete` (`properties.tex:29`) | `CanUndo`, `CompleteBwd` (`Graph.lean:98`) | = | |
| 11 | `𝒞(Ψ)` (`noncooperative.tex:142`) | `Cons` (`Graph.lean:109`) | = | Dead = killed. Includes the kill edge itself. |
| 12 | `undo-failures` (`noncooperative.tex:105`) | `NCBwd.undoFailures` | = | |
| 13 | `loc(κ, Ψ)` (`cooperative.tex:19`) | `LocOf` (`Cooperative.lean:40`) | **!** | When both clauses apply (in `create-s`, `n_λ` is in the head and `m_γ` in the tail), Lean gives the tail priority; otherwise `loc` would not be a function, as the thesis says it is (`cooperative.tex:29`). Undefined in both for initial keys and for the output of `spawn-f`. **A message in flight (the output of `spawn-c`) is located at its sender.** This is literal, and the φ counterexample depends on it (see 19). |
| 14 | `κ : remembered`, `n_λ : remembered` (`cooperative.tex:59–63`) | `Remembered`, `LocRemembered` (`Cooperative.lean:47–52`) | = | `≺p` is strict, so an alive process with no descendants is not itself remembered. This is literal. |
| 15 | `𝒞_{n_λ}(Ψ)` (`cooperative.tex:171`) | `ConsOf` (`Cooperative.lean:61`) | = | |
| 16 | `𝓕_{n_λ}(Ψ)`, "`k ∈ e`" (`cooperative.tex:173`) | `Forgotten` (`Cooperative.lean:56`): head ∪ tail | = | Literal reading. The head-only `ForgottenH` (`CooperativeFixed.lean`) is ours and is used only by the repairs. |
| 17 | `undo-kill-cooperative` (`cooperative.tex:128`) | `CoopBwd.undoKill` (`Cooperative.lean:65`) | = | "`n_λ` dead" is the presence of its kill edge `k`. The removed `⟨n_λ ↠ n_{−λ}⟩` is `k` (the thesis omits its keys). Keys premise dropped (see 5). |

## E. Filters

| # | Thesis | Lean | | Notes |
|---|---|---|---|---|
| 18 | `ξ` (`noncooperative.tex:17`) | `XiKeep`, `Xi` (`Filters.lean:51`) | **!** | The second clause says `e^H ∩ e^T`. No edge has a location in both, so read literally the clause drops every edge that is not a kept kill. Lean reads it as `e^H ∪ e^T` (an edge is kept if it mentions an alive location). **The counterexample works under both readings.** Clauses are read in order; Lean's disjunction is equivalent here. The configuration part is dropped (see 5). |
| 19 | `φ` (`cooperative.tex:72`) | `PhiKeep`, `Phi` (`Filters.lean:63`) | **! ≈** | (a) Guards that fail fall through to the next clause, so an edge is kept if any clause applies, as the text says ("edges reading a process that has an alive descendant are always kept"). **Example 28 with `⇝*` depends on this**: if the first matching pattern decides alone, `φ(Ψ) = Ψ \ {e5}` and `φ(Ψ₁) = ∅`, which several steps reach. If the process on `n₂` takes one more step, `n₂` is remembered, `e5` is kept in both, and the argument of Example 28 applies under either reading (argued by hand, not in Lean). (b) The creation clause is matched by "writes some `m_γ` with `γ > 0`" rather than by the exact pattern; only `create-s` does that on reachable graphs. The thesis pattern writes `m_{−γ} ↠ m_γ` where `create-s` gives `m_{γ+1}`; Lean follows `create-s`. (c) As in the thesis, the filter is indexed by the unfiltered graph (`Phi I G G`). |

## F. Statements

| # | Thesis | Lean | Result |
|---|---|---|---|
| 20 | Loop lemma, BTI, WF (`properties.tex:98`, `129`, `137`) | `loop_lemma`, `loop_lemma'`, `backward_independent`, `wellFounded_bwd` (`Complete.lean`) | proved, for the abstract graph steps `Fwd`; that redoing an undone step is a step of sDπFR is not proved |
| 20a | Square Property (`properties.tex:119`) | `square_property`, `ConcurrentFwd` (`Complete.lean`) | **!** proved for a **stricter** concurrency than Definition 5.7.2: `ConcurrentFwd` also asks for disjoint tails and looks at every incarnation, not only `n⁺`. If `n⁺` means a positive incarnation, two creations of the same location are concurrent in the thesis and the property is false as written (`ThesisSP.sp_fails`, `Readings.lean`). |
| 20b | Causal consistency of `⇝cp`, Thm 5.7.1 (`properties.tex:147`) | — | **not formalized**: it follows from the axioms by the general theorem of Lanese, Phillips and Ulidowski |
| 21 | Soundness of `⇝nc`, Thm 5.7.2 (`properties.tex:158`) | `nc_sound` (`NonCooperative.lean:57`) | proved; also when the past of `S` mixes forward and non-cooperative backward steps (`nc_sound_mixed`, `Adequacy.lean`). Uses 6 (dead = killed). |
| 22 | Soundness of `⇝co`, Thm 5.7.3 (`properties.tex:166`) | `coop_not_sound_calculus` (`CalculusExamples.lean`) | false, on a graph produced by sDπFR. Uses 5 (backward), 6, 8e, 13, 14, 16, 17. |
| 23 | Lemma 5.4.1, `ξ` square (`noncooperative.tex:148`) | `xi_square_fails_calculus` | false on a graph produced by sDπFR, even with `⇝*` at the bottom. Uses 5 (backward), 6, 8e, 18. |
| 24 | Lemma 5.5.1, `φ` square (`cooperative.tex:193`) | `phi_square_fails_calculus` | false as written on a graph produced by sDπFR, even with `⇝*`. Uses 5 (backward), 6, 8e, 13, 14, 16, 19. Depends on 19a and on 13: if messages in flight count as alive, Example 28 no longer fails. |

## G. What this table cannot settle

- **Entry 5, backward part** is the remaining abstraction: the backward rules
  act on graphs, not on systems with configurations.
- **Theorem 5.7.1** and the calculus-level Loop Lemma (20, 20b) are not in Lean.
- **The ≈ entry (19b)** is an informal argument.
- **The repairs** (`CooperativeFixed`, `CooperativeGC`, `Unified`) formalize
  our own rules, not the thesis. Whether they capture the intent of cooperative
  rollback is a judgement call, not a formal question.
