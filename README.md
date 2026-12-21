# Reversibility with Holes — Lean 4 formalization

A Lean 4 / Mathlib formalization of Chapter 5 of my PhD thesis,
*A Theory of Reversible Distributed Systems with Failures and Recovery*
(Université Grenoble Alpes, 2024, [HAL tel-05020404](https://theses.hal.science/tel-05020404)),
first published as *Reversibility with Holes* (RC 2024).

The chapter asks what causal-consistent reversibility means when a location's
failure destroys the causal memories it hosted. It defines two backward
semantics: **non-cooperative**, where lost information forces an
over-approximation, and **cooperative**, where processes carry their causal past
along. It then proves both sound with respect to an ideal **complete** semantics
that never loses anything.

## Paper

[`paper/main.pdf`](paper/main.pdf) (LaTeX source in `paper/`) explains the
formalization, what it found in the thesis and how it fixes it, with worked
examples. Rebuild it with `cd paper && latexmk -pdf main.tex`.

## Status

| Result in the thesis | Lean | Status |
|---|---|---|
| Loop Lemma (5.7.1) | `loop_lemma`, `loop_lemma'` | ✅ proved |
| Square Property (5.7.2) | `square_property` | ✅ proved for a stricter concurrency; false for Definition 5.7.2 as written if `n⁺` means a positive incarnation (`ThesisSP.sp_fails`) |
| Backward Transitions are Independent (5.7.3) | `backward_independent` | ✅ proved |
| Well-Foundedness (5.7.4) | `wellFounded_bwd` | ✅ proved |
| **Soundness of the non-cooperative semantics (Thm 5.7.2)** | `nc_sound`, `nc_sound_mixed` | ✅ proved |
| **Soundness of the cooperative semantics (Thm 5.7.3)** | `Counterexample.coop_not_sound` | ❌ **false as stated**: counterexample |
| Soundness of a **repaired** cooperative rule | `coop_fixed_sound` | ✅ proved |
| Cooperative soundness **up to garbage** | `coop_sound_mod_garbage` | ✅ proved |
| Undoing a failure **loses nothing remembered** | `undoKill_keeps_remembered` | ✅ proved |
| **Progress**: the rule fires whenever the thesis' conditions hold | `progress` | ✅ proved |
| **Filter `ξ` commutes with `⇝nc` (Lemma 5.4.1)** | `XiCounterexample.xi_square_fails` | ❌ **false**, even with many steps |
| Coherence of `ξ`, and `𝒞(ξ(Ψ)) = ξ(𝒞(Ψ))` (appendix) | `xi_coherence_fails`, `xi_cons_fails` | ❌ false |
| **Filter `φ` commutes with `⇝co` (Lemma 5.5.1)** | `PhiCounterexample.phi_square_fails` | ❌ **false as written** (relies on a message in flight being located at its sender) |
| Recursive forgetting: sound up to garbage, removes nothing remembered, progress | `coopR_sound_mod_garbage`, `coopR_quiet`, `coopR_progress` | ✅ proved |
| **The view commutes with `⇝nc`**, up to garbage | `view_square_nc` | ✅ proved |
| **The view commutes with `⇝co`** (recursive forgetting), up to garbage | `view_square_coop` | ✅ proved |
| **Every sDπFR forward step adds a run edge** | `sreach_run`, `sfwd_edge` | ✅ proved |
| **The counterexamples are sDπFR reductions** | `coop_not_sound_calculus`, `xi_square_fails_calculus`, `phi_square_fails_calculus` | ✅ proved |

There is no `sorry`, `admit` or `native_decide`. Every theorem depends only on
Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Non-cooperative soundness

The paper proof goes by induction on `|𝒞(Ψ)|`. Once a failure is undone the
location is alive again, so `𝒞` of the intermediate graph is no longer `𝒞(Ψ)`
minus what was removed. The Lean proof fixes `D = 𝒞(Ψ)` and undoes its edges in
**reverse chronological order** along the forward history of `Ψ`
(`NonCooperative.lean`). Two facts make each step legal:

1. `𝒞(Ψ)` is closed under consequences;
2. every kill edge belongs to `𝒞(Ψ)`.

### The cooperative counterexample

`𝓕_{n_λ}(Ψ)` removes the edges that mention a forgotten key *located on `n_λ`*.
If `n_λ` created another location `q` that later died, the creation edge is
removed. The edges that later ran on `q` are not removed, because their keys
are located on `q`. The resulting graph contains an edge whose cause has
disappeared, so no sequence of complete backward steps can reach it
(`Counterexample.lean`, 9 edges, checked by `decide`).

Every edge of the counterexample is an instance of a concrete `sDπFR` rule.

We read "`k ∈ e`" in the definition of `𝓕` literally, as head or tail
(`CoopBwd`). Then `𝓕` also removes the fork `e2`, whose tail holds the forgotten
`κ3`, and orphans `e4` as well as `e7` (`coop_not_sound`). Reading `𝓕` on heads
(the actions *performed* by forgotten processes) keeps `e2` and the past of the
live process on `⊥` (`e2_kept`), but `e7` is still orphaned
(`coop_head_not_sound`). The repairs below start from the head reading.

### The repaired cooperative rule

`CooperativeFixed.lean` replaces `𝓕_{n_λ}(Ψ) ∪ {kill} ∪ 𝒞_{n_{-λ}}(Ψ)` with `𝓕*`:

1. **head reading**: `𝓕ᴴ_{n_λ}(Ψ)` holds the edges *performed* by a forgotten
   process located at `n_λ` (a forgotten key in the head), as in the filter `φ`;
2. **closure**: `𝓕*` is the least set containing `𝓕ᴴ_{n_λ}(Ψ)` and the kill of
   `n_λ` that is closed under consequences and under failures of the locations
   its edges read.

`𝓕*` contains `𝒞_{n_{-λ}}(Ψ)` (`consOf_subset_forgottenStar`), and on the
counterexample it removes the work done on `q` (`Counterexample.fixed_removes_q`).

Soundness follows from a generic **undo lemma** (`Closed.lean`, `undo_closed`):
any set of edges closed under consequences and under failures of read locations
can be removed by complete steps in reverse chronological order. The
non-cooperative proof is now an instance of the same lemma.

The second closure condition is needed. `undo-step-complete` cannot undo an
action on a location that has died since, unless that death is undone first. So
when a forgotten process has acted on a location killed by someone else, `𝓕*`
also undoes that kill and its consequences. This is sound, but it may remove more
than the cooperative semantics intends.

### Soundness up to garbage

`CooperativeGC.lean` takes the other route: the rule removes `𝓓`, the closure of
`𝓕ᴴ_{n_λ}(Ψ)` and the kill under **consequences only**, and the theorem allows
garbage. A set `X ⊆ H` is garbage (`Garbage`) when:

* **nothing exited it**: no edge of `H` outside `X` reads anything produced by `X`;
* **it is stuck behind a death**: every edge of `X` leads, through consequences
  and failures of locations it used, to an edge of `X` that acted on a location
  whose failure is still recorded in `H`, outside `X`.

`coop_sound_mod_garbage`: if `Ψ ↜co Ψ'`, the complete semantics reaches some `H`
with `Ψ' ⊆ H` and `H \ Ψ'` garbage. `H` removes the largest part of `𝓓` that the
complete semantics can remove: the edges whose upward cone stays inside `𝓓`.
The proof is generic (`sound_mod_garbage`): it holds for any consequence-closed
set of edges.

### Nothing remembered is lost

In `CooperativeGC.lean` "remembered" is taken over the **full causality** `≺`:
a resource is remembered when it, or something it caused through keys *or*
locations, is a process on an alive location. With `≺ₚ` (keys only, as in the
thesis), a process that visited a location created by a forgotten process does
not remember its creator, and its history could be removed.

The rule undoing the kill `k` of `n_λ` requires `n_λ` remembered and `k`
**quiet**: nothing `k` produced is remembered. This replaces the thesis premise
"no later incarnation of `n` is remembered". It is stricter: with strict `≺ₚ`
descendants, the thesis lets the rule undo the failure of `n_λ` while a later
incarnation `n_{λ+1}` is alive with an idle process, which is then erased.

`undoKill_keeps_remembered`: every edge removed by the rule, and so every edge
of the garbage, produced nothing remembered. Each process with an alive
descendant keeps the edge that created it. Removing an edge that *consumed* a
remembered process is harmless: it hands the process back.

The premises are not vacuous: the rule applies to the 9-edge example
(`Counterexample.gc_step`).

### Progress

`Progress.lean` adds the concrete edge shapes of `sDπFR` (`Shape`: local steps,
spawn-s, spawn-f, kill, create-s) and the fact that the process left by a kill is
`0` and never acts (`ReadsNoDead`). On graphs built by such steps (`CReachable`):

`progress`: if `n_λ` is dead and remembered, and no later incarnation of `n` is
remembered, then `undo-kill-cooperative` fires. The failure is quiet because any
alive process caused by `n_{-λ}` is reached through a re-creation of `n` and is
remembered by some later incarnation (`trail_later`).

So the refined rule fires whenever the thesis' rule does, with "remembered"
taken over full causality. The converse (quietness implies that no later
incarnation is remembered) is expected but not proved. The 9-edge example is built by concrete steps
(`Counterexample.creachable`).

## The filter lemmas

The thesis models what a failed system can still see with two filters, `ξ`
(non-cooperative) and `φ` (cooperative), and claims each commutes with its
backward semantics. Lean refutes both for the rules as written
(`Filters.lean`).

* **`ξ`.** ⊥ creates `n`, `n` is killed, ⊥ recreates `n`. The kill is followed
  by a re-creation, so `ξ` drops it. Undoing the re-creation makes the kill the
  last failure again, so `ξ` keeps it. Backward steps only remove edges, so the
  filtered system can never get it back (`xi_square_fails`). The same graph
  refutes coherence of `ξ` and its commutation with `𝒞`.
* **`φ`.** A process on `n` spawns to ⊥, `n` is killed, ⊥ recreates `n`, the
  spawn arrives. Then `φ(Ψ) = Ψ`. Undoing the arrival removes the only live
  descendant of `n₁`'s processes, so `φ(Ψ₁)` is just the re-creation: it reads
  `n₋₁` but its producer, the kill, is dropped. Removing the kill cooperatively
  also removes the re-creation, so no derivation reaches `φ(Ψ₁)`
  (`phi_square_fails`, for the thesis' rule read literally).

  This relies on the thesis' `loc`, which places a message in flight at its
  sender: once `n` is dead, the travelling message counts as dead too. If a
  message in flight counts as alive, `φ(Ψ₁) = Ψ₁` and the square closes; with
  that reading there is no known counterexample and no proof: Lemma 5.5.1 fails
  for `loc` as written, and is open once messages in flight get a place of
  their own. The view repairs `ξ`; for `φ` it is an alternative, not a fix.

Both filters can keep an edge while dropping what it read.

**Repair: one view** (`Unified.lean`). A single filter and a single argument
repair both lemmas.

* **Runs** `Run`: valid steps with the concrete shapes, performed by an *active*
  process (not the `0` left by a kill, nor the inert process left by a spawn to
  a failed node). Both filter counterexamples are runs (`UnifiedExample.lean`).
* **The view** `View Ψ`: the least subgraph containing every kill, every edge
  touching a location that is not killed, and every cause of its edges. It keeps
  every edge with a remembered output (`view_keeps_remembered`).
* **Recursive forgetting** `CoopBwdR`. With the rule of `CooperativeGC.lean`,
  undoing a failure can remove the kill of another node `m` performed by a
  forgotten process, *reviving* `m` with work nobody remembers (argued on paper
  in §7 of the paper, not in Lean). The new rule removes the kill, its consequences, and for every kill
  it removes, the forgotten work of that node: edges performed at the node whose
  outputs nobody remembers. We forget work *performed at* the node, not work of
  processes *located* there: a message is located at its sender, so its work at
  the node would escape. The rule is sound up to garbage, quiet, and has progress.
* **Theorem** `view_square_nc`, `view_square_coop`: if `Ψ ↜ Ψ'` then `View Ψ`
  reaches in at most one step some `H ⊇ View Ψ'` with `H \ View Ψ'` garbage.
  Both follow from `view_removal`. If a step removes `D` and every edge it turns
  into a seed was already in the view, then `View(Ψ \ D) ⊆ View Ψ \ D` and the
  difference is work on dead nodes that nothing reads.
* Garbage cannot be avoided, but it is not part of the semantics: no rule
  collects it. Example: in the φ counterexample, undo the arrival on ⊥. The
  spawn that `n` performed before it died now feeds nothing, so the view drops
  it, but no rule can undo it alone: ordinary undo needs `n_1` alive, and
  `undo-failures` would also remove the kill.

## Modelling choices

* A system `Ψ ▷ κ̃ : L` is represented by its causal graph `Ψ`. In every backward
  rule the configuration is determined by the graph.
* The forward semantics of sDπFR is formalized in `CalculusSyntax.lean`
  (processes, keyed configurations, the ten rules, `Σ(Ψ)`, `fwd-step`). Every
  edge it adds is a `Run` edge (`sreach_run`), so the theorems about runs hold
  for the calculus; each counterexample graph is an explicit sDπFR reduction
  (`CalculusExamples.lean`). Rule `new` replaces the bound name by a fresh one;
  this matters because `ν` also binds locations. Bound names are not renamed by
  substitution, but no name is ever captured if the initial free and bound names
  are disjoint (`SReach.hygienic`). Like the thesis, there is no rule for `if`.
  `Σ(∅)` is empty in the thesis, so we start from an initial network `net₀`,
  such as the thesis' `0̂` (`botNet`).
* `Ψ ⊢ n_λ : alive` is read graph-locally: created (or initial), not killed,
  positive incarnation. `Ψ ⊢ n_λ : dead` means a kill edge for `n_λ` exists. On
  sDπFR graphs this is exactly `Σ(Ψ) ⊢ n_λ : alive` (`alive_iff_sigma`).
* Deriving causal consistency from the four axioms is the general theorem of
  Lanese, Phillips and Ulidowski (FoSSaCS 2020) and is not re-proved here.

## Layout

`CONCORDANCE.md` maps each thesis definition to its Lean counterpart and marks
every divergence.

```
RevHoles/Graph.lean           resources, causal hypergraphs, forward/backward rules, invariants
RevHoles/Complete.lean        Loop Lemma, Square Property, BTI, WF
RevHoles/NonCooperative.lean  Theorem 5.7.2
RevHoles/Closed.lean          undo lemma for closed edge sets
RevHoles/Cooperative.lean     cooperative semantics, head-closedness of complete derivations
RevHoles/CooperativeFixed.lean repaired rule and its soundness
RevHoles/CooperativeGC.lean   soundness up to garbage, nothing remembered is lost
RevHoles/Progress.lean        concrete edge shapes, progress
RevHoles/Counterexample.lean  Theorem 5.7.3 fails as stated; the repair removes the orphans
RevHoles/Filters.lean         filters ξ, φ; Lemmas 5.4.1 and 5.5.1 fail
RevHoles/Unified.lean         runs, the view, recursive forgetting, both view squares
RevHoles/UnifiedExample.lean  both filter counterexamples are runs
RevHoles/CalculusSyntax.lean  sDπFR: processes, reduction rules, Σ(Ψ), fwd-step
RevHoles/Calculus.lean        every forward step of sDπFR adds a run edge
RevHoles/CalculusExamples.lean the counterexamples are sDπFR reductions
RevHoles/Hygiene.lean         rule `new` is fresh, substitution never captures a name
RevHoles/Adequacy.lean        `Alive` is `Σ(Ψ)`; Theorem 5.7.2 for mixed histories
RevHoles/Readings.lean        where the wording of the thesis matters: "dead", concurrency
```

## Building

```
lake exe cache get
lake build
```

## Next steps

* State and prove the precision result: without redundancy, any sound
  non-cooperative rollback must undo every action that may depend on a hole.
