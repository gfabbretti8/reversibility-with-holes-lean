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
| Square Property (5.7.2) | `square_property` | ✅ proved |
| Backward Transitions are Independent (5.7.3) | `backward_independent` | ✅ proved |
| Well-Foundedness (5.7.4) | `wellFounded_bwd` | ✅ proved |
| **Soundness of the non-cooperative semantics (Thm 5.7.2)** | `nc_sound` | ✅ proved |
| **Soundness of the cooperative semantics (Thm 5.7.3)** | `Counterexample.coop_head_not_sound` | ❌ **false as stated**: counterexample |
| Soundness of a **repaired** cooperative rule | `coop_fixed_sound` | ✅ proved |
| Cooperative soundness **up to garbage** | `coop_sound_mod_garbage` | ✅ proved |
| Undoing a failure **loses nothing remembered** | `undoKill_keeps_remembered` | ✅ proved |
| **Progress**: the rule fires whenever the thesis' conditions hold | `progress` | ✅ proved |
| **Filter `ξ` commutes with `⇝nc` (Lemma 5.4.1)** | `XiCounterexample.xi_square_fails` | ❌ **false**, even with many steps |
| Coherence of `ξ`, and `𝒞(ξ(Ψ)) = ξ(𝒞(Ψ))` (appendix) | `xi_coherence_fails`, `xi_cons_fails` | ❌ false |
| **Filter `φ` commutes with `⇝co` (Lemma 5.5.1)** | `PhiCounterexample.phi_square_fails` | ❌ **false**, even with many steps |
| Repaired filter `ξ⁺` (keeps kills) commutes with `⇝nc` | `xiPlus_square` | ✅ proved |
| Repaired `φ` up to garbage, rule of `CooperativeGC` | `tools/revival_check.py` | ❌ false (revival, 11 edges) |
| Recursive forgetting: sound up to garbage, removes nothing remembered | `coopR_sound_mod_garbage`, `coopR_quiet` | ✅ proved |
| Repaired filter `Φ` commutes with `⇝co` up to garbage | `phiPlus_square` | ✅ proved |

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

We read "`k ∈ e`" in the definition of `𝓕` as `k ∈ e^H`: `𝓕` collects the actions
*performed* by forgotten processes, as in the filter `φ`. Under this reading the
fork `e2` is kept, because its process `κ1` is remembered, so the past of the
live process on `⊥` is intact (`e2_kept`). The orphan `e7` remains
(`coop_head_not_sound`). The literal head ∪ tail reading also removes `e2`,
whose tail holds the forgotten `κ3`, and orphans `e4` as well
(`coop_not_sound`); the tail-only reading orphans `e4`.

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
backward semantics. We first enumerated the reachable graphs over three
locations (`tools/filter_check.py`: up to five edges for `ξ`, 138,088 graphs;
six for `φ`, 2,323,189 graphs), then formalized the smallest counterexamples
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
  (`phi_square_fails`).

Both filters can keep an edge while dropping what it read.

**Repair of `ξ`** (`FiltersRepaired.lean`, `xiPlus_square`, proved). Closing the
filters downward is not enough. What works is never forgetting that a node
died: `ξ⁺` keeps every kill edge and every edge touching an alive location. Then
`Ψ ↜nc Ψ'` implies `ξ⁺(Ψ) ↜nc* ξ⁺(Ψ')`. After `undo-failures`, the filtered graph
may still hold consequences whose link to the failure went through a dropped
edge; ordinary steps remove them, leaves first.

**Repair of `φ`** (`PhiRepaired.lean`, `phiPlus_square`, proved). Keeping kills
and closing `φ` downward is not enough with the rule of `CooperativeGC.lean`. An
11-edge run (`tools/revival_check.py`) shows that undoing a failure can remove
the kill of another node `m` performed by a forgotten process. That *revives* `m`
with work nobody remembers.

* **Rule** `CoopBwdR`, *recursive forgetting*: the removed set contains the kill,
  is closed under consequences, and contains the forgotten work of every node
  whose kill it contains. An edge is forgotten work of `m_g` if it involves a
  process located at `m_g` and no remembered process. The rule is sound up to
  garbage (`coopR_sound_mod_garbage`) and removes nothing remembered
  (`coopR_quiet`).
* **Filter** `Φ`: the least subgraph containing every kill, every edge involving a
  process on an alive location, and every cause of its edges. It keeps every edge
  involving a remembered process (`phiPlus_keeps_remembered`).
* **Reachability** `LReachable`: concrete steps, plus *a process is consumed at
  most once* and *a spawn to a failed node leaves an inert process*. The
  six-edge counterexample meets it (`PhiCounterexample.lreachable`).
* **Theorem** `phiPlus_square`: if `Ψ ↜co Ψ'` then `Φ(Ψ)` reaches in at most one
  step some `H ⊇ Φ(Ψ')` with `H \ Φ(Ψ')` garbage. Garbage cannot be avoided: a
  spawn from a dead node can be forgotten without any rule being able to remove
  it.

## Modelling choices

* A system `Ψ ▷ κ̃ : L` is represented by its causal graph `Ψ`. In every backward
  rule the configuration is determined by the graph.
* The forward semantics is abstracted by invariants every concrete rule
  satisfies (`ValidStep`). Positive results therefore hold for the concrete
  calculus too.
* `Ψ ⊢ n_λ : alive` is read graph-locally: created (or initial), not killed,
  positive incarnation. `Ψ ⊢ n_λ : dead` means a kill edge for `n_λ` exists.
* Deriving causal consistency from the four axioms is the general theorem of
  Lanese, Phillips and Ulidowski (FoSSaCS 2020) and is not re-proved here.

## Layout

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
RevHoles/FiltersRepaired.lean acyclicity; repaired filter ξ⁺ commutes with ↜nc
RevHoles/PhiRepaired.lean     recursive forgetting; repaired filter Φ commutes with ↜co
RevHoles/PhiRepairedExample.lean  the φ counterexample satisfies LReachable
tools/revival_check.py        revival counterexample; check of recursive forgetting
tools/filter_check.py         brute-force check of the filter lemmas on small graphs
```

## Building

```
lake exe cache get
lake build
```

## Next steps

* State and prove the precision result: without redundancy, any sound
  non-cooperative rollback must undo every action that may depend on a hole.
* Prove that recursive forgetting still always fires when the thesis says it
  should (the analogue of progress for `CoopBwdR`).
