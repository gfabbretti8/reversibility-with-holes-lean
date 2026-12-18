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

## Status

| Result in the thesis | Lean | Status |
|---|---|---|
| Loop Lemma (5.7.1) | `loop_lemma`, `loop_lemma'` | ✅ proved |
| Square Property (5.7.2) | `square_property` | ✅ proved |
| Backward Transitions are Independent (5.7.3) | `backward_independent` | ✅ proved |
| Well-Foundedness (5.7.4) | `wellFounded_bwd` | ✅ proved |
| **Soundness of the non-cooperative semantics (Thm 5.7.2)** | `nc_sound` | ✅ proved |
| **Soundness of the cooperative semantics (Thm 5.7.3)** | `Counterexample.coop_not_sound` | ❌ **false as stated**: counterexample |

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
(`Counterexample.lean`, 10 edges, checked by `decide`).

Every edge of the counterexample is an instance of a concrete `sDπFR` rule. The
counterexample holds whether "`k ∈ e`" in the definition of `𝓕` means head ∪
tail or tail only.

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
RevHoles/Cooperative.lean     cooperative semantics, head-closedness of complete derivations
RevHoles/Counterexample.lean  Theorem 5.7.3 fails as stated
```

## Building

```
lake exe cache get
lake build
```

## Next steps

* Fix the cooperative rule (for example, close `𝓕_{n_λ}` under consequences) and
  prove the repaired version sound.
* State and prove the precision result: without redundancy, any sound
  non-cooperative rollback must undo every action that may depend on a hole.
* Formalize the filters `ξ`, `φ` and the commuting squares (Lemmas 5.4.1, 5.5.1).
