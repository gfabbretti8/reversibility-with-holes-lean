import RevHoles.Graph

/-!
# The forward semantics of sDπFR

This file transcribes the calculus of Chapter 5: processes and configurations
(`calculus.tex`), the reduction rules (Figure "Reduction Rules"), and the
common forward reversible semantics (`fwd-rev.tex`, rule `fwd-step`).

What is modelled as in the thesis:

* processes `0`, `x⟨ũ⟩.P`, `x(ṽ).P`, `!x(ṽ).P`, `νw P`, `if r = s then P else Q`,
  `P | Q`, `spawn(n, P)`, `kill`, `create(n, P)`;
* configuration items: located processes, spawn messages `⟨m, P⟩` and empty
  spawn messages `⟨0⟩`, each tagged with a key;
* the ten reduction rules with their read/written resources `R`, `W`;
* `fwd-step`: the reducing processes are active, the new keys are fresh, the
  added edge is `(R ∪ κ̃, W ∪ κ̃')`, and the old processes stay in the
  configuration;
* the network of a graph, `Σ(Ψ)`.

What is simplified, and why it does not affect the edges:

* a configuration is a list of keyed items; picking any sub-multiset of it
  (`List.Subperm`) stands for the rules `par` and `str`;
* systems carry no restrictions `νu.S`: rule `new` replaces the bound name by a
  fresh one (`FreshName`), which is what scope extrusion up to α-conversion
  does. This matters for the edges, because `ν` also binds location names;
* substitution does not rename bound names. No name is ever captured when the
  free and bound names of the initial system are disjoint
  (`SReach.hygienic` in `Hygiene.lean`), which α-conversion always allows;
* `if` has no reduction rule in the thesis, so here it never reduces.

Two choices fill gaps in the thesis:

* `Σ(Ψ)` reads only the tails of `Ψ`, so `Σ(∅)` is empty and no location,
  `⊥` included, would ever be alive. We start from an initial network `net₀`,
  such as the thesis' `0̂` (Chapter 4), which is `botNet`;
  `Σ(Ψ)` agrees with the thesis on every location that `Ψ` writes.
* `create-s` asks `Σ(m) = −γ` with `m` dead. For a location that never existed
  `Σ(m) = 0`. The thesis says the rule creates "or reactivates" a location, so
  we accept `γ ≥ 0`: the first creation reads `m₀`.
-/

namespace RevHoles

/-! ## Syntax -/

/-- Processes of sDπFR. Names (channels and locations) are natural numbers. -/
inductive Proc where
  | nil
  | out (x : ℕ) (v : List ℕ) (P : Proc)
  | inp (x : ℕ) (u : List ℕ) (P : Proc)
  | bang (x : ℕ) (u : List ℕ) (P : Proc)
  | nu (w : ℕ) (P : Proc)
  | ite (r s : ℕ) (P Q : Proc)
  | par (P Q : Proc)
  | spawn (n : ℕ) (P : Proc)
  | kill
  | create (n : ℕ) (P : Proc)
  deriving DecidableEq

/-- `ṽ/ũ` as a function on names. -/
def subFor : List ℕ → List ℕ → ℕ → ℕ
  | u :: us, v :: vs, y => if y = u then v else subFor us vs y
  | _, _, y => y

/-- Substitution of free names; binders shadow, bound names are not renamed. -/
def Proc.subst (σ : ℕ → ℕ) : Proc → Proc
  | .nil => .nil
  | .out x v P => .out (σ x) (v.map σ) (P.subst σ)
  | .inp x u P => .inp (σ x) u (P.subst fun y => if y ∈ u then y else σ y)
  | .bang x u P => .bang (σ x) u (P.subst fun y => if y ∈ u then y else σ y)
  | .nu w P => .nu w (P.subst fun y => if y = w then y else σ y)
  | .ite r s P Q => .ite (σ r) (σ s) (P.subst σ) (Q.subst σ)
  | .par P Q => .par (P.subst σ) (Q.subst σ)
  | .spawn n P => .spawn (σ n) (P.subst σ)
  | .kill => .kill
  | .create n P => .create (σ n) (P.subst σ)

/-- Configuration items: `⌊P⌋_{n_λ}`, the spawn message `⟨m, P⟩`, and the empty
spawn message `⟨0⟩`. -/
inductive Item where
  | proc (P : Proc) (n : ℕ) (l : ℤ)
  | smsg (m : ℕ) (P : Proc)
  | emsg
  deriving DecidableEq

/-- All the names of a process, free or bound. -/
def Proc.names : Proc → List ℕ
  | .nil => []
  | .out x v P => x :: v ++ P.names
  | .inp x u P => x :: u ++ P.names
  | .bang x u P => x :: u ++ P.names
  | .nu w P => w :: P.names
  | .ite r s P Q => r :: s :: P.names ++ Q.names
  | .par P Q => P.names ++ Q.names
  | .spawn n P => n :: P.names
  | .kill => []
  | .create n P => n :: P.names

/-- All the names of an item. -/
def Item.names : Item → List ℕ
  | .proc P n _ => n :: P.names
  | .smsg m P => m :: P.names
  | .emsg => []

/-! ## Reduction rules

`LStep net fr L R W L'`: the items `L` reduce to `L'`, reading `R` and writing `W`,
on a network in which location `n` has incarnation `v` iff `net n v`, and where
`fr w` says that the name `w` is fresh (used by rule `new` only). The
thesis' standing assumption `Σ ⊢ n_λ : alive` is `net n λ ∧ 0 < λ`. -/
inductive LStep (net : ℕ → ℤ → Prop) (fr : ℕ → Prop) :
    List Item → Finset Res → Finset Res → List Item → Prop
  | msg {x n : ℕ} {v u : List ℕ} {P Q : Proc} {l : ℤ} : net n l → 0 < l → v.length = u.length →
      LStep net fr [.proc (.out x v Q) n l, .proc (.inp x u P) n l] {.loc n l} ∅
        [.proc (P.subst (subFor u v)) n l, .proc Q n l]
  | bang {x n : ℕ} {u : List ℕ} {P : Proc} {l : ℤ} : net n l → 0 < l →
      LStep net fr [.proc (.bang x u P) n l] {.loc n l} ∅
        [.proc (.inp x u (.par P (.bang x u P))) n l]
  | new {w w' n : ℕ} {P : Proc} {l : ℤ} : net n l → 0 < l → fr w' →
      LStep net fr [.proc (.nu w P) n l] {.loc n l} ∅
        [.proc (P.subst fun y => if y = w then w' else y) n l]
  | fork {n : ℕ} {P Q : Proc} {l : ℤ} : net n l → 0 < l →
      LStep net fr [.proc (.par P Q) n l] {.loc n l} ∅ [.proc P n l, .proc Q n l]
  | spawnC {m n : ℕ} {P : Proc} {l : ℤ} : net n l → 0 < l →
      LStep net fr [.proc (.spawn m P) n l] {.loc n l} ∅ [.smsg m P]
  | spawnF {m : ℕ} {P : Proc} :
      LStep net fr [.smsg m P] ∅ ∅ [.emsg]
  | spawnS {m : ℕ} {P : Proc} {g : ℤ} : net m g → 0 < g →
      LStep net fr [.smsg m P] {.loc m g} ∅ [.proc P m g]
  | kill {n : ℕ} {l : ℤ} : net n l → 0 < l →
      LStep net fr [.proc .kill n l] {.loc n l} {.loc n (-l)} [.proc .nil n l]
  | createS {m n : ℕ} {P : Proc} {l g : ℤ} : net n l → 0 < l → net m (-g) → 0 ≤ g →
      LStep net fr [.proc (.create m P) n l] {.loc n l, .loc m (-g)} {.loc m (g + 1)}
        [.proc P m (g + 1)]
  | createF {m n : ℕ} {P : Proc} {l : ℤ} : net n l → 0 < l →
      LStep net fr [.proc (.create m P) n l] {.loc n l} ∅ [.proc .nil n l]

/-! ## The network of a causal graph -/

/-- `Σ(Ψ)(n) = v`: `n_v` is written by an edge of `Ψ` and causes no other
incarnation of `n` (the thesis' definition), or `Ψ` never writes `n` and the
initial network says `v`. -/
def NetIs (net₀ : ℕ → ℤ) (G : Graph) (n : ℕ) (v : ℤ) : Prop :=
  (∃ e ∈ G, Res.loc n v ∈ e.tail ∧ ∀ v', ¬ Causes G (.loc n v) (.loc n v')) ∨
    ((∀ e ∈ G, ∀ i, Res.loc n i ∉ e.tail) ∧ net₀ n = v)

/-- A decidable description of the current incarnation: written by an edge, and
not read by an edge that writes another incarnation of `n`. On reachable
systems it coincides with `NetIs` (`SInv.cur`). -/
def Cur (net₀ : ℕ → ℤ) (G : Graph) (n : ℕ) (v : ℤ) : Prop :=
  (∃ e ∈ G, Res.loc n v ∈ e.tail ∧
      ∀ d ∈ G, Res.loc n v ∈ d.head → ∀ r ∈ d.tail, r.locName ≠ some n) ∨
    ((∀ e ∈ G, ∀ r ∈ e.tail, r.locName ≠ some n) ∧ net₀ n = v)

instance (net₀ : ℕ → ℤ) (G : Graph) (n : ℕ) (v : ℤ) : Decidable (Cur net₀ G n v) := by
  unfold Cur; infer_instance

/-! ## Reversible systems and `fwd-step` -/

/-- A reversible system `Ψ ▷ N`, with `N` a list of keyed items. -/
structure Sys where
  G : Graph
  N : List (ℕ × Item)

/-- The keys of a list of keyed items, as resources. -/
def keysF (L : List (ℕ × Item)) : Finset Res := (L.map fun p => Res.key p.1).toFinset

/-- The edge `(R ∪ κ̃, W ∪ κ̃')` of rule `fwd-step`. -/
def mkEdge (L : List (ℕ × Item)) (R : Finset Res) (ks : List ℕ) (W : Finset Res) : Edge :=
  ⟨keysF L ∪ R, (ks.map Res.key).toFinset ∪ W⟩

/-- `w` is fresh for `Ψ ▷ N`: it occurs in no item (free or bound), no edge
mentions it as a location, and the initial network has no location `w`. This is
the side condition `u ∉ fn(Υ) ∪ {n, λ}` of rule `new` together with that of
`par`, which protects the names of the idle components. -/
def FreshName (net₀ : ℕ → ℤ) (G : Graph) (N : List (ℕ × Item)) (w : ℕ) : Prop :=
  (∀ p ∈ N, w ∉ p.2.names) ∧
    (∀ e ∈ G, ∀ r ∈ e.head ∪ e.tail, r.locName ≠ some w) ∧ net₀ w = 0

instance (net₀ : ℕ → ℤ) (G : Graph) (N : List (ℕ × Item)) (w : ℕ) :
    Decidable (FreshName net₀ G N w) := by
  unfold FreshName; infer_instance

/-- Rule `fwd-step`, closed under `par` and `str`. -/
inductive SFwd (net₀ : ℕ → ℤ) : Sys → Sys → Prop
  | step {G : Graph} {N L : List (ℕ × Item)} {R W : Finset Res} {L' : List Item}
      {ks : List ℕ} :
      L.Subperm N →
      (∀ p ∈ L, ∀ b, ¬ Causes G (.key p.1) b) →
      LStep (NetIs net₀ G) (FreshName net₀ G N) (L.map Prod.snd) R W L' →
      ks.Nodup → ks.length = L'.length →
      (∀ κ ∈ ks, κ ∉ N.map Prod.fst ∧ ∀ e ∈ G, Res.key κ ∉ e.head ∪ e.tail) →
      SFwd net₀ ⟨G, N⟩ ⟨insert (mkEdge L R ks W) G, N ++ ks.zip L'⟩

/-- Initial resources: the keys of the initial processes, and the incarnation
`net₀ n` of every location. -/
def Init (net₀ : ℕ → ℤ) (K : List ℕ) : Set Res :=
  {r | match r with
    | .key κ => κ ∈ K
    | .loc n v => net₀ n = v}

instance (net₀ : ℕ → ℤ) (K : List ℕ) : DecidablePred (· ∈ Init net₀ K) := fun r =>
  match r with
  | .key κ => inferInstanceAs (Decidable (κ ∈ K))
  | .loc n v => inferInstanceAs (Decidable (net₀ n = v))

/-- An item of a well-formed initial system: a process on an alive location, or
a spawn message. (The thesis puts every initial process on `⊥`; this allows
any initially alive location.) -/
def InitItem (net₀ : ℕ → ℤ) (it : Item) : Prop :=
  (∃ P n, it = .proc P n (net₀ n) ∧ 0 < net₀ n) ∨ (∃ m P, it = .smsg m P) ∨ it = .emsg

/-- Well-formed initial configurations: distinct keys, initial items. -/
def InitOK (net₀ : ℕ → ℤ) (N₀ : List (ℕ × Item)) : Prop :=
  (N₀.map Prod.fst).Nodup ∧ ∀ p ∈ N₀, InitItem net₀ p.2

/-- The initial network of the examples: `⊥ = 0` is alive at incarnation 1, and
no other location exists yet (`Σ(m) = 0`). -/
def botNet (n : ℕ) : ℤ := if n = 0 then 1 else 0

/-- Systems reachable by `fwd-step` from `∅ ▷ N₀`. -/
inductive SReach (net₀ : ℕ → ℤ) (N₀ : List (ℕ × Item)) : Sys → Prop
  | init : SReach net₀ N₀ ⟨∅, N₀⟩
  | step {S S' : Sys} : SReach net₀ N₀ S → SFwd net₀ S S' → SReach net₀ N₀ S'

end RevHoles
