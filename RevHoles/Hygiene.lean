import RevHoles.CalculusExamples

/-!
# No name is ever captured

`Proc.subst` does not rename bound names. This is harmless when the free names
of the initial system are disjoint from its bound names (`Hygienic`), which
α-conversion always allows: `SReach.hygienic` shows that the property holds in
every reachable system, so a substituted name never meets its own binder.
-/

namespace RevHoles

/-- Free names. -/
def Proc.fn : Proc → Set ℕ
  | .nil => ∅
  | .out x v P => {y | y = x ∨ y ∈ v ∨ y ∈ P.fn}
  | .inp x u P => {y | y = x ∨ (y ∈ P.fn ∧ y ∉ u)}
  | .bang x u P => {y | y = x ∨ (y ∈ P.fn ∧ y ∉ u)}
  | .nu w P => {y | y ∈ P.fn ∧ y ≠ w}
  | .ite r s P Q => {y | y = r ∨ y = s ∨ y ∈ P.fn ∨ y ∈ Q.fn}
  | .par P Q => {y | y ∈ P.fn ∨ y ∈ Q.fn}
  | .spawn n P => {y | y = n ∨ y ∈ P.fn}
  | .kill => ∅
  | .create n P => {y | y = n ∨ y ∈ P.fn}

/-- Bound names. -/
def Proc.bn : Proc → Set ℕ
  | .nil => ∅
  | .out _ _ P => P.bn
  | .inp _ u P => {y | y ∈ u ∨ y ∈ P.bn}
  | .bang _ u P => {y | y ∈ u ∨ y ∈ P.bn}
  | .nu w P => {y | y = w ∨ y ∈ P.bn}
  | .ite _ _ P Q => {y | y ∈ P.bn ∨ y ∈ Q.bn}
  | .par P Q => {y | y ∈ P.bn ∨ y ∈ Q.bn}
  | .spawn _ P => P.bn
  | .kill => ∅
  | .create _ P => P.bn

/-- Free names of an item. -/
def Item.fn : Item → Set ℕ
  | .proc P n _ => {y | y = n ∨ y ∈ P.fn}
  | .smsg m P => {y | y = m ∨ y ∈ P.fn}
  | .emsg => ∅

/-- Bound names of an item. -/
def Item.bn : Item → Set ℕ
  | .proc P _ _ => P.bn
  | .smsg _ P => P.bn
  | .emsg => ∅

lemma Proc.bn_names {P : Proc} {y : ℕ} (h : y ∈ P.bn) : y ∈ P.names := by
  induction P <;> simp_all [Proc.bn, Proc.names] <;> tauto

lemma Item.bn_names {it : Item} {y : ℕ} (h : y ∈ it.bn) : y ∈ it.names := by
  cases it with
  | proc P n l => exact List.mem_cons_of_mem _ (Proc.bn_names h)
  | smsg m P => exact List.mem_cons_of_mem _ (Proc.bn_names h)
  | emsg => exact h.elim

/-- Substitution leaves the binders alone. -/
lemma Proc.bn_subst (P : Proc) : ∀ σ, (P.subst σ).bn = P.bn := by
  induction P <;> intro σ <;> simp_all [Proc.bn, Proc.subst]

/-- A free name of `Pσ` is the image of a free name of `P`. -/
lemma Proc.fn_subst (P : Proc) : ∀ σ y, y ∈ (P.subst σ).fn → ∃ z ∈ P.fn, σ z = y := by
  induction P with
  | nil => intro σ y h; exact h.elim
  | kill => intro σ y h; exact h.elim
  | out x v P ih =>
    rintro σ y (rfl | h | h)
    · exact ⟨x, Or.inl rfl, rfl⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
      exact ⟨z, Or.inr (Or.inl hz), rfl⟩
    · obtain ⟨z, hz, h⟩ := ih σ y h
      exact ⟨z, Or.inr (Or.inr hz), h⟩
  | inp x u P ih =>
    rintro σ y (rfl | ⟨h, hu⟩)
    · exact ⟨x, Or.inl rfl, rfl⟩
    · obtain ⟨z, hz, h⟩ := ih _ y h
      split_ifs at h with hzu
      · exact absurd (h ▸ hzu) hu
      · exact ⟨z, Or.inr ⟨hz, hzu⟩, h⟩
  | bang x u P ih =>
    rintro σ y (rfl | ⟨h, hu⟩)
    · exact ⟨x, Or.inl rfl, rfl⟩
    · obtain ⟨z, hz, h⟩ := ih _ y h
      split_ifs at h with hzu
      · exact absurd (h ▸ hzu) hu
      · exact ⟨z, Or.inr ⟨hz, hzu⟩, h⟩
  | nu w P ih =>
    rintro σ y ⟨h, hw⟩
    obtain ⟨z, hz, h⟩ := ih _ y h
    split_ifs at h with hzw
    · exact absurd (h ▸ hzw) hw
    · exact ⟨z, ⟨hz, hzw⟩, h⟩
  | ite r s P Q ihP ihQ =>
    rintro σ y (rfl | rfl | h | h)
    · exact ⟨r, Or.inl rfl, rfl⟩
    · exact ⟨s, Or.inr (Or.inl rfl), rfl⟩
    · obtain ⟨z, hz, h⟩ := ihP σ y h
      exact ⟨z, Or.inr (Or.inr (Or.inl hz)), h⟩
    · obtain ⟨z, hz, h⟩ := ihQ σ y h
      exact ⟨z, Or.inr (Or.inr (Or.inr hz)), h⟩
  | par P Q ihP ihQ =>
    rintro σ y (h | h)
    · obtain ⟨z, hz, h⟩ := ihP σ y h
      exact ⟨z, Or.inl hz, h⟩
    · obtain ⟨z, hz, h⟩ := ihQ σ y h
      exact ⟨z, Or.inr hz, h⟩
  | spawn n P ih =>
    rintro σ y (rfl | h)
    · exact ⟨n, Or.inl rfl, rfl⟩
    · obtain ⟨z, hz, h⟩ := ih σ y h
      exact ⟨z, Or.inr hz, h⟩
  | create n P ih =>
    rintro σ y (rfl | h)
    · exact ⟨n, Or.inl rfl, rfl⟩
    · obtain ⟨z, hz, h⟩ := ih σ y h
      exact ⟨z, Or.inr hz, h⟩

lemma subFor_cases : ∀ (u v : List ℕ), v.length = u.length → ∀ z,
    subFor u v z ∈ v ∨ (z ∉ u ∧ subFor u v z = z)
  | [], [], _, z => Or.inr ⟨by simp, rfl⟩
  | a :: us, b :: vs, h, z => by
    by_cases hz : z = a
    · left; simp [subFor, hz]
    · rcases subFor_cases us vs (by simpa using h) z with h' | ⟨h1, h2⟩
      · left; simp [subFor, hz, h']
      · right; simp [subFor, hz, h1, h2]

/-- A step creates no bound name, and its free names are old or fresh. -/
lemma LStep.names {net : ℕ → ℤ → Prop} {fr : ℕ → Prop} {Ls L' : List Item} {R W : Finset Res}
    (h : LStep net fr Ls R W L') : ∀ it ∈ L',
      (∀ y ∈ it.bn, ∃ i ∈ Ls, y ∈ i.bn) ∧ (∀ y ∈ it.fn, fr y ∨ ∃ i ∈ Ls, y ∈ i.fn) := by
  cases h with
  | @msg x n v u P Q l _ _ hlen =>
    intro it hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl
    · refine ⟨fun y hy => ⟨.proc (.inp x u P) n l, by simp, ?_⟩, ?_⟩
      · simp only [Item.bn, Proc.bn_subst] at hy
        exact Or.inr hy
      · rintro y (rfl | hy)
        · exact Or.inr ⟨.proc (.out x v Q) y l, by simp, Or.inl rfl⟩
        · obtain ⟨z, hz, rfl⟩ := Proc.fn_subst _ _ _ hy
          rcases subFor_cases u v hlen z with h | ⟨h1, h2⟩
          · exact Or.inr ⟨.proc (.out x v Q) n l, by simp, Or.inr (Or.inr (Or.inl h))⟩
          · rw [h2]
            exact Or.inr ⟨.proc (.inp x u P) n l, by simp, Or.inr (Or.inr ⟨hz, h1⟩)⟩
    · refine ⟨fun y hy => ⟨.proc (.out x v Q) n l, by simp, hy⟩, ?_⟩
      rintro y (rfl | hy)
      · exact Or.inr ⟨.proc (.out x v Q) y l, by simp, Or.inl rfl⟩
      · exact Or.inr ⟨.proc (.out x v Q) n l, by simp, Or.inr (Or.inr (Or.inr hy))⟩
  | @new w w' n P l _ _ hf =>
    intro it hit
    rw [List.mem_singleton] at hit
    subst hit
    refine ⟨fun y hy => ⟨_, List.mem_singleton.2 rfl, ?_⟩, ?_⟩
    · simp only [Item.bn, Proc.bn_subst] at hy
      exact Or.inr hy
    · rintro y (rfl | hy)
      · exact Or.inr ⟨_, List.mem_singleton.2 rfl, Or.inl rfl⟩
      · obtain ⟨z, hz, h⟩ := Proc.fn_subst _ _ _ hy
        split_ifs at h with hzw
        · exact Or.inl (h ▸ hf)
        · exact Or.inr ⟨_, List.mem_singleton.2 rfl, Or.inr ⟨h ▸ hz, h ▸ hzw⟩⟩
  | _ => simp [Item.bn, Item.fn, Proc.bn, Proc.fn] <;> tauto

/-- No name is both free and bound in the configuration. -/
def Hygienic (N : List (ℕ × Item)) : Prop :=
  ∀ p ∈ N, ∀ q ∈ N, ∀ y ∈ p.2.fn, y ∉ q.2.bn

/-- **No capture.** Hygiene is preserved by every reduction. -/
theorem SReach.hygienic {net₀ : ℕ → ℤ} {N₀ : List (ℕ × Item)} (h0 : Hygienic N₀) {S : Sys}
    (h : SReach net₀ N₀ S) : Hygienic S.N := by
  induction h with
  | init => exact h0
  | @step S S' hS hf ih =>
    clear hS
    obtain ⟨hsub, -, hl, -, -, -⟩ := hf
    rename_i G N L R W L' ks
    have old : ∀ i ∈ L.map Prod.snd, ∃ p ∈ N, p.2 = i := fun i hi => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
      exact ⟨p, hsub.subset hp, rfl⟩
    have hb : ∀ q ∈ N ++ ks.zip L', ∀ y ∈ q.2.bn, ∃ p ∈ N, y ∈ p.2.bn := by
      intro q hq y hy
      rcases List.mem_append.1 hq with hq | hq
      · exact ⟨q, hq, hy⟩
      · obtain ⟨i, hi, hy⟩ := (hl.names q.2 (List.of_mem_zip hq).2).1 y hy
        obtain ⟨p, hp, rfl⟩ := old i hi
        exact ⟨p, hp, hy⟩
    intro p hp q hq y hy hyb
    obtain ⟨q', hq', hyb⟩ := hb q hq y hyb
    rcases List.mem_append.1 hp with hp | hp
    · exact ih p hp q' hq' y hy hyb
    · rcases (hl.names p.2 (List.of_mem_zip hp).2).2 y hy with hf | ⟨i, hi, hy⟩
      · exact hf.1 q' hq' (Item.bn_names hyb)
      · obtain ⟨p', hp', rfl⟩ := old i hi
        exact ih p' hp' q' hq' y hy hyb

/-! ## A restricted location is new

`κ0` creates and kills location 1; `κ1` is `νn.create n.0`, whose bound name is
written `1` as well. Rule `new` picks a fresh name, so `κ1` creates a location
that never existed: it reads `2₀`, not the failure `1₋₁`. -/

namespace NuExample

def N0 : List (ℕ × Item) :=
  [(0, .proc (.create 1 .kill) 0 1), (1, .proc (.nu 1 (.create 1 .nil)) 0 1)]

theorem nu_creates_new : InitOK botNet N0 ∧ ∃ N G, SReach botNet N0 ⟨G, N⟩ ∧
    (⟨{.key 4, .loc 0 1, .loc 2 0}, {.key 5, .loc 2 1}⟩ : Edge) ∈ G := by
  have h0 : InitOK botNet N0 := by
    refine ⟨by decide, fun p hp => ?_⟩
    simp only [N0, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact initItem_bot _
  have s1 := SReach.fwd h0 (.init) [(0, .proc (.create 1 .kill) 0 1)] [2]
    (LStep.createS (g := 0) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have s2 := SReach.fwd h0 s1 [(2, .proc .kill 1 (0 + 1))] [3]
    (LStep.kill (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have s3 := SReach.fwd h0 s2 [(1, .proc (.nu 1 (.create 1 .nil)) 0 1)] [4]
    (LStep.new (w' := 2) (by decide) (by decide) (by decide)) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have s4 := SReach.fwd h0 s3 [(4, .proc (.create 2 .nil) 0 1)] [5]
    (LStep.createS (g := 0) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨h0, _, _, s4, by decide⟩

/-- The old formalization let the bound name `1` collide with location 1. -/
theorem one_not_fresh {G : Graph} : ¬ FreshName botNet G N0 1 := fun h =>
  h.1 (0, .proc (.create 1 .kill) 0 1) (by simp [N0]) (by simp [Item.names, Proc.names])

end NuExample

end RevHoles
