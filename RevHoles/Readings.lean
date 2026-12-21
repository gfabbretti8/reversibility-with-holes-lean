import RevHoles.CalculusExamples

/-!
# Two places where the wording of the thesis matters

* `DeadNow`: Chapter 5 never defines `Ψ ⊢ n_λ : dead` for graphs. We read it as
  "`n_λ` was killed" (`Killed`). Read as "`n` is currently dead", that is
  `Σ(Ψ)(n) = −λ`, Theorem 5.7.2 is false (`consNow_unsound`), on a graph of
  sDπFR (`D_sreach`).
* `ThesisSP`: Definition 5.7.2 only looks at locations `n⁺`. If `n⁺` means a
  positive incarnation, two creations of the same location are concurrent, and
  the Square Property fails (`sp_fails`). `ConcurrentFwd` (`Complete.lean`)
  excludes this case.
-/

namespace RevHoles

namespace DeadNow

abbrev I : Set Res := Init botNet [0, 1, 2]
def d1 : Edge := ⟨{.key 0, .loc 0 1, .loc 1 0}, {.key 3, .loc 1 1}⟩
def d2 : Edge := ⟨{.key 1, .loc 0 1, .loc 2 0}, {.key 4, .loc 2 1}⟩
def d3 : Edge := ⟨{.key 3, .loc 1 1}, {.key 5, .key 6}⟩
def d4 : Edge := ⟨{.key 5, .loc 1 1}, {.key 7}⟩
def d5 : Edge := ⟨{.key 7, .loc 2 1}, {.key 8}⟩
def d6 : Edge := ⟨{.key 4, .loc 2 1}, {.key 9, .loc 2 (-1)}⟩
def d7 : Edge := ⟨{.key 2, .loc 0 1, .loc 2 (-1)}, {.key 10, .loc 2 2}⟩
def d8 : Edge := ⟨{.key 6, .loc 1 1}, {.key 11, .loc 1 (-1)}⟩
def D : Graph := {d8, d7, d6, d5, d4, d3, d2, d1}
def N0d : List (ℕ × Item) :=
  [(0, .proc (.create 1 (.par (.spawn 2 .nil) .kill)) 0 1), (1, .proc (.create 2 .kill) 0 1),
   (2, .proc (.create 2 .nil) 0 1)]
theorem D_sreach : InitOK botNet N0d ∧ ∃ N, SReach botNet N0d ⟨D, N⟩ := by
  have h0 : InitOK botNet N0d := by
    refine ⟨by decide, fun p hp => ?_⟩
    simp only [N0d, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact initItem_bot _
  have s1 := SReach.fwd h0 (.init) [(0, .proc (.create 1 (.par (.spawn 2 .nil) .kill)) 0 1)] [3]
    (LStep.createS (g := 0) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have s2 := SReach.fwd h0 s1 [(1, .proc (.create 2 .kill) 0 1)] [4]
    (LStep.createS (g := 0) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have s3 := SReach.fwd h0 s2 [(3, .proc (.par (.spawn 2 .nil) .kill) 1 1)] [5, 6]
    (LStep.fork (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s4 := SReach.fwd h0 s3 [(5, .proc (.spawn 2 .nil) 1 1)] [7]
    (LStep.spawnC (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s5 := SReach.fwd h0 s4 [(7, .smsg 2 .nil)] [8]
    (LStep.spawnS (g := 1) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s6 := SReach.fwd h0 s5 [(4, .proc .kill 2 1)] [9]
    (LStep.kill (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s7 := SReach.fwd h0 s6 [(2, .proc (.create 2 .nil) 0 1)] [10]
    (LStep.createS (g := 1) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have s8 := SReach.fwd h0 s7 [(6, .proc .kill 1 1)] [11]
    (LStep.kill (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨G', N', hG, hs⟩ : ∃ G' N', G' = D ∧ SReach botNet N0d ⟨G', N'⟩ := ⟨_, _, by decide, s8⟩
  subst hG
  exact ⟨h0, N', hs⟩

open Classical in
/-- `𝒞` with "n_l is dead" read as `Σ(Ψ)(n) = -l`. -/
noncomputable def ConsNow (G : Graph) : Graph :=
  G.filter fun e => ∃ n l, 0 < l ∧ NetIs botNet G n (-l) ∧ ∃ a ∈ e.tail, Causes G (Res.loc n l) a

theorem consNow_unsound : ¬ Relation.ReflTransGen (CompleteBwd I) D (D \ ConsNow D) := by
  classical
  have h5 : d5 ∈ ConsNow D := by
    simp only [ConsNow, Finset.mem_filter]
    refine ⟨by decide, 1, 1, by decide, Or.inl ⟨d8, by decide, by decide, fun v hc => ?_⟩,
      .key 8, by decide, ?_⟩
    · obtain ⟨_, d, hd, h1, _⟩ := hc.exists_step1
      exact (by decide : ∀ d ∈ D, Res.loc 1 (-1) ∉ d.head) d hd h1
    · exact .tail (b := .key 7) (.single ⟨d4, by decide, by decide, by decide⟩)
        ⟨d5, by decide, by decide, by decide⟩
  -- d6 is not a consequence of a currently dead location
  have h6 : d6 ∉ ConsNow D := by
    simp only [ConsNow, Finset.mem_filter]
    rintro ⟨-, n, l, hl, hnet, a, ha, hc⟩
    -- walk back from d6: causes are κ4, 2₁, κ1, 0₁, 2₀
    have back : ∀ x y, Step1 D x y → y ∈ ({.key 9, .loc 2 (-1), .key 4, .loc 2 1, .key 1, .loc 0 1, .loc 2 0} : Finset Res) →
        x ∈ ({.key 4, .loc 2 1, .key 1, .loc 0 1, .loc 2 0} : Finset Res) := by
      rintro x y ⟨d, hd, hx, hy⟩ hm
      exact (by decide : ∀ d ∈ D, ∀ x ∈ d.head, ∀ y ∈ d.tail,
        y ∈ ({.key 9, .loc 2 (-1), .key 4, .loc 2 1, .key 1, .loc 0 1, .loc 2 0} : Finset Res) →
        x ∈ ({.key 4, .loc 2 1, .key 1, .loc 0 1, .loc 2 0} : Finset Res)) d hd x hx y hy hm
    have ha' : a ∈ ({.key 9, .loc 2 (-1), .key 4, .loc 2 1, .key 1, .loc 0 1, .loc 2 0} : Finset Res) :=
      (by decide : ∀ a ∈ d6.tail, a ∈ ({.key 9, .loc 2 (-1), .key 4, .loc 2 1, .key 1, .loc 0 1, .loc 2 0} : Finset Res)) a ha
    have hm : Res.loc n l ∈ ({.key 4, .loc 2 1, .key 1, .loc 0 1, .loc 2 0} : Finset Res) := by
      clear ha
      generalize Res.loc n l = r at hc ⊢
      induction hc using Relation.TransGen.head_induction_on with
      | single h => exact back _ _ h ha'
      | head h _ ih =>
        exact back _ _ h ((by decide : ∀ x ∈ ({.key 4, .loc 2 1, .key 1, .loc 0 1, .loc 2 0} : Finset Res),
          x ∈ ({.key 9, .loc 2 (-1), .key 4, .loc 2 1, .key 1, .loc 0 1, .loc 2 0} : Finset Res)) _ ih)
    simp only [Finset.mem_insert, Finset.mem_singleton, Res.loc.injEq, reduceCtorEq, false_or] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- 2₋₁ is not current: it caused 2₂
      rcases hnet with ⟨_, _, _, hnc⟩ | ⟨hno, _⟩
      · exact hnc 2 (.single ⟨d7, by decide, by decide, by decide⟩)
      · exact hno d2 (by decide) 1 (by decide)
    · rcases hnet with ⟨d, hd, h, _⟩ | ⟨_, h⟩
      · exact (by decide : ∀ d ∈ D, Res.loc 0 (-1) ∉ d.tail) d hd h
      · simp [botNet] at h
    · omega
  intro h
  have inv : ∀ H, Relation.ReflTransGen (CompleteBwd I) D H → (d6 ∈ H → d5 ∈ H) := by
    intro H hH
    induction hH with
    | refl => exact fun _ => by decide
    | tail _ hs ih =>
      obtain ⟨e, hu, rfl⟩ := hs
      intro hd6
      have hd6' := Finset.mem_of_mem_erase hd6
      refine Finset.mem_erase.2 ⟨?_, ih hd6'⟩
      rintro rfl
      exact (hu.2.1 2 1 (by decide) (by decide) (fun i hi => by simp [d5] at hi)).2.2
        ⟨by decide, d6, hd6', by decide, by decide⟩
  have := inv _ h (Finset.mem_sdiff.2 ⟨by decide, h6⟩)
  exact (Finset.mem_sdiff.1 this).2 h5



end DeadNow

namespace ThesisSP

abbrev I : Set Res := Init botNet [0, 1]

def c1 : Edge := ⟨{.key 0, .loc 0 1, .loc 1 0}, {.key 2, .loc 1 1}⟩
def c2 : Edge := ⟨{.key 1, .loc 0 1, .loc 1 0}, {.key 3, .loc 1 1}⟩
/-- No conflict in the sense of Def. 5.7.2 (two forward transitions), `n⁺` = positive. -/
def ThesisConcurrent (e₁ e₂ : Edge) : Prop :=
  (∀ κ, ¬ (Res.key κ ∈ e₁.head ∧ Res.key κ ∈ e₂.head)) ∧
  ∀ n l, 0 < l → Res.loc n l ∈ e₁.head → Res.loc n l ∈ e₂.head →
    (∀ i, Res.loc n i ∉ e₁.tail) ∧ ∀ i, Res.loc n i ∉ e₂.tail
theorem sp_fails : ValidStep I ∅ c1 ∧ ValidStep I ∅ c2 ∧ ThesisConcurrent c1 c2 ∧
    ¬ ValidStep I (insert c1 ∅) c2 := by
  refine ⟨⟨by decide, by decide, by decide, readLocsAlive_of_check _ (by decide)⟩,
    ⟨by decide, by decide, by decide, readLocsAlive_of_check _ (by decide)⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro κ ⟨h1, h2⟩; simp [c1, c2] at h1 h2; omega
  · intro n l hl h1 _
    simp only [c1, Finset.mem_insert, Finset.mem_singleton, Res.loc.injEq, reduceCtorEq, false_or] at h1
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · constructor <;> intro i h <;> simp [c1, c2] at h
    · omega
  · intro h
    exact (h.2.2.1 (.loc 1 1) (by decide)).2 ⟨c1, by decide, by decide⟩



end ThesisSP

end RevHoles
