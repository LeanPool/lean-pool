/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75ScheduleStep

/-!
Choose increasing bounded lists cₙ, n < ω, exhausting the two objects; include b, the prescribed
initial data, and exhaustions of every vertex by smaller strong submodels. The construction
therefore continues in both directions and its union is an onto structural isomorphism.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

open Classical in
/-- Cast an edge across an equality of its source vertex. -/
theorem edge_cast {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {sys : SystemObject K S} {o : Occurrence K S sys} {i j : S.Vertex}
    (hk : o.1 = i) (hs : S.specified i j) :
    sys.edge hs (cast (congrArg (fun w => (sys.obj w).carrier) hk) o.2) =
      sys.edge (hk.symm ▸ hs) o.2 := by
  rcases o with ⟨v, x⟩
  dsimp at hk
  cases hk
  exact congrArg (fun h => sys.edge h x) (Subsingleton.elim _ _)

open Classical in
/-- Cast an edge on the second object across the vertex identification and the target vertex. -/
theorem edge_cast₂ {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {sys₂ : SystemObject K S} {v v₂ i j : S.Vertex} {y : (sys₂.obj v₂).carrier}
    (hv : v = v₂) (hk : v = i) (hs : S.specified i j) :
    sys₂.edge hs
        (cast (congrArg (fun w => (sys₂.obj w).carrier) (hv.symm.trans hk)) y) =
      sys₂.edge (hv ▸ (hk.symm ▸ hs)) y := by
  cases hk
  cases hv
  exact congrArg (fun h => sys₂.edge h y) (Subsingleton.elim _ _)

open Classical in
/-- One finite stage of a match schedule. -/
structure ScheduleRow {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible)
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂)) where
  /-- The type of positions in the scheduled comparison row. -/
  ι : Type u
  /-- The row's occurrences in the first model. -/
  c : ι → Occurrence K S (W.asSystem hμ Y)
  /-- The corresponding occurrences in the second model. -/
  c₂ : ι → Occurrence K S (W.asSystem hμ Y₂)
  cardι : #ι < μ
  gal : SameGaloisType (asTuple incl hincl (seqJoint b c))
    (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _)

open Classical in
/-- What one stage adds to the previous list. -/
structure StageStep {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible)
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
    (prev next : ScheduleRow W hμ incl hincl incl₂ hincl₂ b b₂)
    {κX κY κ₂ : Type u}
    (p : κX → Occurrence K S (W.asSystem hμ X))
    (d : κY → Occurrence K S (W.asSystem hμ Y))
    (d₂ : κ₂ → Occurrence K S (W.asSystem hμ Y₂)) where
  /-- The map identifying positions in the previous row with their extensions in the next row. -/
  embed : prev.ι → next.ι
  embed_c : ∀ i, next.c (embed i) = prev.c i
  embed_c₂ : ∀ i, next.c₂ (embed i) = prev.c₂ i
  hitX : ∀ i, ∃ j,
    next.c j = ⟨(p i).1, incl.onVertex (p i).1 (p i).2⟩ ∧
    next.c₂ j = ⟨(p i).1, incl₂.onVertex (p i).1 (p i).2⟩
  hitY : ∀ i, ∃ j, next.c j = d i
  hitY₂ : ∀ i, ∃ j, next.c₂ j = d₂ i
  hitE : ∀ (k : bIdx ⊕ prev.ι) {j : S.Vertex}
      (hs : S.specified (seqJoint b prev.c k).1 j),
      ∃ t,
        next.c t = ⟨j, (W.asSystem hμ Y).edge hs (seqJoint b prev.c k).2⟩ ∧
        next.c₂ t = ⟨j, (W.asSystem hμ Y₂).edge
          ((sameGalois_vertex incl hincl incl₂ hincl₂ (seqJoint b prev.c) (seqJoint b₂ prev.c₂)
            prev.gal k) ▸ hs)
          (seqJoint b₂ prev.c₂ k).2⟩

open Classical in
theorem infra_75_match_schedule {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (_hW : IsWorkingPackage W)
    (T : Set Cardinal.{u}) (hT : EligibleSubclass W.eligible T)
    (hcof : ∀ μ, μ ∈ T → Ordinal.cof μ.ord = ℵ₀)
    (hforth : ForthStep W T hT) (hback : BackStep W T hT)
    {μ : Cardinal.{u}} (hμT : μ ∈ T)
    {X Y Y₂ : W.Object μ (EligibleSubclass.mem_source hT hμT)}
    (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem _ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
    (_hb : #bIdx < μ)
    (hAll : AllDominated incl hincl bIdx b)
    (hAll₂ : AllDominated incl₂ hincl₂ bIdx b₂)
    (hGal : SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
      (Equiv.refl bIdx) (Equiv.refl bIdx)) :
    Nonempty (MatchSchedule W incl hincl incl₂ hincl₂ b b₂) := by
  let hμ : μ ∈ W.eligible := EligibleSubclass.mem_source hT hμT
  have hinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hcofμ : Ordinal.cof μ.ord = ℵ₀ := hcof μ hμT
  have hOccX : #(Occurrence K S (W.asSystem hμ X)) ≤ μ :=
    infra_75_occ_le W hμ hinf X
  have hOccY : #(Occurrence K S (W.asSystem hμ Y)) ≤ μ :=
    infra_75_occ_le W hμ hinf Y
  have hOccY₂ : #(Occurrence K S (W.asSystem hμ Y₂)) ≤ μ :=
    infra_75_occ_le W hμ hinf Y₂
  obtain ⟨AX, hAXcard, _, hAXcov⟩ := infra_75_exhaust hOccX hinf hcofμ
  obtain ⟨AY, hAYcard, _, hAYcov⟩ := infra_75_exhaust hOccY hinf hcofμ
  obtain ⟨AY₂, hAY₂card, _, hAY₂cov⟩ := infra_75_exhaust hOccY₂ hinf hcofμ
  let c0 : PEmpty.{u + 1} → Occurrence K S (W.asSystem hμ Y) :=
    fun i => IsEmpty.elim inferInstance i
  let c0₂ : PEmpty.{u + 1} → Occurrence K S (W.asSystem hμ Y₂) :=
    fun i => IsEmpty.elim inferInstance i
  have hgal0 :=
    sameGalois_pad_empty W incl hincl incl₂ hincl₂ b b₂ hGal (κ := PEmpty.{u + 1})
  have hcard0 : #(PEmpty.{u + 1}) < μ := by
    have h0 : #(PEmpty.{u + 1}) = 0 := Cardinal.mk_eq_zero_iff.mpr inferInstance
    simpa [h0] using (Cardinal.aleph0_pos.trans_le hinf)
  let start : ScheduleRow W hμ incl hincl incl₂ hincl₂ b b₂ :=
    { ι := PEmpty.{u + 1}, c := c0, c₂ := c0₂, cardι := hcard0, gal := hgal0 }
  have build (prev : ScheduleRow W hμ incl hincl incl₂ hincl₂ b b₂) (n : ℕ) :
      ∃ next : ScheduleRow W hμ incl hincl incl₂ hincl₂ b b₂,
        Nonempty (StageStep W hμ incl hincl incl₂ hincl₂ b b₂ prev next
          (fun i : ↥(AX n) => (i : Occurrence K S (W.asSystem hμ X)))
          (fun i : ↥(AY n) => (i : Occurrence K S (W.asSystem hμ Y)))
          (fun i : ↥(AY₂ n) => (i : Occurrence K S (W.asSystem hμ Y₂)))) := by
    have hstage :=
      infra_75_one_stage W T hT hforth hback hμT hinf incl hincl incl₂ hincl₂ b b₂ _hb
        hAll hAll₂ hGal prev.c prev.c₂ prev.cardι prev.gal
        (fun i : ↥(AX n) => (i : Occurrence K S (W.asSystem hμ X))) (hAXcard n)
        (fun i : ↥(AY n) => (i : Occurrence K S (W.asSystem hμ Y))) (hAYcard n)
        (fun i : ↥(AY₂ n) => (i : Occurrence K S (W.asSystem hμ Y₂))) (hAY₂card n)
    obtain ⟨ι', c', c₂', hcard, hgal, embed, hembed, hX, hY, hY₂, hE⟩ := hstage
    refine ⟨⟨ι', c', c₂', hcard, hgal⟩, ⟨embed, ?_, ?_, hX, hY, hY₂, hE⟩⟩
    · intro i
      exact (hembed i).1
    · intro i
      exact (hembed i).2
  let stages : ℕ → ScheduleRow W hμ incl hincl incl₂ hincl₂ b b₂ :=
    Nat.rec start (fun n prev => Classical.choose (build prev n))
  have stages_succ (n : ℕ) :
      stages (n + 1) = Classical.choose (build (stages n) n) := by
    simp [stages]
  have spec (n : ℕ) : Nonempty (StageStep W hμ incl hincl incl₂ hincl₂ b b₂
      (stages n) (stages (n + 1))
      (fun i : ↥(AX n) => (i : Occurrence K S (W.asSystem hμ X)))
      (fun i : ↥(AY n) => (i : Occurrence K S (W.asSystem hμ Y)))
      (fun i : ↥(AY₂ n) => (i : Occurrence K S (W.asSystem hμ Y₂)))) := by
    have h := Classical.choose_spec (build (stages n) n)
    rw [← stages_succ n] at h
    exact h
  let link (n : ℕ) := Classical.choice (spec n)
  refine ⟨{
    γ := fun n => (stages n).ι
    c := fun n => (stages n).c
    c₂ := fun n => (stages n).c₂
    preserve := ?_
    gal := fun n => (stages n).gal
    coverY := ?_
    coverY₂ := ?_
    coverX := ?_
    edge := ?_
  }⟩
  · intro n k
    cases k with
    | inl i =>
      refine ⟨Sum.inl i, ?_, ?_⟩
      · rfl
      · rfl
    | inr i =>
      refine ⟨Sum.inr ((link n).embed i), ?_, ?_⟩
      · simp [seqJoint, (link n).embed_c]
      · simp [seqJoint, (link n).embed_c₂]
  · intro o
    obtain ⟨n, hn⟩ := hAYcov o
    obtain ⟨j, hj⟩ := (link n).hitY ⟨o, hn⟩
    refine ⟨n + 1, Sum.inr j, ?_⟩
    simpa [seqJoint] using hj
  · intro o
    obtain ⟨n, hn⟩ := hAY₂cov o
    obtain ⟨j, hj⟩ := (link n).hitY₂ ⟨o, hn⟩
    refine ⟨n + 1, Sum.inr j, ?_⟩
    simpa [seqJoint] using hj
  · intro v x
    obtain ⟨n, hn⟩ := hAXcov ⟨v, x⟩
    obtain ⟨j, hj, hj₂⟩ := (link n).hitX ⟨⟨v, x⟩, hn⟩
    refine ⟨n + 1, Sum.inr j, ?_, ?_⟩
    · simpa [seqJoint] using hj
    · simpa [seqJoint] using hj₂
  · intro n k i j hs hk
    have hs0 : S.specified (seqJoint b ((stages n).c) k).1 j := hk.symm ▸ hs
    obtain ⟨t, ht, ht₂⟩ := (link n).hitE k hs0
    refine ⟨Sum.inr t, ?_, ?_⟩
    · have hcast :=
        edge_cast (sys := W.asSystem hμ Y) (o := seqJoint b ((stages n).c) k) hk hs
      simp only [seqJoint] at ht ⊢
      rw [ht]
      exact congrArg
        (fun z : ((W.asSystem hμ Y).obj j).carrier =>
          (⟨j, z⟩ : Occurrence K S (W.asSystem hμ Y))) hcast.symm
    · have hv :=
        sameGalois_vertex incl hincl incl₂ hincl₂
          (seqJoint b ((stages n).c)) (seqJoint b₂ ((stages n).c₂)) (stages n).gal k
      have hcast :=
        edge_cast₂ (sys₂ := W.asSystem hμ Y₂)
          (v := (seqJoint b ((stages n).c) k).1)
          (v₂ := (seqJoint b₂ ((stages n).c₂) k).1)
          (y := (seqJoint b₂ ((stages n).c₂) k).2) hv hk hs
      simp only [seqJoint] at ht₂ ⊢
      rw [ht₂]
      exact congrArg
        (fun z : ((W.asSystem hμ Y₂).obj j).carrier =>
          (⟨j, z⟩ : Occurrence K S (W.asSystem hμ Y₂))) hcast.symm

end
end AEC
