/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Vasily Ionin
-/
-- Modified by Lean Pool for this import.
/-
Adapted from OpenAI's openai-math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1,
lean/OAI/GroupTheory/FiniteType/RelativeChains.lean.
Apache License 2.0. See LICENSE.
Changes: adapted CWExtension to relative CW structures, narrowed imports, changed namespace,
replaced the quotient proof by compactness for finite stages.
-/
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.TopologyImports

/-! Characteristic maps and extensions at individual relative CW stages. -/

@[expose] public section

open Set Topology Metric


namespace CyclicTowers.CWStage
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    {C D : Set X} [RelCWComplex C D]

/-- The closed unit disk in the coordinate space for an attaching map. -/
abbrev Disk (n : ℕ) := closedBall (0 : Fin n → ℝ) 1
/-- The unit sphere bounding the coordinate disk. -/
abbrev Boundary (n : ℕ) := sphere (0 : Fin n → ℝ) 1

/-- The part of a relative CW complex consisting of its cells of dimension strictly below the
  stage. -/
abbrev Skel (C : Set X) {D : Set X} [RelCWComplex C D] (n : ℕ) :=
  (RelCWComplex.skeletonLT C (n : ℕ∞) : Set X)

/-- The inclusion of one skeleton into the next. -/
def skelIncl (n : ℕ) : C(Skel C n,Skel C (n+1)) :=
  ⟨fun x => ⟨x,RelCWComplex.skeletonLT_mono (by exact_mod_cast Nat.le_succ n) x.property⟩,
    continuous_subtypeVal.subtype_mk _⟩

/-- The characteristic map of a cell with its image restricted to the next skeleton. -/
def charSkel (n : ℕ) (i : RelCWComplex.cell C n) : C(Disk n,Skel C (n+1)) :=
  ⟨fun v => ⟨RelCWComplex.map n i v,
      RelCWComplex.closedCell_subset_skeletonLT n i ⟨v,v.property,rfl⟩⟩,
    (continuousOn_iff_continuous_domRestrict.mp (RelCWComplex.continuousOn n i)).subtype_mk _⟩

/-- The attaching map on the boundary sphere, with values in the preceding skeleton. -/
def boundarySkel (n : ℕ) (i : RelCWComplex.cell C n) : C(Boundary n,Skel C n) :=
  ⟨fun v => ⟨RelCWComplex.map n i v,
      RelCWComplex.cellFrontier_subset_skeletonLT n i ⟨v,v.property,rfl⟩⟩,
    (continuousOn_iff_continuous_domRestrict.mp
      ((RelCWComplex.continuousOn n i).mono sphere_subset_closedBall)).subtype_mk _⟩

/-- The map presenting a skeleton as the preceding skeleton together with its attaching disks. -/
def stageQuot (n : ℕ) : C(Skel C n ⊕ (Σ _i : RelCWComplex.cell C n, Disk n),Skel C (n+1)) :=
  ⟨Sum.elim (skelIncl n) (fun z => charSkel n z.1 z.2),
    continuous_sum_dom.mpr ⟨(skelIncl n).continuous,continuous_sigma (fun i => (charSkel n
      i).continuous)⟩⟩

theorem stageQuot_surjective (n : ℕ) : Function.Surjective (stageQuot (C := C) n) := by
  intro x
  have hx := x.property
  change (x : X) ∈ (RelCWComplex.skeletonLT C ((n:ℕ∞)+1) : Set X) at hx
  rw [← RelCWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ] at hx
  rcases hx with hx | hx
  · exact ⟨Sum.inl ⟨x,hx⟩,rfl⟩
  · rcases mem_iUnion.mp hx with ⟨i,v,hv,hvx⟩
    exact ⟨Sum.inr ⟨i,⟨v,hv⟩⟩,Subtype.ext hvx⟩


variable [CompactSpace X] [RelCWComplex.FiniteType C]

theorem stageQuot_isQuotientMap (n : ℕ) : IsQuotientMap (stageQuot (C := C) n) := by
  let : CompactSpace (Skel C n) :=
    isCompact_iff_compactSpace.mp (RelCWComplex.skeletonLT C n).closed.isCompact
  let : Finite (RelCWComplex.cell C n) := RelCWComplex.FiniteType.finite_cell n
  exact IsQuotientMap.of_surjective_continuous (stageQuot_surjective n) (stageQuot n).continuous

omit [CompactSpace X] [RelCWComplex.FiniteType C] in
theorem boundary_of_mem_skel (n : ℕ) (i : RelCWComplex.cell C n) (v : Disk n)
    (hv : RelCWComplex.map n i v ∈ Skel C n) : (v : Fin n → ℝ) ∈ sphere 0 1 := by
  have hn : (v : Fin n → ℝ) ∉ ball 0 1 := by
    intro hb
    exact (RelCWComplex.disjoint_skeletonLT_openCell (C := C) (j := i) le_rfl).notMem_of_mem_left hv
      ⟨v,hb,rfl⟩
  rw [mem_sphere]
  exact le_antisymm v.property (le_of_not_gt hn)

/-- Combine the map on the preceding skeleton with the maps on the attaching disks. -/
def stageData (n : ℕ) (f : C(Skel C n, Y))
    (g : ∀ _ : RelCWComplex.cell C n, C(Disk n,Y)) :
    C(Skel C n ⊕ (Σ _i : RelCWComplex.cell C n,Disk n),Y) :=
  ⟨Sum.elim f (fun z => g z.1 z.2),continuous_sum_dom.mpr
    ⟨f.continuous,continuous_sigma (fun i => (g i).continuous)⟩⟩

omit [CompactSpace X] [RelCWComplex.FiniteType C] in
theorem stageData_factors (n : ℕ) (f : C(Skel C n, Y))
    (g : ∀ _ : RelCWComplex.cell C n, C(Disk n,Y))
    (hg : ∀ i (v : Boundary n),g i ⟨v,sphere_subset_closedBall v.property⟩ =
        f (boundarySkel n i v)) :
    Function.FactorsThrough (stageData n f g) (stageQuot n) := by
  intro a b hab
  have eqval := congrArg Subtype.val hab
  simp only [stageQuot,skelIncl,charSkel,ContinuousMap.coe_mk] at eqval
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg f (Subtype.ext eqval)
    | inr b =>
      change (a : X) = RelCWComplex.map n b.1 b.2 at eqval
      have hv : (b.2 : Fin n → ℝ) ∈ sphere 0 1 :=
        boundary_of_mem_skel n b.1 b.2 (eqval ▸ a.property)
      exact (congrArg f (Subtype.ext eqval)).trans (hg b.1 ⟨b.2,hv⟩).symm
  | inr a =>
    cases b with
    | inl b =>
      change RelCWComplex.map n a.1 a.2 = (b : X) at eqval
      have hv : (a.2 : Fin n → ℝ) ∈ sphere 0 1 :=
        boundary_of_mem_skel n a.1 a.2 (eqval.symm ▸ b.property)
      exact (hg a.1 ⟨a.2,hv⟩).trans (congrArg f (Subtype.ext eqval))
    | inr b =>
      change RelCWComplex.map n a.1 a.2 = RelCWComplex.map n b.1 b.2 at eqval
      by_cases ha : (a.2 : Fin n → ℝ) ∈ sphere 0 1
      · have hb : (b.2 : Fin n → ℝ) ∈ sphere 0 1 :=
          boundary_of_mem_skel n b.1 b.2 (eqval ▸
            RelCWComplex.cellFrontier_subset_skeletonLT n a.1 ⟨a.2,ha,rfl⟩)
        exact (hg a.1 ⟨a.2,ha⟩).trans
          ((congrArg f (Subtype.ext eqval)).trans (hg b.1 ⟨b.2,hb⟩).symm)
      · have ha' : (a.2 : Fin n → ℝ) ∈ ball 0 1 := lt_of_le_of_ne a.2.property ha
        have hb : (b.2 : Fin n → ℝ) ∉ sphere 0 1 := by
          intro hb
          exact ha (boundary_of_mem_skel n a.1 a.2 (eqval.symm ▸
            RelCWComplex.cellFrontier_subset_skeletonLT n b.1 ⟨b.2,hb,rfl⟩))
        have hb' : (b.2 : Fin n → ℝ) ∈ ball 0 1 := lt_of_le_of_ne b.2.property hb
        have hi : a.1 = b.1 := by
          by_contra hi
          exact (RelCWComplex.disjoint_openCell_of_ne (C := C) (by simp [hi] :
            (⟨n,a.1⟩ : Σ n,RelCWComplex.cell C n) ≠ ⟨n,b.1⟩)).notMem_of_mem_left
              ⟨a.2,ha',rfl⟩ ⟨b.2,hb',eqval.symm⟩
        rcases a with ⟨i,v⟩
        rcases b with ⟨j,w⟩
        dsimp at hi
        subst j
        have he : v = w := Subtype.ext ((RelCWComplex.map n i).injOn
          (by simpa [RelCWComplex.source_eq] using ha')
          (by simpa [RelCWComplex.source_eq] using hb') eqval)
        exact congrArg (g i) he

/-- Extend a map to the next skeleton when the maps on the disks agree on their boundaries. -/
def extendSkel (n : ℕ) (f : C(Skel C n, Y))
    (g : ∀ _ : RelCWComplex.cell C n, C(Disk n,Y))
    (hg : ∀ i (v : Boundary n),g i ⟨v,sphere_subset_closedBall v.property⟩ =
        f (boundarySkel n i v)) :
    C(Skel C (n+1),Y) :=
  (stageQuot_isQuotientMap n).lift (stageData n f g) (stageData_factors n f g hg)

theorem extendSkel_prior (n : ℕ) (f : C(Skel C n, Y))
    (g : ∀ _ : RelCWComplex.cell C n, C(Disk n,Y))
    (hg : ∀ i (v : Boundary n),g i ⟨v,sphere_subset_closedBall v.property⟩ = f (boundarySkel n i v))
    (x : Skel C n) :
    (extendSkel n f g hg : C(↥(RelCWComplex.skeletonLT C (n + 1 : ℕ)), Y)) (skelIncl n x) = f x :=
  DFunLike.congr_fun ((stageQuot_isQuotientMap n).lift_comp (stageData n f g) (stageData_factors
    n f g hg)) (Sum.inl x)

theorem extendSkel_disk (n : ℕ) (f : C(Skel C n, Y))
    (g : ∀ _ : RelCWComplex.cell C n, C(Disk n,Y))
    (hg : ∀ i (v : Boundary n),g i ⟨v,sphere_subset_closedBall v.property⟩ = f (boundarySkel n i v))
    (i : RelCWComplex.cell C n) (v : Disk n) :
    (extendSkel n f g hg : C(↥(RelCWComplex.skeletonLT C (n + 1 : ℕ)), Y)) (charSkel n i v) = g
      i v :=
  DFunLike.congr_fun ((stageQuot_isQuotientMap n).lift_comp (stageData n f g) (stageData_factors
    n f g hg)) (Sum.inr (⟨i,v⟩ : Σ _j : RelCWComplex.cell C n,Disk n))

end
end CyclicTowers.CWStage
