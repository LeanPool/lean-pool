/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Connected.Clopen
public import LeanPool.TopologyByExample.Theorems.DispersionPoint
public import LeanPool.TopologyByExample.Theorems.PolishSpacesBrouwerDim
public import LeanPool.TopologyByExample.Theorems.PolishSpacesClassic1
public import LeanPool.TopologyByExample.Theorems.PolishSpacesCompactDim
public import LeanPool.TopologyByExample.Theorems.PolishSpacesCore
public import LeanPool.TopologyByExample.Theorems.PolishSpacesExamples
public import LeanPool.TopologyByExample.Theorems.PolishSpacesOperators
public import LeanPool.TopologyByExample.Theorems.PolishSpacesOperators2
public import LeanPool.TopologyByExample.Theorems.PolishSpacesOrderDim
public import LeanPool.TopologyByExample.Theorems.PolishSpacesZeroDimChar
public import LeanPool.TopologyByExample.Spaces.ClosedHalfPlane
public import LeanPool.TopologyByExample.Spaces.ClosedRealRayProperties
public import LeanPool.TopologyByExample.Spaces.ClosureComplementClosure
public import LeanPool.TopologyByExample.Spaces.HyperbolicRegionProperties
public import LeanPool.TopologyByExample.Spaces.RationalTangentDisc

/-!
# Small-strata exclusions and base-space evaluations for Polish spaces

This file proves ZFC structural exclusion theorems closing the subsingleton
(`connected ∧ discrete`), zero-dimensional, linearly-orderable, and real-line-embeddable strata of
the Polish spaces study, together with base-space property evaluations on orderable, real-line, and
planar spaces:

* **Scattered/discrete and subsingleton strata**:
  `scattered_no_isolated_isEmpty`, `scattered_no_isolated_nowhereLocallyCompact`,
  `scattered_no_isolated_not_contractible`, `scattered_no_isolated_not_fixedPointProperty`,
  `scattered_no_isolated_not_admitsTopologicalGroupStructure`,
  `scattered_no_isolated_not_hasDispersionPoint`,
  `subsingleton_hasIsolatedPoint_contractible`,
  `subsingleton_hasIsolatedPoint_fixedPointProperty`,
  `subsingleton_hasIsolatedPoint_admitsTopologicalGroupStructure`,
  `subsingleton_hasIsolatedPoint_hasDispersionPoint`, and their `connected ∧ discrete` wrappers.
* **Zero-dimensional rigid Polish exclusion**:
  `zeroDimensional_polish_rigid_subsingleton` and `zeroDimensional_polish_rigid_discrete`.
* **Real-line embeddability, linear orderability, local connectedness, and CDH**:
  `embeddableInRealLine_totallyPathDisconnected_totallyDisconnected`,
  `embeddableInRealLine_totallyPathDisconnected_zeroDimensional`,
  `compact_embeddableInRealLine_linearlyOrderable`,
  `locallyConnected_embeddableInRealLine_locallyCompact`,
  `embeddableInRealLine_homogeneous_not_totallyDisconnected_linearlyOrderable`,
  `cdh_secondCountable_invariant_open_isClopen`,
  `embeddableInRealLine_cdh_no_component_endpoints`,
  `compact_embeddableInRealLine_cdh_totallyDisconnected`,
  `compact_embeddableInRealLine_cdh_zeroDimensional`,
  `locallyConnected_embeddableInRealLine_cdh_noIsolatedPoint_homogeneous`, and
  `not_locallyCompact_embeddableInRealLine_cdh_polish_linearlyOrderable`.
* **Base-space evaluations** for `three-real-lines`, `four-real-lines`,
  `two-closed-rays-and-interval`, `two-closed-rays-and-two-intervals`,
  `two-closed-rays-interval-and-point`, `closed-half-plane`, `hyperbolic-region`,
  `rational-tangent-disc`, and `closure-fourteen-set-example`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function unitInterval

namespace TopologyByExample.PolishSpaces

universe u

/-! ### Section 1: Empty scattered/discrete and one-point subsingleton strata -/

section SubsingletonAndScattered

variable {X : Type u} [TopologicalSpace X]

/-- Every scattered space with no isolated point is empty. -/
theorem scattered_no_isolated_isEmpty [ScatteredSpace X] (h : ¬HasIsolatedPoint X) :
    IsEmpty X := by
  refine ⟨fun x ↦ ?_⟩
  have _ : Nonempty X := ⟨x⟩
  have hnot : ¬Preperfect (univ : Set X) := fun hp ↦
    univ_nonempty.ne_empty (ScatteredSpace.eq_empty_of_preperfect univ hp)
  unfold Preperfect at hnot
  push Not at hnot
  obtain ⟨y, -, hynot⟩ := hnot
  rw [accPt_iff_nhds] at hynot
  push Not at hynot
  obtain ⟨V, hVnhds, hVsub⟩ := hynot
  obtain ⟨U, hUV, hUo, hyU⟩ := mem_nhds_iff.1 hVnhds
  have hUeq : ({y} : Set X) = U :=
    Subset.antisymm (singleton_subset_iff.2 hyU) fun z hz ↦ hVsub z ⟨hUV hz, trivial⟩
  exact h ⟨y, hUeq ▸ hUo⟩

/-- Every scattered space with no isolated point is nowhere locally compact (being empty). -/
theorem scattered_no_isolated_nowhereLocallyCompact [ScatteredSpace X] (h : ¬HasIsolatedPoint X) :
    NowhereLocallyCompactSpace X := by
  have _ : IsEmpty X := scattered_no_isolated_isEmpty h
  exact nowhereLocallyCompact_of_isEmpty

/-- No scattered space without isolated points is contractible (being empty). -/
theorem scattered_no_isolated_not_contractible [ScatteredSpace X] (h : ¬HasIsolatedPoint X) :
    ¬ContractibleSpace X := fun _ ↦
  (nonempty_of_contractible (X := X)).elim (scattered_no_isolated_isEmpty h).false

/-- No scattered space without isolated points has the fixed-point property (being empty). -/
theorem scattered_no_isolated_not_fixedPointProperty [ScatteredSpace X]
    (h : ¬HasIsolatedPoint X) : ¬FixedPointProperty X := fun _ ↦
  (nonempty_of_fixedPointProperty (X := X)).elim (scattered_no_isolated_isEmpty h).false

/-- No scattered space without isolated points admits a topological group structure. -/
theorem scattered_no_isolated_not_admitsTopologicalGroupStructure [ScatteredSpace X]
    (h : ¬HasIsolatedPoint X) : ¬AdmitsTopologicalGroupStructure X := fun _ ↦
  (admitsTopologicalGroupStructure_nonempty (X := X)).elim (scattered_no_isolated_isEmpty h).false

/-- No scattered space without isolated points has a dispersion point. -/
theorem scattered_no_isolated_not_hasDispersionPoint [ScatteredSpace X]
    (h : ¬HasIsolatedPoint X) : ¬HasDispersionPoint X := by
  have _ : IsEmpty X := scattered_no_isolated_isEmpty h
  exact not_hasDispersionPoint_of_isEmpty

/-- Every space with an isolated point is nonempty. -/
private theorem nonempty_of_hasIsolatedPoint [HasIsolatedPoint X] : Nonempty X := by
  obtain ⟨x, _⟩ := HasIsolatedPoint.exists_isOpen_singleton (X := X)
  exact ⟨x⟩

/-- Every subsingleton space with an isolated point is contractible. -/
theorem subsingleton_hasIsolatedPoint_contractible [Subsingleton X] [HasIsolatedPoint X] :
    ContractibleSpace X := by
  have _ : Nonempty X := nonempty_of_hasIsolatedPoint
  exact nonempty_subsingleton_contractible

/-- Every subsingleton space with an isolated point has the fixed-point property. -/
theorem subsingleton_hasIsolatedPoint_fixedPointProperty [Subsingleton X] [HasIsolatedPoint X] :
    FixedPointProperty X := by
  have _ : Nonempty X := nonempty_of_hasIsolatedPoint
  exact nonempty_subsingleton_fixedPointProperty

/-- Every subsingleton space with an isolated point admits a topological group structure. -/
theorem subsingleton_hasIsolatedPoint_admitsTopologicalGroupStructure [Subsingleton X]
    [HasIsolatedPoint X] : AdmitsTopologicalGroupStructure X := by
  have _ : Nonempty X := nonempty_of_hasIsolatedPoint
  let _ : Unique X := uniqueOfSubsingleton (Classical.arbitrary X)
  exact admitsTopologicalGroupStructure_of_unique

/-- Every subsingleton space with an isolated point has a dispersion point. -/
theorem subsingleton_hasIsolatedPoint_hasDispersionPoint [Subsingleton X] [HasIsolatedPoint X] :
    HasDispersionPoint X := by
  have _ : Nonempty X := nonempty_of_hasIsolatedPoint
  exact HasDispersionPoint.of_subsingleton

/-- Every connected discrete space with an isolated point is contractible. -/
theorem connected_discrete_isolated_contractible [PreconnectedSpace X] [DiscreteTopology X]
    [HasIsolatedPoint X] : ContractibleSpace X := by
  have _ : Subsingleton X := connected_t1_hasIsolatedPoint_subsingleton
  exact subsingleton_hasIsolatedPoint_contractible

/-- Every connected discrete space with an isolated point has the fixed-point property. -/
theorem connected_discrete_isolated_fpp [PreconnectedSpace X] [DiscreteTopology X]
    [HasIsolatedPoint X] : FixedPointProperty X := by
  have _ : Subsingleton X := connected_t1_hasIsolatedPoint_subsingleton
  exact subsingleton_hasIsolatedPoint_fixedPointProperty

/-- Every connected discrete space with an isolated point admits a topological group structure. -/
theorem connected_discrete_isolated_group [PreconnectedSpace X] [DiscreteTopology X]
    [HasIsolatedPoint X] : AdmitsTopologicalGroupStructure X := by
  have _ : Subsingleton X := connected_t1_hasIsolatedPoint_subsingleton
  exact subsingleton_hasIsolatedPoint_admitsTopologicalGroupStructure

/-- Every connected discrete space with an isolated point has a dispersion point. -/
theorem connected_discrete_isolated_dispersionPoint [PreconnectedSpace X] [DiscreteTopology X]
    [HasIsolatedPoint X] : HasDispersionPoint X := by
  have _ : Subsingleton X := connected_t1_hasIsolatedPoint_subsingleton
  exact subsingleton_hasIsolatedPoint_hasDispersionPoint

/-- No discrete space without isolated points is contractible. -/
theorem connected_discrete_no_isolated_not_contractible [DiscreteTopology X]
    (h : ¬HasIsolatedPoint X) : ¬ContractibleSpace X :=
  scattered_no_isolated_not_contractible h

/-- No discrete space without isolated points has a dispersion point. -/
theorem connected_discrete_no_isolated_not_dispersionPoint
    [DiscreteTopology X] (h : ¬HasIsolatedPoint X) : ¬HasDispersionPoint X :=
  scattered_no_isolated_not_hasDispersionPoint h

end SubsingletonAndScattered

/-! ### Section 2: Zero-dimensional rigid Polish spaces are subsingletons -/

section ZeroDimRigid

variable {X : Type u} [TopologicalSpace X]

/-- Extending an autohomeomorphism of a clopen subset `C` by the identity on `Cᶜ`. -/
private def extendClopenHomeomorph {C : Set X} (hC : IsClopen C) (e : C ≃ₜ C) : X ≃ₜ X := by
  classical
  let toFun : X → X := fun x ↦ if hx : x ∈ C then (e ⟨x, hx⟩).val else x
  let invFun : X → X := fun x ↦ if hx : x ∈ C then (e.symm ⟨x, hx⟩).val else x
  have hcont : ∀ (g : C ≃ₜ C),
      Continuous (fun x : X ↦ if hx : x ∈ C then (g ⟨x, hx⟩).val else x) := by
    intro g
    rw [continuous_def]
    intro W hWo
    have hpre : (fun x : X ↦ if hx : x ∈ C then (g ⟨x, hx⟩).val else x) ⁻¹' W =
        (Subtype.val '' (g ⁻¹' (Subtype.val ⁻¹' W))) ∪ (W \ C) := by
      ext x
      simp only [mem_preimage, mem_union, mem_image, Set.mem_sdiff]
      by_cases hx : x ∈ C
      · simp only [hx, ↓reduceDIte, not_true_eq_false, and_false, or_false]
        constructor
        · intro hgx
          exact ⟨⟨x, hx⟩, hgx, rfl⟩
        · rintro ⟨⟨y, hy⟩, hgy, rfl⟩
          exact hgy
      · simp only [hx, ↓reduceDIte, not_false_eq_true, and_true]
        constructor
        · intro hxW; exact Or.inr hxW
        · rintro (⟨⟨y, hy⟩, _, rfl⟩ | hxW)
          · exact (hx hy).elim
          · exact hxW
    rw [hpre]
    have h1 : IsOpen (Subtype.val '' (g ⁻¹' (Subtype.val ⁻¹' W))) :=
      hC.isOpen.isOpenMap_subtype_val _
        ((hWo.preimage continuous_subtype_val).preimage g.continuous)
    have h2 : IsOpen (W \ C) := hWo.sdiff hC.isClosed
    exact h1.union h2
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := fun x ↦ by
        by_cases hx : x ∈ C
        · have he : (e ⟨x, hx⟩).val ∈ C := (e ⟨x, hx⟩).property
          simp [toFun, invFun, hx, he]
        · simp [toFun, invFun, hx]
      right_inv := fun x ↦ by
        by_cases hx : x ∈ C
        · have he : (e.symm ⟨x, hx⟩).val ∈ C := (e.symm ⟨x, hx⟩).property
          simp [toFun, invFun, hx, he]
        · simp [toFun, invFun, hx]
      continuous_toFun := hcont e
      continuous_invFun := hcont e.symm }

/-- If a space has a clopen subset that is not rigid, then the space itself is not rigid. -/
private theorem not_rigid_of_clopen_not_rigid {C : Set X} (hC : IsClopen C)
    (hnrig : ¬RigidSpace C) : ¬RigidSpace X := by
  intro hrig
  apply hnrig
  refine ⟨fun e ↦ ?_⟩
  have h1 : extendClopenHomeomorph hC e = Homeomorph.refl X := RigidSpace.out _
  ext ⟨x, hx⟩
  have h2 := congrArg (fun f : X ≃ₜ X ↦ f x) h1
  simpa [extendClopenHomeomorph, hx] using h2

/-- Swapping two distinct isolated points of a `T₁` space refutes rigidity. -/
private theorem not_rigid_of_two_isolated [T1Space X] {a b : X} (hab : a ≠ b)
    (ha : IsOpen ({a} : Set X)) (hb : IsOpen ({b} : Set X)) : ¬RigidSpace X := by
  intro hrig
  classical
  have hcont : Continuous (Equiv.swap a b) := by
    rw [continuous_def]
    intro W hWo
    have hpre : Equiv.swap a b ⁻¹' W =
        (W \ {a, b}) ∪ (if b ∈ W then {a} else ∅) ∪ (if a ∈ W then {b} else ∅) := by
      ext z
      by_cases hza : z = a
      · subst hza; simp [hab]
      · by_cases hzb : z = b
        · subst hzb; simp [hab.symm]
        · simp [Equiv.swap_apply_of_ne_of_ne hza hzb, hza, hzb]
    rw [hpre]
    have h1 : IsOpen (W \ {a, b}) := hWo.sdiff (isClosed_singleton.union isClosed_singleton)
    have h2 : IsOpen (if b ∈ W then ({a} : Set X) else ∅) := by
      by_cases hbW : b ∈ W <;> simp [hbW, ha]
    have h3 : IsOpen (if a ∈ W then ({b} : Set X) else ∅) := by
      by_cases haW : a ∈ W <;> simp [haW, hb]
    exact (h1.union h2).union h3
  let swap : X ≃ₜ X :=
    { toEquiv := Equiv.swap a b
      continuous_toFun := hcont
      continuous_invFun := by simpa [Equiv.symm_swap] using hcont }
  have hfix : swap a = a := by rw [RigidSpace.out swap]; rfl
  exact hab (by simpa [swap] using hfix.symm)

/-- The Cantor set `ℕ → Bool` is not rigid. -/
private theorem cantorSet_not_rigid : ¬RigidSpace (ℕ → Bool) := by
  intro hrig
  let flip : (ℕ → Bool) → (ℕ → Bool) := fun f n ↦ if n = 0 then !(f 0) else f n
  have hcont : Continuous flip := by
    refine continuous_pi fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; exact continuous_of_discreteTopology.comp (continuous_apply 0)
    · simpa [flip, hn] using continuous_apply n
  let e : (ℕ → Bool) ≃ₜ (ℕ → Bool) :=
    { toFun := flip
      invFun := flip
      left_inv := fun f ↦ by ext n; by_cases hn : n = 0 <;> simp [flip, hn]
      right_inv := fun f ↦ by ext n; by_cases hn : n = 0 <;> simp [flip, hn]
      continuous_toFun := hcont
      continuous_invFun := hcont }
  have hfix : e (fun _ ↦ false) 0 = false := by
    have := congrFun (congrArg (fun g : (ℕ → Bool) ≃ₜ (ℕ → Bool) ↦ g (fun _ ↦ false))
      (RigidSpace.out e)) 0
    exact this
  simp [e, flip] at hfix

/-- Every subspace of a zero-dimensional space is zero-dimensional. -/
private theorem zeroDimensionalSpace_subtype [ZeroDimensionalSpace X] (S : Set X) :
    ZeroDimensionalSpace S := by
  rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
  have hbas := (zeroDimensionalSpace_iff_isTopologicalBasis_isClopen (X := X)).1 inferInstance
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (fun _ hU ↦ hU.isOpen) (fun x U hxU hUo ↦ ?_)
  rw [isOpen_induced_iff] at hUo
  obtain ⟨W, hWo, hWU⟩ := hUo
  have hxW : x.val ∈ W := by
    have : x ∈ Subtype.val ⁻¹' W := hWU.symm ▸ hxU; exact this
  obtain ⟨C, hCcl, hxC, hCW⟩ := hbas.exists_subset_of_mem_open hxW hWo
  exact ⟨Subtype.val ⁻¹' C, hCcl.preimage continuous_subtype_val, hxC,
    fun y hy ↦ by rw [← hWU]; exact hCW hy⟩

/-- The Baire space `ℕ → ℕ` is not rigid. -/
private theorem baireSpace_not_rigid : ¬RigidSpace (ℕ → ℕ) := by
  intro hrig
  let sw : (ℕ → ℕ) → (ℕ → ℕ) := fun f n ↦ if n = 0 then Equiv.swap (0 : ℕ) 1 (f 0) else f n
  have hcont : Continuous sw := by
    refine continuous_pi fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn
      change Continuous (fun f : ℕ → ℕ ↦ Equiv.swap (0 : ℕ) 1 (f 0))
      exact (continuous_of_discreteTopology (f := Equiv.swap (0 : ℕ) 1)).comp
        (continuous_apply (0 : ℕ))
    · simpa [sw, hn] using continuous_apply n
  let e : (ℕ → ℕ) ≃ₜ (ℕ → ℕ) :=
    { toFun := sw
      invFun := sw
      left_inv := fun f ↦ by ext n; by_cases hn : n = 0 <;> simp [sw, hn]
      right_inv := fun f ↦ by ext n; by_cases hn : n = 0 <;> simp [sw, hn]
      continuous_toFun := hcont
      continuous_invFun := hcont }
  have hfix : e (fun _ ↦ 0) 0 = 0 := by
    have := congrFun (congrArg (fun g : (ℕ → ℕ) ≃ₜ (ℕ → ℕ) ↦ g (fun _ ↦ 0))
      (RigidSpace.out e)) 0
    exact this
  simp [e, sw] at hfix

/-- Every zero-dimensional rigid Polish space has at most one point. -/
theorem zeroDimensional_polish_rigid_subsingleton [ZeroDimensionalSpace X]
    [IsCompletelyMetrizableSpace X] [SecondCountableTopology X] [RigidSpace X] :
    Subsingleton X := by
  let iso : Set X := {x : X | IsOpen ({x} : Set X)}
  have hiso_sub : iso.Subsingleton := fun a ha b hb ↦ by
    by_contra hab
    exact not_rigid_of_two_isolated hab ha hb inferInstance
  have hiso_clopen : IsClopen iso := by
    refine ⟨hiso_sub.finite.isClosed, isOpen_iff_forall_mem_open.2 fun x hx ↦ ?_⟩
    exact ⟨{x}, singleton_subset_iff.2 hx, hx, rfl⟩
  let Y : Set X := isoᶜ
  have hY_clopen : IsClopen Y := hiso_clopen.compl
  by_cases hYne : Y.Nonempty
  · exfalso
    have _ : Nonempty Y := hYne.to_subtype
    have _ : ZeroDimensionalSpace Y := zeroDimensionalSpace_subtype Y
    have _ : IsCompletelyMetrizableSpace Y := hY_clopen.isClosed.isCompletelyMetrizableSpace
    have hY_noiso : ¬HasIsolatedPoint Y := by
      rintro ⟨⟨y, hyY⟩, hopen⟩
      have hy_open : IsOpen ({y} : Set X) := by
        have himg : Subtype.val '' ({⟨y, hyY⟩} : Set Y) = {y} := by simp
        rw [← himg]
        exact hY_clopen.isOpen.isOpenMap_subtype_val _ hopen
      exact hyY hy_open
    by_cases hnlc : NowhereLocallyCompactSpace Y
    · obtain ⟨e⟩ :=
        nonempty_homeomorph_baireSpace_of_nowhereLocallyCompact_zeroDimensional_polish (X := Y)
      have hnrigY : ¬RigidSpace Y := fun _ ↦
        baireSpace_not_rigid ((Homeomorph.rigidSpace_iff e).1 inferInstance)
      exact not_rigid_of_clopen_not_rigid hY_clopen hnrigY inferInstance
    · rw [nowhereLocallyCompactSpace_iff_no_compact_nhds] at hnlc
      push Not at hnlc
      obtain ⟨y, K, hKnhds, hKcmp⟩ := hnlc
      obtain ⟨U, hUK, hUo, hyU⟩ := mem_nhds_iff.1 hKnhds
      have hbas := (zeroDimensionalSpace_iff_isTopologicalBasis_isClopen (X := Y)).1 inferInstance
      obtain ⟨CY, hCYcl, hyCY, hCYU⟩ := hbas.exists_subset_of_mem_open hyU hUo
      let C : Set X := Subtype.val '' CY
      have hC_clopen : IsClopen C :=
        ⟨hY_clopen.isClosed.isClosedMap_subtype_val _ hCYcl.isClosed,
         hY_clopen.isOpen.isOpenMap_subtype_val _ hCYcl.isOpen⟩
      have hC_cmp : CompactSpace C := by
        have hCY_cmp : IsCompact CY := hKcmp.of_isClosed_subset hCYcl.isClosed (hCYU.trans hUK)
        have hC_isCmp : IsCompact C := hCY_cmp.image continuous_subtype_val
        exact isCompact_iff_compactSpace.1 hC_isCmp
      have _ : ZeroDimensionalSpace C := zeroDimensionalSpace_subtype C
      have _ : Nonempty C := ⟨⟨y.val, y, hyCY, rfl⟩⟩
      have hC_noiso : ¬HasIsolatedPoint C := by
        rintro ⟨⟨x, hxC⟩, hopen⟩
        have hx_open : IsOpen ({x} : Set X) := by
          have himg : Subtype.val '' ({⟨x, hxC⟩} : Set C) = {x} := by simp
          rw [← himg]
          exact hC_clopen.isOpen.isOpenMap_subtype_val _ hopen
        rcases hxC with ⟨z, _, rfl⟩
        exact z.property hx_open
      obtain ⟨e⟩ :=
        nonempty_homeomorph_cantorSet_of_compact_zeroDimensional_noIsolatedPoint (X := C) hC_noiso
      have hnrigC : ¬RigidSpace C := fun _ ↦
        cantorSet_not_rigid ((Homeomorph.rigidSpace_iff e).1 inferInstance)
      exact not_rigid_of_clopen_not_rigid hC_clopen hnrigC inferInstance
  · have hYempty : Y = ∅ := not_nonempty_iff_eq_empty.1 hYne
    have hiso_univ : iso = univ := compl_empty_iff.1 hYempty
    exact ⟨fun a b ↦ hiso_sub (hiso_univ ▸ trivial) (hiso_univ ▸ trivial)⟩

/-- Every zero-dimensional rigid Polish space is discrete. -/
theorem zeroDimensional_polish_rigid_discrete [ZeroDimensionalSpace X]
    [IsCompletelyMetrizableSpace X] [SecondCountableTopology X] [RigidSpace X] :
    DiscreteTopology X := by
  have _ : Subsingleton X := zeroDimensional_polish_rigid_subsingleton
  infer_instance

end ZeroDimRigid

/-! ### Section 3: Orderability, TPD, local connectedness, and CDH on real-line subspaces -/

section RealLineAndOrder

variable {X : Type u} [TopologicalSpace X]

/-- Every totally path-disconnected space embeddable in `ℝ` is totally disconnected. -/
theorem embeddableInRealLine_totallyPathDisconnected_totallyDisconnected
    [EmbeddableInRealLine X] [TotallyPathDisconnectedSpace X] :
    TotallyDisconnectedSpace X := by
  obtain ⟨f, hf⟩ := EmbeddableInRealLine.out (X := X)
  refine ⟨fun s _ hs x hx y hy ↦ ?_⟩
  by_contra hxy
  have hord : (f '' s).OrdConnected := (hs.image f hf.continuous.continuousOn).ordConnected
  have hjoin : ∀ {u v : X}, u ∈ s → v ∈ s → f u ≤ f v → Joined u v := fun {u v} hu hv huv ↦ by
    have hmem : ∀ t : I, (1 - (t : ℝ)) * f u + (t : ℝ) * f v ∈ f '' s := fun t ↦
      hord.out ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ ⟨by nlinarith [t.property.1, t.property.2],
        by nlinarith [t.property.1, t.property.2]⟩
    let γ : I → X := fun t ↦ (hmem t).choose
    have hγf : ∀ t, f (γ t) = (1 - (t : ℝ)) * f u + (t : ℝ) * f v :=
      fun t ↦ (hmem t).choose_spec.2
    have hγ_cont : Continuous γ := by
      rw [hf.isInducing.continuous_iff]
      have heq : f ∘ γ = fun t : I ↦ (1 - (t : ℝ)) * f u + (t : ℝ) * f v := funext hγf
      rw [heq]
      fun_prop
    refine ⟨{ toFun := γ, continuous_toFun := hγ_cont, source' := ?_, target' := ?_ }⟩
    · exact hf.injective (by simp [hγf])
    · exact hf.injective (by simp [hγf])
  rcases le_total (f x) (f y) with hle | hle
  · exact hxy (TotallyPathDisconnectedSpace.eq_of_joined x y (hjoin hx hy hle))
  · exact hxy (TotallyPathDisconnectedSpace.eq_of_joined y x (hjoin hy hx hle)).symm

/-- Every totally path-disconnected space embeddable in `ℝ` is zero-dimensional. -/
theorem embeddableInRealLine_totallyPathDisconnected_zeroDimensional
    [EmbeddableInRealLine X] [TotallyPathDisconnectedSpace X] :
    ZeroDimensionalSpace X := by
  have _ : TotallyDisconnectedSpace X :=
    embeddableInRealLine_totallyPathDisconnected_totallyDisconnected
  have _ : PunctiformSpace X := totallyDisconnected_punctiform
  exact embeddableInRealLine_punctiform_zeroDimensional

/-- Helper: pulling back an order topology across a homeomorphism `e : X ≃ₜ Y`. -/
private theorem orderTopology_lift_of_homeomorph {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y)
    (oY : LinearOrder Y) (hordY : @OrderTopology Y _ oY.toPreorder) :
    @OrderTopology X _ (LinearOrder.lift' e e.injective).toPreorder := by
  let _ : LinearOrder Y := oY
  have _ : OrderTopology Y := hordY
  let oX : LinearOrder X := LinearOrder.lift' e e.injective
  let _ : LinearOrder X := oX
  have he_lt : ∀ x₁ x₂ : X, oX.lt x₁ x₂ ↔ oY.lt (e x₁) (e x₂) := fun _ _ ↦ Iff.rfl
  refine @OrderTopology.mk X _ oX.toPreorder (le_antisymm ?_ ?_)
  · change _ ≤ TopologicalSpace.generateFrom _
    rw [le_generateFrom_iff_subset_isOpen]
    rintro _ ⟨a, rfl | rfl⟩
    · have heq : @Ioi X oX.toPreorder a = e ⁻¹' @Ioi Y oY.toPreorder (e a) := by
        ext z; exact he_lt a z
      rw [heq]; exact isOpen_Ioi.preimage e.continuous
    · have heq : @Iio X oX.toPreorder a = e ⁻¹' @Iio Y oY.toPreorder (e a) := by
        ext z; exact he_lt z a
      rw [heq]; exact isOpen_Iio.preimage e.continuous
  · intro U hUo
    have hpre : IsOpen (e '' U) := e.isOpenMap _ hUo
    have hpre' : IsOpen[TopologicalSpace.generateFrom
        {s : Set Y | ∃ a, s = @Ioi Y oY.toPreorder a ∨ s = @Iio Y oY.toPreorder a}] (e '' U) := by
      have htop : (inferInstance : TopologicalSpace Y) = TopologicalSpace.generateFrom
          {s : Set Y | ∃ a, s = @Ioi Y oY.toPreorder a ∨ s = @Iio Y oY.toPreorder a} :=
        @OrderTopology.topology_eq_generate_intervals Y _ oY.toPreorder hordY
      exact htop ▸ hpre
    have heqU : U = e ⁻¹' (e '' U) := (preimage_image_eq U e.injective).symm
    rw [heqU]
    change IsOpen[TopologicalSpace.generateFrom
      {s : Set X | ∃ a, s = @Ioi X oX.toPreorder a ∨ s = @Iio X oX.toPreorder a}] (e ⁻¹' (e '' U))
    have hgen : ∀ S : Set Y,
        IsOpen[TopologicalSpace.generateFrom
          {s : Set Y | ∃ a, s = @Ioi Y oY.toPreorder a ∨ s = @Iio Y oY.toPreorder a}] S →
        IsOpen[TopologicalSpace.generateFrom
          {s : Set X | ∃ a, s = @Ioi X oX.toPreorder a ∨ s = @Iio X oX.toPreorder a}]
          (e ⁻¹' S) := by
      intro S hS
      induction hS with
      | basic s hs =>
        rcases hs with ⟨a, rfl | rfl⟩
        · have heq : e ⁻¹' @Ioi Y oY.toPreorder a = @Ioi X oX.toPreorder (e.symm a) := by
            ext z
            change oY.lt a (e z) ↔ oY.lt (e (e.symm a)) (e z)
            rw [e.apply_symm_apply]
          rw [heq]
          exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨e.symm a, Or.inl rfl⟩
        · have heq : e ⁻¹' @Iio Y oY.toPreorder a = @Iio X oX.toPreorder (e.symm a) := by
            ext z
            change oY.lt (e z) a ↔ oY.lt (e z) (e (e.symm a))
            rw [e.apply_symm_apply]
          rw [heq]
          exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨e.symm a, Or.inr rfl⟩
      | univ =>
        rw [preimage_univ]
        exact @isOpen_univ X (TopologicalSpace.generateFrom _)
      | inter s t _ _ ihs iht =>
        rw [preimage_inter]
        exact @IsOpen.inter X (TopologicalSpace.generateFrom _) _ _ ihs iht
      | sUnion S _ ih =>
        rw [preimage_sUnion]
        exact @isOpen_biUnion X _ (TopologicalSpace.generateFrom _) _ _ fun s hs ↦ ih s hs
    exact hgen _ hpre'

/-- Helper: transporting linear orderability across a homeomorphism. -/
private theorem linearlyOrderable_of_homeomorph {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y)
    (h : ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder) :
    ∃ o : LinearOrder Y, @OrderTopology Y _ o.toPreorder := by
  obtain ⟨oX, hordX⟩ := h
  exact ⟨LinearOrder.lift' e.symm e.symm.injective,
    orderTopology_lift_of_homeomorph e.symm oX hordX⟩

/-- Helper: every closed subset of `ℝ` has the order topology induced by `ℝ`. -/
private theorem isClosed_real_subset_orderTopology {S : Set ℝ} (hSc : IsClosed S) :
    OrderTopology S := by
  refine ⟨le_antisymm ?_ ?_⟩
  · change _ ≤ TopologicalSpace.generateFrom _
    rw [le_generateFrom_iff_subset_isOpen]
    rintro _ ⟨a, rfl | rfl⟩
    · exact isOpen_Ioi.preimage continuous_subtype_val
    · exact isOpen_Iio.preimage continuous_subtype_val
  · let tOrd : TopologicalSpace S :=
      TopologicalSpace.generateFrom {s : Set S | ∃ a, s = Ioi a ∨ s = Iio a}
    have hIoi_open : ∀ a : S, IsOpen[tOrd] (Ioi a) := fun a ↦
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, Or.inl rfl⟩
    have hIio_open : ∀ a : S, IsOpen[tOrd] (Iio a) := fun a ↦
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, Or.inr rfl⟩
    intro U hUo
    change IsOpen[tOrd] U
    rw [@isOpen_iff_forall_mem_open S tOrd]
    intro x hxU
    rw [isOpen_induced_iff] at hUo
    obtain ⟨W, hWo, hWU⟩ := hUo
    have hxW : x.val ∈ W := by
      have : x ∈ Subtype.val ⁻¹' W := hWU.symm ▸ hxU
      exact this
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hWo.mem_nhds hxW)
    have hleft : ∃ V : Set S, IsOpen[tOrd] V ∧ x ∈ V ∧ ∀ y ∈ V, x.val - ε < y.val := by
      by_cases hex : ∃ a : S, x.val - ε < a.val ∧ a.val < x.val
      · obtain ⟨a, ha1, ha2⟩ := hex
        exact ⟨Ioi a, hIoi_open a, ha2, fun y hy ↦ ha1.trans hy⟩
      · push Not at hex
        let KL : Set ℝ := S ∩ Iic (x.val - ε)
        by_cases hKL : KL.Nonempty
        · have hKLc : IsClosed KL := hSc.inter isClosed_Iic
          have hbdd : BddAbove KL := ⟨x.val - ε, fun _ hy ↦ hy.2⟩
          have hsup_mem : sSup KL ∈ KL := hKLc.csSup_mem hKL hbdd
          let a : S := ⟨sSup KL, hsup_mem.1⟩
          have ha_lt : a < x := show sSup KL < x.val from
            lt_of_le_of_lt hsup_mem.2 (by linarith)
          refine ⟨Ioi a, hIoi_open a, ha_lt, fun y hy ↦ ?_⟩
          by_contra hle
          push Not at hle
          have hy_le : y.val ≤ x.val - ε := by
            by_cases hyx : y.val < x.val
            · exact le_of_not_gt fun hgt ↦ not_lt.2 (hex y hgt) hyx
            · linarith
          have hyKL : y.val ∈ KL := ⟨y.property, hy_le⟩
          have hysup : y.val ≤ sSup KL := le_csSup hbdd hyKL
          exact not_lt.2 hysup (show sSup KL < y.val from hy)
        · rw [not_nonempty_iff_eq_empty] at hKL
          refine ⟨univ, @isOpen_univ S tOrd, trivial, fun y _ ↦ ?_⟩
          by_contra hle
          push Not at hle
          have hyKL : y.val ∈ KL := ⟨y.property, hle⟩
          rw [hKL] at hyKL
          exact hyKL
    have hright : ∃ V : Set S, IsOpen[tOrd] V ∧ x ∈ V ∧ ∀ y ∈ V, y.val < x.val + ε := by
      by_cases hex : ∃ b : S, x.val < b.val ∧ b.val < x.val + ε
      · obtain ⟨b, hb1, hb2⟩ := hex
        exact ⟨Iio b, hIio_open b, hb1, fun y hy ↦ lt_trans hy hb2⟩
      · push Not at hex
        let KR : Set ℝ := S ∩ Ici (x.val + ε)
        by_cases hKR : KR.Nonempty
        · have hKRc : IsClosed KR := hSc.inter isClosed_Ici
          have hbdd : BddBelow KR := ⟨x.val + ε, fun _ hy ↦ hy.2⟩
          have hinf_mem : sInf KR ∈ KR := hKRc.csInf_mem hKR hbdd
          let b : S := ⟨sInf KR, hinf_mem.1⟩
          have hb_gt : x < b := show x.val < sInf KR from
            lt_of_lt_of_le (by linarith) hinf_mem.2
          refine ⟨Iio b, hIio_open b, hb_gt, fun y hy ↦ ?_⟩
          by_contra hge
          push Not at hge
          have hy_ge : x.val + ε ≤ y.val := by
            by_cases hxy : x.val < y.val
            · exact hex y hxy
            · linarith
          have hyKR : y.val ∈ KR := ⟨y.property, hy_ge⟩
          have hyinf : sInf KR ≤ y.val := csInf_le hbdd hyKR
          exact not_lt.2 hyinf (show y.val < sInf KR from hy)
        · rw [not_nonempty_iff_eq_empty] at hKR
          refine ⟨univ, @isOpen_univ S tOrd, trivial, fun y _ ↦ ?_⟩
          by_contra hge
          push Not at hge
          have hyKR : y.val ∈ KR := ⟨y.property, hge⟩
          rw [hKR] at hyKR
          exact hyKR
    obtain ⟨VL, hVLo, hxVL, hVL⟩ := hleft
    obtain ⟨VR, hVRo, hxVR, hVR⟩ := hright
    refine ⟨VL ∩ VR, fun y ⟨hyL, hyR⟩ ↦ ?_, @IsOpen.inter S tOrd _ _ hVLo hVRo, ⟨hxVL, hxVR⟩⟩
    have hyball : y.val ∈ Metric.ball x.val ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hVL y hyL, hVR y hyR]
    have hyW : y ∈ Subtype.val ⁻¹' W := hball hyball
    rwa [hWU] at hyW

/-- Helper: every open subset of `ℝ` has the order topology induced by `ℝ`. -/
private theorem isOpen_real_subset_orderTopology {U : Set ℝ} (hUo : IsOpen U) :
    OrderTopology U := by
  refine ⟨le_antisymm ?_ ?_⟩
  · change _ ≤ TopologicalSpace.generateFrom _
    rw [le_generateFrom_iff_subset_isOpen]
    rintro _ ⟨a, rfl | rfl⟩
    · exact isOpen_Ioi.preimage continuous_subtype_val
    · exact isOpen_Iio.preimage continuous_subtype_val
  · let tOrd : TopologicalSpace U :=
      TopologicalSpace.generateFrom {s : Set U | ∃ a, s = Ioi a ∨ s = Iio a}
    have hIoi_open : ∀ a : U, IsOpen[tOrd] (Ioi a) := fun a ↦
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, Or.inl rfl⟩
    have hIio_open : ∀ a : U, IsOpen[tOrd] (Iio a) := fun a ↦
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, Or.inr rfl⟩
    intro V hVo
    change IsOpen[tOrd] V
    rw [@isOpen_iff_forall_mem_open U tOrd]
    intro x hxV
    have hVimg : IsOpen (Subtype.val '' V) := hUo.isOpenMap_subtype_val _ hVo
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hVimg.mem_nhds ⟨x, hxV, rfl⟩)
    have hmem_a : x.val - ε / 2 ∈ U := by
      have : x.val - ε / 2 ∈ Subtype.val '' V := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      rcases this with ⟨y, _, hy⟩
      exact hy ▸ y.property
    have hmem_b : x.val + ε / 2 ∈ U := by
      have : x.val + ε / 2 ∈ Subtype.val '' V := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      rcases this with ⟨y, _, hy⟩
      exact hy ▸ y.property
    let a : U := ⟨x.val - ε / 2, hmem_a⟩
    let b : U := ⟨x.val + ε / 2, hmem_b⟩
    refine ⟨Ioi a ∩ Iio b, fun y ⟨hya, hyb⟩ ↦ ?_,
      @IsOpen.inter U tOrd _ _ (hIoi_open a) (hIio_open b),
      ⟨by change x.val - ε / 2 < x.val; linarith,
       by change x.val < x.val + ε / 2; linarith⟩⟩
    have hyimg : y.val ∈ Subtype.val '' V := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : x.val - ε / 2 < y.val := hya
      have h2 : y.val < x.val + ε / 2 := hyb
      constructor <;> linarith)
    rcases hyimg with ⟨z, hzV, hzy⟩
    exact Subtype.ext hzy ▸ hzV

/-- Every compact space embeddable in the real line is linearly orderable. -/
theorem compact_embeddableInRealLine_linearlyOrderable [CompactSpace X] [EmbeddableInRealLine X] :
    ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder := by
  obtain ⟨f, hf⟩ := EmbeddableInRealLine.out (X := X)
  have hcl : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hord : OrderTopology (range f) := isClosed_real_subset_orderTopology hcl
  exact linearlyOrderable_of_homeomorph hf.toHomeomorph.symm ⟨inferInstance, hord⟩

/-- Every locally connected space embeddable in the real line is locally compact. -/
theorem locallyConnected_embeddableInRealLine_locallyCompact [LocallyConnectedSpace X]
    [EmbeddableInRealLine X] : LocallyCompactSpace X := by
  obtain ⟨f, hf⟩ := EmbeddableInRealLine.out (X := X)
  have _ : T2Space X := hf.t2Space
  have hweak : WeaklyLocallyCompactSpace X := by
    refine ⟨fun x ↦ ?_⟩
    let C := connectedComponent x
    have hCo : IsOpen C := isOpen_connectedComponent
    have hCord : (f '' C).OrdConnected :=
      (isPreconnected_connectedComponent.image f hf.continuous.continuousOn).ordConnected
    have hmem_Icc : ∀ {u v : X}, u ∈ C → v ∈ C → f u ≤ f v →
        IsCompact (C ∩ f ⁻¹' Icc (f u) (f v)) := fun {u v} hu hv _ ↦ by
      rw [hf.isInducing.isCompact_iff]
      have himg : f '' (C ∩ f ⁻¹' Icc (f u) (f v)) = Icc (f u) (f v) := by
        ext r
        simp only [mem_image, mem_inter_iff, mem_preimage]
        constructor
        · rintro ⟨z, ⟨_, hzr⟩, rfl⟩; exact hzr
        · intro hr
          obtain ⟨z, hzC, hfz⟩ := hCord.out ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ hr
          exact ⟨z, ⟨hzC, hfz.symm ▸ hr⟩, hfz⟩
      rw [himg]
      exact isCompact_Icc
    by_cases hlt : ∃ u ∈ C, f u < f x
    · obtain ⟨u, huC, hux⟩ := hlt
      by_cases hgt : ∃ v ∈ C, f x < f v
      · obtain ⟨v, hvC, hxv⟩ := hgt
        refine ⟨C ∩ f ⁻¹' Icc (f u) (f v), hmem_Icc huC hvC (hux.le.trans hxv.le), ?_⟩
        exact Filter.mem_of_superset
          ((hCo.inter (isOpen_Ioo.preimage hf.continuous)).mem_nhds
            ⟨mem_connectedComponent, hux, hxv⟩)
          fun z ⟨hzC, hz1, hz2⟩ ↦ ⟨hzC, hz1.le, hz2.le⟩
      · push Not at hgt
        refine ⟨C ∩ f ⁻¹' Icc (f u) (f x), hmem_Icc huC mem_connectedComponent hux.le, ?_⟩
        exact Filter.mem_of_superset
          ((hCo.inter (isOpen_Ioi.preimage hf.continuous)).mem_nhds ⟨mem_connectedComponent, hux⟩)
          fun z ⟨hzC, hz1⟩ ↦ ⟨hzC, hz1.le, hgt z hzC⟩
    · push Not at hlt
      by_cases hgt : ∃ v ∈ C, f x < f v
      · obtain ⟨v, hvC, hxv⟩ := hgt
        refine ⟨C ∩ f ⁻¹' Icc (f x) (f v), hmem_Icc mem_connectedComponent hvC hxv.le, ?_⟩
        exact Filter.mem_of_superset
          ((hCo.inter (isOpen_Iio.preimage hf.continuous)).mem_nhds ⟨mem_connectedComponent, hxv⟩)
          fun z ⟨hzC, hz2⟩ ↦ ⟨hzC, hlt z hzC, hz2.le⟩
      · push Not at hgt
        have hCeq : C = {x} := by
          ext z
          exact ⟨fun hz ↦ hf.injective (le_antisymm (hgt z hz) (hlt z hz)),
            fun hz ↦ hz ▸ mem_connectedComponent⟩
        exact ⟨{x}, isCompact_singleton, (hCeq ▸ hCo).mem_nhds rfl⟩
  exact inferInstance

/-- Helper: homeomorphisms preserve connected components. -/
private theorem image_connectedComponent_homeo {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y)
    (x : X) : e '' connectedComponent x = connectedComponent (e x) := by
  apply Subset.antisymm
  · exact (isPreconnected_connectedComponent.image e
      e.continuous.continuousOn).subset_connectedComponent ⟨x, mem_connectedComponent, rfl⟩
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    have hsub : e.symm '' connectedComponent (e x) ⊆ connectedComponent x := by
      have h := (isPreconnected_connectedComponent (x := e x)).image e.symm
        e.symm.continuous.continuousOn
      have hx : x ∈ e.symm '' connectedComponent (e x) :=
        ⟨e x, mem_connectedComponent, e.symm_apply_apply x⟩
      exact h.subset_connectedComponent hx
    exact hsub ⟨y, hy, rfl⟩

/-- Helper: in any space embeddable in `ℝ`, an interior point of a connected component disconnects
that component, whereas a minimum or maximum of `f '' C` does not. -/
private theorem isPreconnected_connectedComponent_sdiff_iff {f : X → ℝ}
    (hf : Topology.IsEmbedding f) (x : X) :
    IsPreconnected (connectedComponent x \ {x}) ↔
      (∀ y ∈ connectedComponent x, f x ≤ f y) ∨ (∀ y ∈ connectedComponent x, f y ≤ f x) := by
  let C := connectedComponent x
  have hCord : (f '' C).OrdConnected :=
    (isPreconnected_connectedComponent.image f hf.continuous.continuousOn).ordConnected
  constructor
  · intro hconn
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨u, huC, hux⟩, ⟨v, hvC, hxv⟩⟩ := hboth
    have hU : IsOpen (f ⁻¹' Iio (f x)) := isOpen_Iio.preimage hf.continuous
    have hV : IsOpen (f ⁻¹' Ioi (f x)) := isOpen_Ioi.preimage hf.continuous
    have hcov : C \ {x} ⊆ (f ⁻¹' Iio (f x)) ∪ (f ⁻¹' Ioi (f x)) := by
      rintro z ⟨_, hzx⟩
      rcases lt_or_gt_of_ne (fun h ↦ hzx (hf.injective h)) with hlt | hgt
      · exact Or.inl hlt
      · exact Or.inr hgt
    have hu_mem : u ∈ (C \ {x}) ∩ f ⁻¹' Iio (f x) :=
      ⟨⟨huC, fun h ↦ (h ▸ hux).false⟩, hux⟩
    have hv_mem : v ∈ (C \ {x}) ∩ f ⁻¹' Ioi (f x) :=
      ⟨⟨hvC, fun h ↦ (h ▸ hxv).false⟩, hxv⟩
    obtain ⟨w, _, hwl, hwr⟩ := hconn _ _ hU hV hcov ⟨u, hu_mem⟩ ⟨v, hv_mem⟩
    exact lt_asymm hwl hwr
  · rintro (hmin | hmax)
    · rw [← hf.isInducing.isPreconnected_image, image_sdiff hf.injective, image_singleton]
      exact (⟨by
        rintro t₁ ⟨ht₁, ht₁x⟩ t₂ ⟨ht₂, _⟩ t ⟨h1, h2⟩
        refine ⟨hCord.out ht₁ ht₂ ⟨h1, h2⟩, fun htx ↦ ?_⟩
        obtain ⟨z, hzC, rfl⟩ := ht₁
        have hzgt : f x < f z := lt_of_le_of_ne (hmin z hzC) (Ne.symm ht₁x)
        have htx' : t = f x := htx
        linarith⟩ : ((f '' C) \ {f x}).OrdConnected).isPreconnected
    · rw [← hf.isInducing.isPreconnected_image, image_sdiff hf.injective, image_singleton]
      exact (⟨by
        rintro t₁ ⟨ht₁, _⟩ t₂ ⟨ht₂, ht₂x⟩ t ⟨h1, h2⟩
        refine ⟨hCord.out ht₁ ht₂ ⟨h1, h2⟩, fun htx ↦ ?_⟩
        obtain ⟨z, hzC, rfl⟩ := ht₂
        have hzlt : f z < f x := lt_of_le_of_ne (hmax z hzC) ht₂x
        have htx' : t = f x := htx
        linarith⟩ : ((f '' C) \ {f x}).OrdConnected).isPreconnected

/-- Helper: if no point of a nontrivial connected component `C` is a min or max under `f`,
then `f '' C` is open in `ℝ`. -/
private theorem isOpen_image_connectedComponent_of_no_endpoints {f : X → ℝ}
    (hf : Topology.IsEmbedding f) {x : X}
    (hno : ∀ y ∈ connectedComponent x, ¬IsPreconnected (connectedComponent y \ {y})) :
    IsOpen (f '' connectedComponent x) := by
  let C := connectedComponent x
  have hCord : (f '' C).OrdConnected :=
    (isPreconnected_connectedComponent.image f hf.continuous.continuousOn).ordConnected
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨y, hyC, rfl⟩
  have hCeq : connectedComponent y = C := (connectedComponent_eq hyC).symm
  have hno_y : ¬IsPreconnected (connectedComponent y \ {y}) := hno y hyC
  rw [isPreconnected_connectedComponent_sdiff_iff hf y] at hno_y
  push Not at hno_y
  obtain ⟨⟨u, huC, huy⟩, ⟨v, hvC, hyv⟩⟩ := hno_y
  rw [hCeq] at huC hvC
  exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨huy, hyv⟩)
    fun t ht ↦ hCord.out ⟨u, huC, rfl⟩ ⟨v, hvC, rfl⟩ ⟨ht.1.le, ht.2.le⟩

/-- Every homogeneous non-totally-disconnected space embeddable in `ℝ` is linearly orderable. -/
theorem embeddableInRealLine_homogeneous_not_totallyDisconnected_linearlyOrderable
    [EmbeddableInRealLine X] [HomogeneousSpace X] (hntd : ¬TotallyDisconnectedSpace X) :
    ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder := by
  obtain ⟨f, hf⟩ := EmbeddableInRealLine.out (X := X)
  have hex_nt : ∃ x₀ : X, (connectedComponent x₀).Nontrivial := by
    by_contra h; push Not at h; apply hntd
    exact ⟨fun s _ hs x hx y hy ↦ h x mem_connectedComponent (hs.subset_connectedComponent hx hy)⟩
  obtain ⟨x₀, a, ha, b, hb, hab⟩ := hex_nt
  have hcomp_nt : ∀ x : X, (connectedComponent x).Nontrivial := fun x ↦ by
    obtain ⟨e, he⟩ := HomogeneousSpace.out x₀ x
    have himg : e '' connectedComponent x₀ = connectedComponent x :=
      he ▸ image_connectedComponent_homeo e x₀
    rw [← himg]
    exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, fun h ↦ hab (e.injective h)⟩
  have hno_end : ∀ x : X, ¬IsPreconnected (connectedComponent x \ {x}) := by
    intro x hxconn
    have hCord : (f '' connectedComponent x).OrdConnected :=
      (isPreconnected_connectedComponent.image f hf.continuous.continuousOn).ordConnected
    obtain ⟨u, hu, v, hv, huv⟩ := hcomp_nt x
    have hmid_ex : ∃ q ∈ connectedComponent x,
        ¬IsPreconnected (connectedComponent q \ {q}) := by
      have haux : ∀ {p₁ p₂ : X}, p₁ ∈ connectedComponent x → p₂ ∈ connectedComponent x →
          f p₁ < f p₂ → ∃ q ∈ connectedComponent x,
            ¬IsPreconnected (connectedComponent q \ {q}) := fun {p₁ p₂} hp₁ hp₂ h12 ↦ by
        obtain ⟨q, hqC, hfq⟩ := hCord.out ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, rfl⟩
          (show (f p₁ + f p₂) / 2 ∈ Icc (f p₁) (f p₂) from ⟨by linarith, by linarith⟩)
        refine ⟨q, hqC, ?_⟩
        rw [isPreconnected_connectedComponent_sdiff_iff hf q]
        push Not
        have hCeq : connectedComponent q = connectedComponent x := (connectedComponent_eq hqC).symm
        rw [hCeq]
        exact ⟨⟨p₁, hp₁, by linarith⟩, ⟨p₂, hp₂, by linarith⟩⟩
      rcases lt_or_gt_of_ne (fun h ↦ huv (hf.injective h)) with hlt | hgt
      · exact haux hu hv hlt
      · exact haux hv hu hgt
    obtain ⟨q, hqC, hqnot⟩ := hmid_ex
    obtain ⟨e, he⟩ := HomogeneousSpace.out x q
    apply hqnot
    have himg : e '' (connectedComponent x \ {x}) = connectedComponent q \ {q} := by
      rw [image_sdiff e.injective, image_singleton, he, image_connectedComponent_homeo, he]
    rw [← himg]
    exact hxconn.image e e.continuous.continuousOn
  have hrange_open : IsOpen (range f) := by
    have heq : range f = ⋃ x : X, f '' connectedComponent x := by
      ext r
      simp only [mem_range, mem_iUnion, mem_image]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, x, mem_connectedComponent, hx⟩,
        fun ⟨_, y, _, hy⟩ ↦ ⟨y, hy⟩⟩
    rw [heq]
    exact isOpen_iUnion fun x ↦
      isOpen_image_connectedComponent_of_no_endpoints hf fun y _ ↦ hno_end y
  exact linearlyOrderable_of_homeomorph hf.toHomeomorph.symm
    ⟨inferInstance, isOpen_real_subset_orderTopology hrange_open⟩

/-- In any second-countable countable dense homogeneous space, every autohomeomorphism-invariant
open subset is clopen. -/
theorem cdh_secondCountable_invariant_open_isClopen [SecondCountableTopology X]
    [CountableDenseHomogeneousSpace X] {U : Set X} (hUo : IsOpen U)
    (hinv : ∀ h : X ≃ₜ X, h '' U = U) : IsClopen U := by
  refine ⟨?_, hUo⟩
  rw [← closure_subset_iff_isClosed]
  intro p hpcl
  by_contra hpU
  let W : Set X := U ∪ (closure U)ᶜ
  have hW_dense : Dense W := by
    rw [dense_iff_closure_eq]
    have h1 : closure U ⊆ closure W := closure_mono subset_union_left
    have h2 : (closure U)ᶜ ⊆ closure W := subset_union_right.trans subset_closure
    exact eq_univ_of_forall fun x ↦ by
      by_cases hx : x ∈ closure U
      · exact h1 hx
      · exact h2 hx
  obtain ⟨D₀, hD₀c, hD₀d⟩ := TopologicalSpace.exists_countable_dense W
  let D₁ : Set X := Subtype.val '' D₀
  have hD₁c : D₁.Countable := hD₀c.image Subtype.val
  have hD₁d : Dense D₁ := by
    rw [dense_iff_closure_eq]
    have hsub : W ⊆ closure D₁ := by
      intro x hxW
      have hxcl : (⟨x, hxW⟩ : W) ∈ closure D₀ := hD₀d ⟨x, hxW⟩
      rw [mem_closure_iff] at hxcl ⊢
      intro O hOo hxO
      obtain ⟨y, hyO, hyD₀⟩ := hxcl (Subtype.val ⁻¹' O) (hOo.preimage continuous_subtype_val) hxO
      exact ⟨y.val, hyO, y, hyD₀, rfl⟩
    exact eq_univ_of_univ_subset (hW_dense.closure_eq ▸ closure_minimal hsub isClosed_closure)
  let D₂ : Set X := insert p D₁
  have hD₂c : D₂.Countable := hD₁c.insert p
  have hD₂d : Dense D₂ := hD₁d.mono (subset_insert p D₁)
  obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out D₁ D₂ hD₁c hD₁d hD₂c hD₂d
  have hpD₂ : p ∈ h '' D₁ := hh.symm ▸ mem_insert p D₁
  obtain ⟨q, hqD₁, hqp⟩ := hpD₂
  have hcl_inv : h '' closure U = closure U := by
    rw [h.image_closure, hinv h]
  have hq_cl : q ∈ closure U := by
    have : p ∈ h '' closure U := hcl_inv.symm ▸ hpcl
    obtain ⟨q', hq'cl, hq'p⟩ := this
    exact h.injective (hq'p.trans hqp.symm) ▸ hq'cl
  have hq_notU : q ∉ U := fun hqU ↦ hpU (hqp ▸ hinv h ▸ ⟨q, hqU, rfl⟩)
  rcases hqD₁ with ⟨⟨r, hrW⟩, _, rfl⟩
  rcases hrW with hrU | hrnc
  · exact hq_notU hrU
  · exact hrnc hq_cl

/-- In any countable dense homogeneous space embeddable in `ℝ`, no nondegenerate connected
component has an endpoint. -/
theorem embeddableInRealLine_cdh_no_component_endpoints [EmbeddableInRealLine X]
    [CountableDenseHomogeneousSpace X] (x : X) (hnt : (connectedComponent x).Nontrivial) :
    ¬IsPreconnected (connectedComponent x \ {x}) := by
  intro hxconn
  obtain ⟨f, hf⟩ := EmbeddableInRealLine.out (X := X)
  have _ : SecondCountableTopology X := hf.isInducing.secondCountableTopology
  let E : Set X := {p : X | (connectedComponent p).Nontrivial ∧
    IsPreconnected (connectedComponent p \ {p})}
  have hE_inv : ∀ h : X ≃ₜ X, h '' E = E := by
    intro h
    ext y
    simp only [mem_image, E, mem_ofPred_eq]
    constructor
    · rintro ⟨p, ⟨hnt_p, hconn_p⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← image_connectedComponent_homeo h]
        obtain ⟨a, ha, b, hb, hab⟩ := hnt_p
        exact ⟨h a, ⟨a, ha, rfl⟩, h b, ⟨b, hb, rfl⟩, fun heq ↦ hab (h.injective heq)⟩
      · have himg : h '' (connectedComponent p \ {p}) = connectedComponent (h p) \ {h p} := by
          rw [image_sdiff h.injective, image_singleton, image_connectedComponent_homeo]
        rw [← himg]
        exact hconn_p.image h h.continuous.continuousOn
    · rintro ⟨hnt_y, hconn_y⟩
      refine ⟨h.symm y, ⟨?_, ?_⟩, h.apply_symm_apply y⟩
      · rw [← image_connectedComponent_homeo h.symm]
        obtain ⟨a, ha, b, hb, hab⟩ := hnt_y
        exact ⟨h.symm a, ⟨a, ha, rfl⟩, h.symm b, ⟨b, hb, rfl⟩,
          fun heq ↦ hab (h.symm.injective heq)⟩
      · have himg : h.symm '' (connectedComponent y \ {y}) =
            connectedComponent (h.symm y) \ {h.symm y} := by
          rw [image_sdiff h.symm.injective, image_singleton, image_connectedComponent_homeo]
        rw [← himg]
        exact hconn_y.image h.symm h.symm.continuous.continuousOn
  have hEc_dense : Dense Eᶜ := by
    rw [dense_iff_inter_open]
    intro O hOo ⟨p, hpO⟩
    by_cases hpE : p ∈ E
    · obtain ⟨hnt_p, _⟩ := hpE
      obtain ⟨a, ha, b, hb, hab⟩ := hnt_p
      have hord : (f '' connectedComponent p).OrdConnected :=
        (isPreconnected_connectedComponent.image f hf.continuous.continuousOn).ordConnected
      have hex_q : ∃ q ∈ connectedComponent p, q ≠ p := by
        by_cases hpa : a = p
        · exact ⟨b, hb, fun h ↦ hab (hpa.trans h.symm)⟩
        · exact ⟨a, ha, hpa⟩
      obtain ⟨q, hqC, hqp⟩ := hex_q
      obtain ⟨W, hWo, hWO⟩ := hf.isInducing.isOpen_iff.1 hOo
      have hfpW : f p ∈ W := by
        have : p ∈ f ⁻¹' W := hWO.symm ▸ hpO
        exact this
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hWo.mem_nhds hfpW)
      have haux : ∀ {s₁ s₂ : ℝ}, s₁ ∈ f '' connectedComponent p → s₂ ∈ f '' connectedComponent p →
          s₁ < s₂ → ∀ r ∈ Ioo s₁ s₂, ∃ z ∈ connectedComponent p, f z = r ∧ z ∉ E := by
        intro s₁ s₂ hs₁ hs₂ h12 r hr
        obtain ⟨z, hzC, hfz⟩ := hord.out hs₁ hs₂ ⟨hr.1.le, hr.2.le⟩
        refine ⟨z, hzC, hfz, fun hzE ↦ ?_⟩
        have hCeq : connectedComponent z = connectedComponent p := (connectedComponent_eq hzC).symm
        have hzconn : IsPreconnected (connectedComponent z \ {z}) := hzE.2
        rw [isPreconnected_connectedComponent_sdiff_iff hf z] at hzconn
        obtain ⟨u₁, hu₁C, rfl⟩ := hs₁
        obtain ⟨u₂, hu₂C, rfl⟩ := hs₂
        rcases hzconn with hmin | hmax
        · have := hmin u₁ (hCeq.symm ▸ hu₁C); linarith [hr.1]
        · have := hmax u₂ (hCeq.symm ▸ hu₂C); linarith [hr.2]
      rcases lt_or_gt_of_ne (fun h ↦ hqp (hf.injective h)) with hlt | hgt
      · let r := max ((f q + f p) / 2) (f p - ε / 2)
        have hr : r ∈ Ioo (f q) (f p) := ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
          max_lt (by linarith) (by linarith)⟩
        obtain ⟨z, _, hfz, hznotE⟩ :=
          haux ⟨q, hqC, rfl⟩ ⟨p, mem_connectedComponent, rfl⟩ hlt r hr
        have hzO : z ∈ O := by
          rw [← hWO, mem_preimage, hfz]
          refine hball ?_
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have h1 : f p - ε / 2 ≤ r := le_max_right _ _
          constructor <;> linarith [hr.2]
        exact ⟨z, hzO, hznotE⟩
      · let r := min ((f p + f q) / 2) (f p + ε / 2)
        have hr : r ∈ Ioo (f p) (f q) := ⟨lt_min (by linarith) (by linarith),
          lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
        obtain ⟨z, _, hfz, hznotE⟩ :=
          haux ⟨p, mem_connectedComponent, rfl⟩ ⟨q, hqC, rfl⟩ hgt r hr
        have hzO : z ∈ O := by
          rw [← hWO, mem_preimage, hfz]
          refine hball ?_
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have h1 : r ≤ f p + ε / 2 := min_le_right _ _
          constructor <;> linarith [hr.1]
        exact ⟨z, hzO, hznotE⟩
    · exact ⟨p, hpO, hpE⟩
  obtain ⟨D₀, hD₀c, hD₀d⟩ := TopologicalSpace.exists_countable_dense (Eᶜ : Set X)
  let D₁ : Set X := Subtype.val '' D₀
  have hD₁c : D₁.Countable := hD₀c.image Subtype.val
  have hD₁d : Dense D₁ := by
    rw [dense_iff_closure_eq]
    have hsub : Eᶜ ⊆ closure D₁ := by
      intro z hz
      have hzcl : (⟨z, hz⟩ : (Eᶜ : Set X)) ∈ closure D₀ := hD₀d ⟨z, hz⟩
      rw [mem_closure_iff] at hzcl ⊢
      intro O hOo hzO
      obtain ⟨y, hyO, hyD₀⟩ := hzcl (Subtype.val ⁻¹' O) (hOo.preimage continuous_subtype_val) hzO
      exact ⟨y.val, hyO, y, hyD₀, rfl⟩
    exact eq_univ_of_univ_subset (hEc_dense.closure_eq ▸ closure_minimal hsub isClosed_closure)
  let D₂ : Set X := insert x D₁
  obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out D₁ D₂ hD₁c hD₁d
    (hD₁c.insert x) (hD₁d.mono (subset_insert x D₁))
  have hxD₂ : x ∈ h '' D₁ := hh.symm ▸ mem_insert x D₁
  obtain ⟨q, ⟨⟨r, hrEc⟩, _, rfl⟩, hqx⟩ := hxD₂
  have hxE : x ∈ E := ⟨hnt, hxconn⟩
  have hrE : r ∈ E := by
    have hmem : x ∈ h '' E := (hE_inv h).symm ▸ hxE
    obtain ⟨r', hr'E, hr'x⟩ := hmem
    have hreq : r' = r := h.injective (hr'x.trans hqx.symm)
    exact hreq ▸ hr'E
  exact hrEc hrE

/-- Every compact countable dense homogeneous space embeddable in `ℝ` is totally disconnected. -/
theorem compact_embeddableInRealLine_cdh_totallyDisconnected [CompactSpace X]
    [EmbeddableInRealLine X] [CountableDenseHomogeneousSpace X] :
    TotallyDisconnectedSpace X := by
  obtain ⟨f, hf⟩ := EmbeddableInRealLine.out (X := X)
  refine ⟨fun s _ hs x hx y hy ↦ ?_⟩
  by_contra hxy
  have hnt : (connectedComponent x).Nontrivial :=
    ⟨x, mem_connectedComponent, y, hs.subset_connectedComponent hx hy, hxy⟩
  have hcmp : IsCompact (connectedComponent x) := isClosed_connectedComponent.isCompact
  obtain ⟨m, hmC, hm_min⟩ :=
    hcmp.exists_isMinOn ⟨x, mem_connectedComponent⟩ hf.continuous.continuousOn
  have hCeq : connectedComponent m = connectedComponent x := (connectedComponent_eq hmC).symm
  have hmin_conn : IsPreconnected (connectedComponent m \ {m}) :=
    (isPreconnected_connectedComponent_sdiff_iff hf m).2
      (Or.inl fun z hz ↦ hm_min (hCeq ▸ hz))
  exact embeddableInRealLine_cdh_no_component_endpoints m (hCeq ▸ hnt) hmin_conn

/-- Every compact countable dense homogeneous space embeddable in `ℝ` is zero-dimensional. -/
theorem compact_embeddableInRealLine_cdh_zeroDimensional [CompactSpace X]
    [EmbeddableInRealLine X] [CountableDenseHomogeneousSpace X] :
    ZeroDimensionalSpace X := by
  have _ : TotallyDisconnectedSpace X := compact_embeddableInRealLine_cdh_totallyDisconnected
  have _ : PunctiformSpace X := totallyDisconnected_punctiform
  exact embeddableInRealLine_punctiform_zeroDimensional

/-- Helper: every open nonempty order-connected subset of `ℝ` is homeomorphic to `ℝ`. -/
private theorem nonempty_homeomorph_real_of_open_interval {I₀ : Set ℝ} (hIo : IsOpen I₀)
    (hIord : I₀.OrdConnected) (hIne : I₀.Nonempty) : Nonempty (I₀ ≃ₜ ℝ) := by
  have hcon : IsConnected I₀ := ⟨hIne, hIord.isPreconnected⟩
  by_cases hbelow : BddBelow I₀
  · by_cases habove : BddAbove I₀
    · let a := sInf I₀
      let b := sSup I₀
      have hIeq : I₀ = Ioo a b := by
        ext r
        constructor
        · intro hr
          obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hIo.mem_nhds hr)
          have h1 : r - ε / 2 ∈ I₀ := hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
          have h2 : r + ε / 2 ∈ I₀ := hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
          exact ⟨lt_of_le_of_lt (csInf_le hbelow h1) (by linarith),
            lt_of_lt_of_le (by linarith) (le_csSup habove h2)⟩
        · rintro ⟨har, hrb⟩
          obtain ⟨u, huI, hua⟩ := exists_lt_of_csInf_lt hIne har
          obtain ⟨v, hvI, hvb⟩ := exists_lt_of_lt_csSup hIne hrb
          exact hIord.out huI hvI ⟨hua.le, hvb.le⟩
      have hab : a < b := by
        obtain ⟨r, hr⟩ := hIne
        have hmem : r ∈ Ioo a b := hIeq ▸ hr
        exact hmem.1.trans hmem.2
      let e1 : I₀ ≃ₜ Ioo a b := Homeomorph.setCongr hIeq
      let e2 : Ioo a b ≃ₜ Ioo (-1 : ℝ) 1 :=
        { toFun := fun x ↦ ⟨2 * (x.val - a) / (b - a) - 1, by
            have hba : 0 < b - a := sub_pos.2 hab
            have h1 : 0 < x.val - a := sub_pos.2 x.property.1
            have h2 : x.val - a < b - a := sub_lt_sub_right x.property.2 a
            constructor
            · have : 0 < 2 * (x.val - a) / (b - a) := div_pos (by linarith) hba
              linarith
            · have : 2 * (x.val - a) / (b - a) < 2 := by
                rw [div_lt_iff₀ hba]; linarith
              linarith⟩
          invFun := fun y ↦ ⟨a + (y.val + 1) * (b - a) / 2, by
            have hba : 0 < b - a := sub_pos.2 hab
            have hy1 : 0 < y.val + 1 := by linarith [y.property.1]
            have hy2 : y.val + 1 < 2 := by linarith [y.property.2]
            constructor <;> nlinarith⟩
          left_inv := fun x ↦ Subtype.ext (by
            have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
            field_simp [hba]; ring)
          right_inv := fun y ↦ Subtype.ext (by
            have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
            field_simp [hba]; ring)
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      let e3 : Ioo (-1 : ℝ) 1 ≃ₜ ℝ :=
        { toFun := fun y ↦ y.val / (1 - |y.val|)
          invFun := fun t ↦ ⟨t / (1 + |t|), by
            have hden : 0 < 1 + |t| := by positivity
            rw [mem_Ioo, lt_div_iff₀ hden, div_lt_iff₀ hden]
            have h1 : -|t| ≤ t := neg_abs_le t
            have h2 : t ≤ |t| := le_abs_self t
            constructor <;> linarith⟩
          left_inv := fun y ↦ Subtype.ext (by
            have h1 : 0 < 1 - |y.val| := by
              have : |y.val| < 1 := abs_lt.2 y.property
              linarith
            have habs : |y.val / (1 - |y.val|)| = |y.val| / (1 - |y.val|) := by
              rw [abs_div, abs_of_pos h1]
            have h2 : 1 + |y.val| / (1 - |y.val|) = 1 / (1 - |y.val|) := by
              field_simp [h1.ne']; ring
            dsimp only
            rw [habs, h2]
            field_simp [h1.ne'])
          right_inv := fun t ↦ by
            have h1 : 0 < 1 + |t| := by positivity
            have habs : |t / (1 + |t|)| = |t| / (1 + |t|) := by
              rw [abs_div, abs_of_pos h1]
            have h2 : 1 - |t| / (1 + |t|) = 1 / (1 + |t|) := by
              field_simp [h1.ne']; ring
            dsimp only
            rw [habs, h2]
            field_simp [h1.ne']
          continuous_toFun := continuous_subtype_val.div
            (continuous_const.sub continuous_subtype_val.abs)
            fun y ↦ by
              have : |y.val| < 1 := abs_lt.2 y.property
              linarith
          continuous_invFun := Continuous.subtype_mk
            (continuous_id.div (continuous_const.add continuous_abs)
              fun t ↦ (by positivity : (0 : ℝ) < 1 + |t|).ne') fun t ↦ by
            have hden : 0 < 1 + |t| := by positivity
            change -1 < t / (1 + |t|) ∧ t / (1 + |t|) < 1
            rw [lt_div_iff₀ hden, div_lt_iff₀ hden]
            constructor <;> linarith [neg_abs_le t, le_abs_self t] }
      exact ⟨(e1.trans e2).trans e3⟩
    · let a := sInf I₀
      have hIeq : I₀ = Ioi a := by
        ext r
        constructor
        · intro hr
          obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hIo.mem_nhds hr)
          have h1 : r - ε / 2 ∈ I₀ := hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
          exact lt_of_le_of_lt (csInf_le hbelow h1) (by linarith)
        · intro har
          obtain ⟨u, huI, hua⟩ := exists_lt_of_csInf_lt hIne har
          have hnotub : ¬∀ x ∈ I₀, x ≤ r := fun h ↦ habove ⟨r, h⟩
          push Not at hnotub
          obtain ⟨v, hvI, hvr⟩ := hnotub
          exact hIord.out huI hvI ⟨hua.le, hvr.le⟩
      let e1 : I₀ ≃ₜ Ioi a := Homeomorph.setCongr hIeq
      let e2 : Ioi a ≃ₜ ℝ :=
        { toFun := fun x ↦ Real.log (x.val - a)
          invFun := fun t ↦ ⟨a + Real.exp t, show a < a + Real.exp t by linarith [Real.exp_pos t]⟩
          left_inv := fun x ↦ Subtype.ext (by
            have hx : 0 < x.val - a := sub_pos.2 x.property
            simp [Real.exp_log hx])
          right_inv := fun t ↦ by simp
          continuous_toFun := (continuous_subtype_val.sub continuous_const).log
            fun x ↦ (sub_pos.2 x.property).ne'
          continuous_invFun := (continuous_const.add Real.continuous_exp).subtype_mk _ }
      exact ⟨e1.trans e2⟩
  · by_cases habove : BddAbove I₀
    · let b := sSup I₀
      have hIeq : I₀ = Iio b := by
        ext r
        constructor
        · intro hr
          obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hIo.mem_nhds hr)
          have h2 : r + ε / 2 ∈ I₀ := hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
          exact lt_of_lt_of_le (by linarith) (le_csSup habove h2)
        · intro hrb
          obtain ⟨v, hvI, hvb⟩ := exists_lt_of_lt_csSup hIne hrb
          have hnotlb : ¬∀ x ∈ I₀, r ≤ x := fun h ↦ hbelow ⟨r, h⟩
          push Not at hnotlb
          obtain ⟨u, huI, hur⟩ := hnotlb
          exact hIord.out huI hvI ⟨hur.le, hvb.le⟩
      let e1 : I₀ ≃ₜ Iio b := Homeomorph.setCongr hIeq
      let e2 : Iio b ≃ₜ ℝ :=
        { toFun := fun x ↦ Real.log (b - x.val)
          invFun := fun t ↦ ⟨b - Real.exp t, show b - Real.exp t < b by linarith [Real.exp_pos t]⟩
          left_inv := fun x ↦ Subtype.ext (by
            have hx : 0 < b - x.val := sub_pos.2 x.property
            simp [Real.exp_log hx])
          right_inv := fun t ↦ by simp
          continuous_toFun := (continuous_const.sub continuous_subtype_val).log
            fun x ↦ (sub_pos.2 x.property).ne'
          continuous_invFun := (continuous_const.sub Real.continuous_exp).subtype_mk _ }
      exact ⟨e1.trans e2⟩
    · have hIeq : I₀ = univ := by
        refine eq_univ_of_forall fun r ↦ ?_
        have hnotlb : ¬∀ x ∈ I₀, r ≤ x := fun h ↦ hbelow ⟨r, h⟩
        have hnotub : ¬∀ x ∈ I₀, x ≤ r := fun h ↦ habove ⟨r, h⟩
        push Not at hnotlb hnotub
        obtain ⟨u, huI, hur⟩ := hnotlb
        obtain ⟨v, hvI, hvr⟩ := hnotub
        exact hIord.out huI hvI ⟨hur.le, hvr.le⟩
      exact ⟨(Homeomorph.setCongr hIeq).trans (Homeomorph.Set.univ ℝ)⟩

/-- Swapping two disjoint clopen subsets `C₁` and `C₂` via a homeomorphism `e : C₁ ≃ₜ C₂`. -/
private def swapClopenHomeomorph {C₁ C₂ : Set X} (hC₁ : IsClopen C₁) (hC₂ : IsClopen C₂)
    (hdisj : Disjoint C₁ C₂) (e : C₁ ≃ₜ C₂) : X ≃ₜ X := by
  classical
  let toFun : X → X := fun x ↦
    if h1 : x ∈ C₁ then (e ⟨x, h1⟩).val
    else if h2 : x ∈ C₂ then (e.symm ⟨x, h2⟩).val
    else x
  have hcont : Continuous toFun := by
    rw [continuous_def]
    intro W hWo
    have hpre : toFun ⁻¹' W =
        (Subtype.val '' (e ⁻¹' (Subtype.val ⁻¹' W))) ∪
        (Subtype.val '' (e.symm ⁻¹' (Subtype.val ⁻¹' W))) ∪
        (W \ (C₁ ∪ C₂)) := by
      ext x
      simp only [mem_preimage, mem_union, mem_image, Set.mem_sdiff]
      by_cases h1 : x ∈ C₁
      · have h2 : x ∉ C₂ := Set.disjoint_left.1 hdisj h1
        simp only [toFun, h1, ↓reduceDIte, h2, not_true_eq_false, and_false, or_false]
        constructor
        · intro hx; exact Or.inl ⟨⟨x, h1⟩, hx, rfl⟩
        · rintro (⟨⟨y, hy⟩, hgy, rfl⟩ | ⟨⟨y, hy⟩, _, rfl⟩)
          · exact hgy
          · exact (h2 hy).elim
      · by_cases h2 : x ∈ C₂
        · simp only [toFun, h1, h2, ↓reduceDIte, or_true, not_true_eq_false, and_false, or_false]
          constructor
          · intro hx; exact Or.inr ⟨⟨x, h2⟩, hx, rfl⟩
          · rintro (⟨⟨y, hy⟩, _, rfl⟩ | ⟨⟨y, hy⟩, hgy, rfl⟩)
            · exact (h1 hy).elim
            · exact hgy
        · simp only [toFun, h1, h2, ↓reduceDIte, or_self, not_false_eq_true, and_true]
          constructor
          · intro hx; exact Or.inr hx
          · rintro ((⟨⟨y, hy⟩, _, rfl⟩ | ⟨⟨y, hy⟩, _, rfl⟩) | hx)
            · exact (h1 hy).elim
            · exact (h2 hy).elim
            · exact hx
    rw [hpre]
    have hA : IsOpen (Subtype.val '' (e ⁻¹' (Subtype.val ⁻¹' W))) :=
      hC₁.isOpen.isOpenMap_subtype_val _
        ((hWo.preimage continuous_subtype_val).preimage e.continuous)
    have hB : IsOpen (Subtype.val '' (e.symm ⁻¹' (Subtype.val ⁻¹' W))) :=
      hC₂.isOpen.isOpenMap_subtype_val _
        ((hWo.preimage continuous_subtype_val).preimage e.symm.continuous)
    have hC : IsOpen (W \ (C₁ ∪ C₂)) := hWo.sdiff (hC₁.isClosed.union hC₂.isClosed)
    exact (hA.union hB).union hC
  have hinv : ∀ x, toFun (toFun x) = x := fun x ↦ by
    by_cases h1 : x ∈ C₁
    · have h2 : (e ⟨x, h1⟩).val ∈ C₂ := (e ⟨x, h1⟩).property
      have h1' : (e ⟨x, h1⟩).val ∉ C₁ := Set.disjoint_right.1 hdisj h2
      simp [toFun, h1, h1', h2]
    · by_cases h2 : x ∈ C₂
      · have h1' : (e.symm ⟨x, h2⟩).val ∈ C₁ := (e.symm ⟨x, h2⟩).property
        simp [toFun, h1, h2, h1']
      · simp [toFun, h1, h2]
  exact
    { toFun := toFun
      invFun := toFun
      left_inv := hinv
      right_inv := hinv
      continuous_toFun := hcont
      continuous_invFun := hcont }

/-- Every locally connected, countable dense homogeneous space embeddable in `ℝ` with no
isolated points is homogeneous. -/
theorem locallyConnected_embeddableInRealLine_cdh_noIsolatedPoint_homogeneous
    [LocallyConnectedSpace X] [EmbeddableInRealLine X] [CountableDenseHomogeneousSpace X]
    (hnoiso : ¬HasIsolatedPoint X) : HomogeneousSpace X := by
  obtain ⟨f, hf⟩ := EmbeddableInRealLine.out (X := X)
  have hcomp_nt : ∀ x : X, (connectedComponent x).Nontrivial := fun x ↦ by
    by_contra hsub
    have hsing_sub : (connectedComponent x).Subsingleton := fun a ha b hb ↦ by
      by_contra hab; exact hsub ⟨a, ha, b, hb, hab⟩
    have hsing : ({x} : Set X) = connectedComponent x :=
      Subset.antisymm (singleton_subset_iff.2 mem_connectedComponent)
        fun y hy ↦ hsing_sub hy mem_connectedComponent
    exact hnoiso ⟨x, hsing ▸ isOpen_connectedComponent⟩
  have hcomp_real : ∀ x : X, Nonempty (connectedComponent x ≃ₜ ℝ) := fun x ↦ by
    have hUo : IsOpen (f '' connectedComponent x) :=
      isOpen_image_connectedComponent_of_no_endpoints hf fun y _ ↦
        embeddableInRealLine_cdh_no_component_endpoints y (hcomp_nt y)
    have hUord : (f '' connectedComponent x).OrdConnected :=
      (isPreconnected_connectedComponent.image f hf.continuous.continuousOn).ordConnected
    obtain ⟨e⟩ := nonempty_homeomorph_real_of_open_interval hUo hUord
      ⟨f x, x, mem_connectedComponent, rfl⟩
    let ef : connectedComponent x ≃ₜ (f '' connectedComponent x) :=
      { toFun := fun z ↦ ⟨f z.val, z.val, z.property, rfl⟩
        invFun := fun r ↦ ⟨r.property.choose, r.property.choose_spec.1⟩
        left_inv := fun z ↦ Subtype.ext (hf.injective (by
          have h := (show ∃ w ∈ connectedComponent x, f w = f z.val from ⟨z.val, z.property, rfl⟩)
          exact h.choose_spec.2))
        right_inv := fun r ↦ Subtype.ext r.property.choose_spec.2
        continuous_toFun := (hf.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := by
          rw [Topology.IsInducing.subtypeVal.continuous_iff, hf.isInducing.continuous_iff]
          have heq : (f ∘ Subtype.val ∘ fun r : f '' connectedComponent x ↦
              (⟨r.property.choose, r.property.choose_spec.1⟩ : connectedComponent x)) =
              Subtype.val := by
            ext r; exact r.property.choose_spec.2
          rw [heq]
          exact continuous_subtype_val }
    exact ⟨ef.trans e⟩
  refine ⟨fun x y ↦ ?_⟩
  by_cases hsame : connectedComponent x = connectedComponent y
  · obtain ⟨ex⟩ := hcomp_real x
    have hyC : y ∈ connectedComponent x := hsame ▸ mem_connectedComponent
    let tx : ℝ ≃ₜ ℝ := Homeomorph.addRight (ex ⟨y, hyC⟩ - ex ⟨x, mem_connectedComponent⟩)
    let eC : connectedComponent x ≃ₜ connectedComponent x := (ex.trans tx).trans ex.symm
    have hcl : IsClopen (connectedComponent x) :=
      ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    refine ⟨extendClopenHomeomorph hcl eC, ?_⟩
    simp [extendClopenHomeomorph, mem_connectedComponent, eC, tx]
  · obtain ⟨ex⟩ := hcomp_real x
    obtain ⟨ey⟩ := hcomp_real y
    let tx : ℝ ≃ₜ ℝ := Homeomorph.addRight (ey ⟨y, mem_connectedComponent⟩ -
      ex ⟨x, mem_connectedComponent⟩)
    let eXY : connectedComponent x ≃ₜ connectedComponent y := (ex.trans tx).trans ey.symm
    have hclx : IsClopen (connectedComponent x) :=
      ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    have hcly : IsClopen (connectedComponent y) :=
      ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    have hdisj : Disjoint (connectedComponent x) (connectedComponent y) := by
      refine Set.disjoint_left.2 fun z hzx hzy ↦ hsame ?_
      exact (connectedComponent_eq hzx).trans (connectedComponent_eq hzy).symm
    refine ⟨swapClopenHomeomorph hclx hcly hdisj eXY, ?_⟩
    simp [swapClopenHomeomorph, mem_connectedComponent, eXY, tx]

/-- Helper: every nonempty open interval in `ℝ` contains a non-rational number. -/
private theorem exists_mem_Ioo_not_rat {a b : ℝ} (hab : a < b) :
    ∃ r ∈ Ioo a b, r ∉ range ((↑) : ℚ → ℝ) := by
  by_contra hall
  push Not at hall
  have hsub : Ioo a b ⊆ range ((↑) : ℚ → ℝ) := fun r hr ↦ hall r hr
  have hcnt : (Ioo a b).Countable := (countable_range ((↑) : ℚ → ℝ)).mono hsub
  have hcard : Cardinal.mk (Ioo a b) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.2 hcnt.to_subtype
  rw [Cardinal.mk_Ioo_real hab] at hcard
  exact (not_le_of_gt Cardinal.aleph0_lt_continuum) hcard

/-- Helper: a subset of `ℝ` that is dense in `Ioi 0` or `Ici r₀` has the subtype order topology. -/
private theorem orderTopology_of_dense_in_Ioi {S : Set ℝ}
    (hd : ∀ a b : ℝ, 0 < a → a < b → ∃ r ∈ S, a < r ∧ r < b)
    (hpos : ∀ x ∈ S, 0 < x) : OrderTopology S := by
  refine ⟨le_antisymm ?_ ?_⟩
  · change _ ≤ TopologicalSpace.generateFrom _
    rw [le_generateFrom_iff_subset_isOpen]
    rintro _ ⟨a, rfl | rfl⟩
    · exact isOpen_Ioi.preimage continuous_subtype_val
    · exact isOpen_Iio.preimage continuous_subtype_val
  · let tOrd : TopologicalSpace S :=
      TopologicalSpace.generateFrom {s : Set S | ∃ a, s = Ioi a ∨ s = Iio a}
    intro U hUo
    change IsOpen[tOrd] U
    rw [@isOpen_iff_forall_mem_open S tOrd]
    intro x hxU
    rw [isOpen_induced_iff] at hUo
    obtain ⟨W, hWo, hWU⟩ := hUo
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hWo.mem_nhds (by
      have : x ∈ Subtype.val ⁻¹' W := hWU.symm ▸ hxU; exact this))
    let δ := min ε (x.val / 2)
    have hδ : 0 < δ := lt_min hε (half_pos (hpos x.val x.property))
    obtain ⟨a, haS, ha1, ha2⟩ := hd (x.val - δ) x.val
      (by linarith [min_le_right ε (x.val / 2), hpos x.val x.property]) (by linarith)
    obtain ⟨b, hbS, hb1, hb2⟩ := hd x.val (x.val + δ) (hpos x.val x.property) (by linarith)
    refine ⟨Ioi ⟨a, haS⟩ ∩ Iio ⟨b, hbS⟩, fun y ⟨hya, hyb⟩ ↦ ?_,
      @IsOpen.inter S tOrd _ _
        (TopologicalSpace.isOpen_generateFrom_of_mem ⟨⟨a, haS⟩, Or.inl rfl⟩)
        (TopologicalSpace.isOpen_generateFrom_of_mem ⟨⟨b, hbS⟩, Or.inr rfl⟩),
      ⟨ha2, hb1⟩⟩
    have hyW : y ∈ Subtype.val ⁻¹' W := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : a < y.val := hya
      have h2 : y.val < b := hyb
      have hδε : δ ≤ ε := min_le_left _ _
      constructor <;> linarith)
    rwa [hWU] at hyW

/-- Helper: a subset of `ℝ` with minimum `r₀` that is dense in `Ioi r₀` has the order topology. -/
private theorem orderTopology_of_dense_in_Ici {S : Set ℝ} {r₀ : ℝ}
    (hge : ∀ x ∈ S, r₀ ≤ x)
    (hd : ∀ a b : ℝ, r₀ < a → a < b → ∃ r ∈ S, a < r ∧ r < b) : OrderTopology S := by
  refine ⟨le_antisymm ?_ ?_⟩
  · change _ ≤ TopologicalSpace.generateFrom _
    rw [le_generateFrom_iff_subset_isOpen]
    rintro _ ⟨a, rfl | rfl⟩
    · exact isOpen_Ioi.preimage continuous_subtype_val
    · exact isOpen_Iio.preimage continuous_subtype_val
  · let tOrd : TopologicalSpace S :=
      TopologicalSpace.generateFrom {s : Set S | ∃ a, s = Ioi a ∨ s = Iio a}
    intro U hUo
    change IsOpen[tOrd] U
    rw [@isOpen_iff_forall_mem_open S tOrd]
    intro x hxU
    rw [isOpen_induced_iff] at hUo
    obtain ⟨W, hWo, hWU⟩ := hUo
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hWo.mem_nhds (by
      have : x ∈ Subtype.val ⁻¹' W := hWU.symm ▸ hxU; exact this))
    by_cases hxr : x.val = r₀
    · obtain ⟨b, hbS, hb1, hb2⟩ := hd (r₀ + ε / 4) (r₀ + ε / 2) (by linarith) (by linarith)
      refine ⟨Iio ⟨b, hbS⟩, fun y hyb ↦ ?_,
        TopologicalSpace.isOpen_generateFrom_of_mem ⟨⟨b, hbS⟩, Or.inr rfl⟩,
        by change x.val < b; linarith⟩
      have hyW : y ∈ Subtype.val ⁻¹' W := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 : r₀ ≤ y.val := hge y.val y.property
        have h2 : y.val < b := hyb
        constructor <;> linarith)
      rwa [hWU] at hyW
    · have hxgt : r₀ < x.val := lt_of_le_of_ne (hge x.val x.property) (Ne.symm hxr)
      let δ := min ε ((x.val - r₀) / 2)
      have hδ : 0 < δ := lt_min hε (half_pos (sub_pos.2 hxgt))
      obtain ⟨a, haS, ha1, ha2⟩ := hd (x.val - δ) x.val
        (by linarith [min_le_right ε ((x.val - r₀) / 2)]) (by linarith)
      obtain ⟨b, hbS, hb1, hb2⟩ := hd x.val (x.val + δ) hxgt (by linarith)
      refine ⟨Ioi ⟨a, haS⟩ ∩ Iio ⟨b, hbS⟩, fun y ⟨hya, hyb⟩ ↦ ?_,
        @IsOpen.inter S tOrd _ _
          (TopologicalSpace.isOpen_generateFrom_of_mem ⟨⟨a, haS⟩, Or.inl rfl⟩)
          (TopologicalSpace.isOpen_generateFrom_of_mem ⟨⟨b, hbS⟩, Or.inr rfl⟩),
        ⟨ha2, hb1⟩⟩
      have hyW : y ∈ Subtype.val ⁻¹' W := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 : a < y.val := hya
        have h2 : y.val < b := hyb
        have hδε : δ ≤ ε := min_le_left _ _
        constructor <;> linarith)
      rwa [hWU] at hyW

/-- Helper: the Baire space `ℕ → ℕ` admits a compatible linear order with no minimum and no
maximum. -/
private theorem baireSpace_orderable_noMin_noMax :
    ∃ o : LinearOrder (ℕ → ℕ), @OrderTopology (ℕ → ℕ) _ o.toPreorder ∧
      (∀ x : ℕ → ℕ, ∃ y : ℕ → ℕ, o.lt y x) ∧ (∀ x : ℕ → ℕ, ∃ y : ℕ → ℕ, o.lt x y) := by
  let A : Set ℝ := {x : ℝ | 0 < x ∧ x ∉ range ((↑) : ℚ → ℝ)}
  have hAne : A.Nonempty := by
    obtain ⟨r, ⟨hr0, _⟩, hrnot⟩ := exists_mem_Ioo_not_rat (a := 0) (b := 1) zero_lt_one
    exact ⟨r, hr0, hrnot⟩
  have _ : Nonempty A := hAne.to_subtype
  have hAgd : IsGδ A := by
    have heq : A = Ioi (0 : ℝ) ∩ ⋂ q : ℚ, ({(q : ℝ)} : Set ℝ)ᶜ := by
      ext x
      simp only [A, mem_ofPred_eq, mem_inter_iff, mem_Ioi, mem_iInter, mem_compl_iff,
        mem_singleton_iff, mem_range, not_exists]
      exact ⟨fun ⟨h0, hq⟩ ↦ ⟨h0, fun q hxq ↦ hq q hxq.symm⟩,
        fun ⟨h0, hq⟩ ↦ ⟨h0, fun q hqx ↦ hq q hqx.symm⟩⟩
    rw [heq]
    exact isOpen_Ioi.isGδ.inter (IsGδ.iInter_of_isOpen fun _ ↦ isClosed_singleton.isOpen_compl)
  have _ : IsCompletelyMetrizableSpace A := hAgd.isCompletelyMetrizableSpace
  have hA_td : TotallyDisconnectedSpace A := by
    refine ⟨fun s _ hs x hx y hy ↦ ?_⟩
    by_contra hxy
    have hord : (Subtype.val '' s : Set ℝ).OrdConnected :=
      (hs.image Subtype.val continuous_subtype_val.continuousOn).ordConnected
    have haux : ∀ {u v : A}, u ∈ s → v ∈ s → u.val < v.val → False := fun {u v} hu hv huv ↦ by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn huv
      obtain ⟨z, _, hzq⟩ := hord.out ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ ⟨hq1.le, hq2.le⟩
      exact z.property.2 ⟨q, hzq.symm⟩
    rcases lt_or_gt_of_ne (fun h ↦ hxy (Subtype.ext h)) with hlt | hgt
    · exact haux hx hy hlt
    · exact haux hy hx hgt
  have _ : EmbeddableInRealLine A := ⟨Subtype.val, Topology.IsEmbedding.subtypeVal⟩
  have _ : PunctiformSpace A := totallyDisconnected_punctiform
  have _ : ZeroDimensionalSpace A := embeddableInRealLine_punctiform_zeroDimensional
  have hA_nlc : NowhereLocallyCompactSpace A := by
    rw [nowhereLocallyCompactSpace_iff_no_compact_nhds]
    rintro x ⟨K, hKnhds, hKcmp⟩
    obtain ⟨U, hUK, hUo, hxU⟩ := mem_nhds_iff.1 hKnhds
    rw [isOpen_induced_iff] at hUo
    obtain ⟨W, hWo, hWU⟩ := hUo
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hWo.mem_nhds (by
      have : x ∈ Subtype.val ⁻¹' W := hWU.symm ▸ hxU; exact this))
    let δ := min ε (x.val / 2)
    have hδ : 0 < δ := lt_min hε (half_pos x.property.1)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x.val < x.val + δ / 2 by linarith)
    have hKcl : IsClosed (Subtype.val '' K) := (hKcmp.image continuous_subtype_val).isClosed
    have hq_mem : (q : ℝ) ∈ closure (Subtype.val '' K) := by
      rw [Metric.mem_closure_iff]
      intro η hη
      let η' := min η (δ / 4)
      have hη' : 0 < η' := lt_min hη (by linarith)
      obtain ⟨r, ⟨hr1, hr2⟩, hrnot⟩ :=
        exists_mem_Ioo_not_rat (a := (q : ℝ)) (b := (q : ℝ) + η') (by linarith)
      have hrpos : 0 < r := by linarith [x.property.1]
      have hrW : r ∈ W := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hδε : δ ≤ ε := min_le_left _ _
        have hηδ : η' ≤ δ / 4 := min_le_right _ _
        constructor <;> linarith)
      have hrK : (⟨r, hrpos, hrnot⟩ : A) ∈ K := hUK (by rw [← hWU]; exact hrW)
      refine ⟨r, ⟨⟨r, hrpos, hrnot⟩, hrK, rfl⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]
      have hηη : η' ≤ η := min_le_left _ _
      constructor <;> linarith
    rw [hKcl.closure_eq] at hq_mem
    rcases hq_mem with ⟨z, _, hzq⟩
    exact z.property.2 ⟨q, hzq.symm⟩
  obtain ⟨e⟩ :=
    nonempty_homeomorph_baireSpace_of_nowhereLocallyCompact_zeroDimensional_polish (X := A)
  have hAord : OrderTopology A := orderTopology_of_dense_in_Ioi
    (fun a b ha hab ↦ by
      obtain ⟨r, ⟨hr1, hr2⟩, hrnot⟩ := exists_mem_Ioo_not_rat hab
      exact ⟨r, ⟨ha.trans hr1, hrnot⟩, hr1, hr2⟩)
    (fun _ hx ↦ hx.1)
  let oB : LinearOrder (ℕ → ℕ) := LinearOrder.lift' e.symm e.symm.injective
  have hBord : @OrderTopology (ℕ → ℕ) _ oB.toPreorder :=
    orderTopology_lift_of_homeomorph e.symm inferInstance hAord
  refine ⟨oB, hBord, fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨r, ⟨hr1, hr2⟩, hrnot⟩ :=
      exists_mem_Ioo_not_rat (a := 0) (b := (e.symm x).val) (e.symm x).property.1
    refine ⟨e ⟨r, hr1, hrnot⟩, ?_⟩
    change (e.symm (e ⟨r, hr1, hrnot⟩)).val < (e.symm x).val
    simpa using hr2
  · obtain ⟨r, ⟨hr1, hr2⟩, hrnot⟩ :=
      exists_mem_Ioo_not_rat (a := (e.symm x).val) (b := (e.symm x).val + 1) (by linarith)
    have hr0 : 0 < r := (e.symm x).property.1.trans hr1
    refine ⟨e ⟨r, hr0, hrnot⟩, ?_⟩
    change (e.symm x).val < (e.symm (e ⟨r, hr0, hrnot⟩)).val
    simpa using hr1

/-- Helper: the Baire space `ℕ → ℕ` admits a compatible linear order with a minimum and no
maximum. -/
private theorem baireSpace_orderable_hasMin_noMax :
    ∃ o : LinearOrder (ℕ → ℕ), @OrderTopology (ℕ → ℕ) _ o.toPreorder ∧
      (∃ m : ℕ → ℕ, ∀ x : ℕ → ℕ, o.le m x) ∧ (∀ x : ℕ → ℕ, ∃ y : ℕ → ℕ, o.lt x y) := by
  obtain ⟨r₀, ⟨hr₀_pos, _⟩, hr₀_not⟩ := exists_mem_Ioo_not_rat (a := 0) (b := 1) zero_lt_one
  let A : Set ℝ := {x : ℝ | r₀ ≤ x ∧ x ∉ range ((↑) : ℚ → ℝ)}
  have _ : Nonempty A := ⟨⟨r₀, le_rfl, hr₀_not⟩⟩
  have hAgd : IsGδ A := by
    have heq : A = Ici r₀ ∩ ⋂ q : ℚ, ({(q : ℝ)} : Set ℝ)ᶜ := by
      ext x
      simp only [A, mem_ofPred_eq, mem_inter_iff, mem_Ici, mem_iInter, mem_compl_iff,
        mem_singleton_iff, mem_range, not_exists]
      exact ⟨fun ⟨h0, hq⟩ ↦ ⟨h0, fun q hxq ↦ hq q hxq.symm⟩,
        fun ⟨h0, hq⟩ ↦ ⟨h0, fun q hqx ↦ hq q hqx.symm⟩⟩
    rw [heq]
    exact isClosed_Ici.isGδ.inter (IsGδ.iInter_of_isOpen fun _ ↦ isClosed_singleton.isOpen_compl)
  have _ : IsCompletelyMetrizableSpace A := hAgd.isCompletelyMetrizableSpace
  have hA_td : TotallyDisconnectedSpace A := by
    refine ⟨fun s _ hs x hx y hy ↦ ?_⟩
    by_contra hxy
    have hord : (Subtype.val '' s : Set ℝ).OrdConnected :=
      (hs.image Subtype.val continuous_subtype_val.continuousOn).ordConnected
    have haux : ∀ {u v : A}, u ∈ s → v ∈ s → u.val < v.val → False := fun {u v} hu hv huv ↦ by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn huv
      obtain ⟨z, _, hzq⟩ := hord.out ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ ⟨hq1.le, hq2.le⟩
      exact z.property.2 ⟨q, hzq.symm⟩
    rcases lt_or_gt_of_ne (fun h ↦ hxy (Subtype.ext h)) with hlt | hgt
    · exact haux hx hy hlt
    · exact haux hy hx hgt
  have _ : EmbeddableInRealLine A := ⟨Subtype.val, Topology.IsEmbedding.subtypeVal⟩
  have _ : PunctiformSpace A := totallyDisconnected_punctiform
  have _ : ZeroDimensionalSpace A := embeddableInRealLine_punctiform_zeroDimensional
  have hA_nlc : NowhereLocallyCompactSpace A := by
    rw [nowhereLocallyCompactSpace_iff_no_compact_nhds]
    rintro x ⟨K, hKnhds, hKcmp⟩
    obtain ⟨U, hUK, hUo, hxU⟩ := mem_nhds_iff.1 hKnhds
    rw [isOpen_induced_iff] at hUo
    obtain ⟨W, hWo, hWU⟩ := hUo
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hWo.mem_nhds (by
      have : x ∈ Subtype.val ⁻¹' W := hWU.symm ▸ hxU; exact this))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x.val < x.val + ε / 2 by linarith)
    have hKcl : IsClosed (Subtype.val '' K) := (hKcmp.image continuous_subtype_val).isClosed
    have hq_mem : (q : ℝ) ∈ closure (Subtype.val '' K) := by
      rw [Metric.mem_closure_iff]
      intro η hη
      let η' := min η (ε / 4)
      have hη' : 0 < η' := lt_min hη (by linarith)
      obtain ⟨r, ⟨hr1, hr2⟩, hrnot⟩ :=
        exists_mem_Ioo_not_rat (a := (q : ℝ)) (b := (q : ℝ) + η') (by linarith)
      have hrge : r₀ ≤ r := le_trans x.property.1 (by linarith)
      have hrW : r ∈ W := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hηε : η' ≤ ε / 4 := min_le_right _ _
        constructor <;> linarith)
      have hrK : (⟨r, hrge, hrnot⟩ : A) ∈ K := hUK (by rw [← hWU]; exact hrW)
      refine ⟨r, ⟨⟨r, hrge, hrnot⟩, hrK, rfl⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]
      have hηη : η' ≤ η := min_le_left _ _
      constructor <;> linarith
    rw [hKcl.closure_eq] at hq_mem
    rcases hq_mem with ⟨z, _, hzq⟩
    exact z.property.2 ⟨q, hzq.symm⟩
  obtain ⟨e⟩ :=
    nonempty_homeomorph_baireSpace_of_nowhereLocallyCompact_zeroDimensional_polish (X := A)
  have hAord : OrderTopology A := orderTopology_of_dense_in_Ici
    (fun _ hx ↦ hx.1)
    (fun a b ha hab ↦ by
      obtain ⟨r, ⟨hr1, hr2⟩, hrnot⟩ := exists_mem_Ioo_not_rat hab
      exact ⟨r, ⟨(ha.trans hr1).le, hrnot⟩, hr1, hr2⟩)
  let oB : LinearOrder (ℕ → ℕ) := LinearOrder.lift' e.symm e.symm.injective
  have hBord : @OrderTopology (ℕ → ℕ) _ oB.toPreorder :=
    orderTopology_lift_of_homeomorph e.symm inferInstance hAord
  refine ⟨oB, hBord, ⟨e ⟨r₀, le_rfl, hr₀_not⟩, fun x ↦ ?_⟩, fun x ↦ ?_⟩
  · change (e.symm (e ⟨r₀, le_rfl, hr₀_not⟩)).val ≤ (e.symm x).val
    simpa using (e.symm x).property.1
  · obtain ⟨r, ⟨hr1, _⟩, hrnot⟩ :=
      exists_mem_Ioo_not_rat (a := (e.symm x).val) (b := (e.symm x).val + 1) (by linarith)
    have hrge : r₀ ≤ r := (e.symm x).property.1.trans hr1.le
    refine ⟨e ⟨r, hrge, hrnot⟩, ?_⟩
    change (e.symm x).val < (e.symm (e ⟨r, hrge, hrnot⟩)).val
    simpa using hr1

/-- Helper: when the right endpoint of `A` and the left endpoint of `B` match (either both exist
or neither exists), the lexicographic order on `A ⊕ B` induces the disjoint-sum topology. -/
private theorem sum_lex_orderTopology {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B]
    [LinearOrder A] [OrderTopology A] [LinearOrder B] [OrderTopology B]
    (hmatch : ((∃ mA : A, ∀ a, a ≤ mA) ∧ (∃ mB : B, ∀ b, mB ≤ b)) ∨
      ((∀ a : A, ∃ a' : A, a < a') ∧ (∀ b : B, ∃ b' : B, b' < b))) :
    ∃ o : LinearOrder (A ⊕ B), @OrderTopology (A ⊕ B) _ o.toPreorder ∧
      (∀ x y : A ⊕ B, o.lt x y ↔ toLex x < toLex y) := by
  let tLex : TopologicalSpace (A ⊕ₗ B) := TopologicalSpace.induced ofLex inferInstance
  let _ : TopologicalSpace (A ⊕ₗ B) := tLex
  let eLex : (A ⊕ B) ≃ₜ (A ⊕ₗ B) :=
    { toEquiv := toLex
      continuous_toFun := continuous_induced_rng.2 continuous_id
      continuous_invFun := continuous_induced_dom }
  have hisOpen_lex : ∀ S : Set (A ⊕ₗ B),
      IsOpen S ↔ IsOpen (Sum.inl ⁻¹' (toLex ⁻¹' S)) ∧ IsOpen (Sum.inr ⁻¹' (toLex ⁻¹' S)) := by
    intro S
    rw [← eLex.isOpen_preimage]
    exact isOpen_sum_iff
  have hlt_inl : ∀ a₁ a₂ : A, toLex (Sum.inl a₁ : A ⊕ B) < toLex (Sum.inl a₂) ↔ a₁ < a₂ :=
    fun _ _ ↦ by simp
  have hlt_inr : ∀ b₁ b₂ : B, toLex (Sum.inr b₁ : A ⊕ B) < toLex (Sum.inr b₂) ↔ b₁ < b₂ :=
    fun _ _ ↦ by simp
  have hlt_lr : ∀ (a : A) (b : B), toLex (Sum.inl a : A ⊕ B) < toLex (Sum.inr b) :=
    fun a b ↦ Sum.Lex.sep a b
  have hnot_rl : ∀ (b : B) (a : A), ¬(toLex (Sum.inr b : A ⊕ B) < toLex (Sum.inl a)) :=
    fun _ _ h ↦ by cases h
  have hLexOrd : OrderTopology (A ⊕ₗ B) := by
    refine OrderTopology.mk (le_antisymm ?_ ?_)
    · change tLex ≤ TopologicalSpace.generateFrom _
      rw [le_generateFrom_iff_subset_isOpen]
      rintro _ ⟨x, rfl | rfl⟩
      · rw [mem_ofPred_eq, hisOpen_lex]
        obtain ⟨x, rfl⟩ := toLex.surjective x
        rcases x with a | b
        · constructor
          · have : Sum.inl ⁻¹' (toLex ⁻¹' Ioi (toLex (Sum.inl a : A ⊕ B))) = Ioi a := by
              ext z; simp [hlt_inl]
            rw [this]; exact isOpen_Ioi
          · have : Sum.inr ⁻¹' (toLex ⁻¹' Ioi (toLex (Sum.inl a : A ⊕ B))) = univ := by
              ext z; simp [hlt_lr]
            rw [this]; exact isOpen_univ
        · constructor
          · have : Sum.inl ⁻¹' (toLex ⁻¹' Ioi (toLex (Sum.inr b : A ⊕ B))) = ∅ := by
              ext z; simp [hnot_rl]
            rw [this]; exact isOpen_empty
          · have : Sum.inr ⁻¹' (toLex ⁻¹' Ioi (toLex (Sum.inr b : A ⊕ B))) = Ioi b := by
              ext z; simp [hlt_inr]
            rw [this]; exact isOpen_Ioi
      · rw [mem_ofPred_eq, hisOpen_lex]
        obtain ⟨x, rfl⟩ := toLex.surjective x
        rcases x with a | b
        · constructor
          · have : Sum.inl ⁻¹' (toLex ⁻¹' Iio (toLex (Sum.inl a : A ⊕ B))) = Iio a := by
              ext z; simp [hlt_inl]
            rw [this]; exact isOpen_Iio
          · have : Sum.inr ⁻¹' (toLex ⁻¹' Iio (toLex (Sum.inl a : A ⊕ B))) = ∅ := by
              ext z; simp [hnot_rl]
            rw [this]; exact isOpen_empty
        · constructor
          · have : Sum.inl ⁻¹' (toLex ⁻¹' Iio (toLex (Sum.inr b : A ⊕ B))) = univ := by
              ext z; simp [hlt_lr]
            rw [this]; exact isOpen_univ
          · have : Sum.inr ⁻¹' (toLex ⁻¹' Iio (toLex (Sum.inr b : A ⊕ B))) = Iio b := by
              ext z; simp [hlt_inr]
            rw [this]; exact isOpen_Iio
    · let tOrd : TopologicalSpace (A ⊕ₗ B) := Preorder.topology (A ⊕ₗ B)
      have hIoi_o : ∀ x : A ⊕ₗ B, IsOpen[tOrd] (Ioi x) := fun x ↦
        TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, Or.inl rfl⟩
      have hIio_o : ∀ x : A ⊕ₗ B, IsOpen[tOrd] (Iio x) := fun x ↦
        TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, Or.inr rfl⟩
      let inlL : A → A ⊕ₗ B := fun a ↦ toLex (Sum.inl a)
      let inrL : B → A ⊕ₗ B := fun b ↦ toLex (Sum.inr b)
      have hinlL_inj : Function.Injective inlL := toLex.injective.comp Sum.inl_injective
      have hinrL_inj : Function.Injective inrL := toLex.injective.comp Sum.inr_injective
      have hA_open : IsOpen[tOrd] (range inlL) := by
        rcases hmatch with ⟨⟨_, _⟩, ⟨mB, hmB⟩⟩ | ⟨hnoMaxA, _⟩
        · have heq : range inlL = Iio (inrL mB) := by
            ext x
            obtain ⟨x, rfl⟩ := toLex.surjective x
            rcases x with a | b
            · simp [inlL, inrL, hlt_lr]
            · simp only [mem_range, inlL, inrL, Equiv.apply_eq_iff_eq, reduceCtorEq, exists_false,
                mem_Iio, false_iff]
              exact (hlt_inr b mB).not.2 (not_lt.2 (hmB b))
          rw [heq]; exact hIio_o _
        · have heq : range inlL = ⋃ a : A, Iio (inlL a) := by
            ext x
            obtain ⟨x, rfl⟩ := toLex.surjective x
            rcases x with a | b
            · simp only [mem_range, inlL, Equiv.apply_eq_iff_eq, Sum.inl.injEq, exists_eq,
                mem_iUnion, mem_Iio, hlt_inl, true_iff]
              exact hnoMaxA a
            · simp only [mem_range, inlL, Equiv.apply_eq_iff_eq, reduceCtorEq, exists_false,
                mem_iUnion, mem_Iio, false_iff, not_exists]
              intro a; exact hnot_rl b a
          rw [heq]
          exact @isOpen_iUnion (A ⊕ₗ B) _ tOrd _ fun a ↦ hIio_o (inlL a)
      have hB_open : IsOpen[tOrd] (range inrL) := by
        rcases hmatch with ⟨⟨mA, hmA⟩, ⟨_, _⟩⟩ | ⟨_, hnoMinB⟩
        · have heq : range inrL = Ioi (inlL mA) := by
            ext x
            obtain ⟨x, rfl⟩ := toLex.surjective x
            rcases x with a | b
            · simp only [mem_range, inlL, inrL, Equiv.apply_eq_iff_eq, reduceCtorEq, exists_false,
                mem_Ioi, false_iff]
              exact (hlt_inl mA a).not.2 (not_lt.2 (hmA a))
            · simp [inlL, inrL, hlt_lr]
          rw [heq]; exact hIoi_o _
        · have heq : range inrL = ⋃ b : B, Ioi (inrL b) := by
            ext x
            obtain ⟨x, rfl⟩ := toLex.surjective x
            rcases x with a | b
            · simp only [mem_range, inrL, Equiv.apply_eq_iff_eq, reduceCtorEq, exists_false,
                mem_iUnion, mem_Ioi, false_iff, not_exists]
              intro b; exact hnot_rl b a
            · simp only [mem_range, inrL, Equiv.apply_eq_iff_eq, Sum.inr.injEq, exists_eq,
                mem_iUnion, mem_Ioi, hlt_inr, true_iff]
              exact hnoMinB b
          rw [heq]
          exact @isOpen_iUnion (A ⊕ₗ B) _ tOrd _ fun b ↦ hIoi_o (inrL b)
      have hliftA : ∀ S : Set A, IsOpen S → IsOpen[tOrd] (inlL '' S) := by
        intro S hSo
        rw [OrderTopology.topology_eq_generate_intervals (α := A)] at hSo
        induction hSo with
        | basic s hs =>
          rcases hs with ⟨a, rfl | rfl⟩
          · have heq : inlL '' Ioi a = range inlL ∩ Ioi (inlL a) := by
              ext x; obtain ⟨x, rfl⟩ := toLex.surjective x
              rcases x with a' | b' <;> simp [inlL, hlt_inl]
            rw [heq]; exact hA_open.inter (hIoi_o _)
          · have heq : inlL '' Iio a = Iio (inlL a) := by
              ext x; obtain ⟨x, rfl⟩ := toLex.surjective x
              rcases x with a' | b' <;> simp [inlL, hlt_inl, hnot_rl]
            rw [heq]; exact hIio_o _
        | univ => rw [image_univ]; exact hA_open
        | inter s t _ _ ihs iht =>
          rw [image_inter hinlL_inj]; exact ihs.inter iht
        | sUnion T _ ih =>
          rw [image_sUnion]
          exact @isOpen_sUnion _ tOrd _ fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸ ih s hs
      have hliftB : ∀ S : Set B, IsOpen S → IsOpen[tOrd] (inrL '' S) := by
        intro S hSo
        rw [OrderTopology.topology_eq_generate_intervals (α := B)] at hSo
        induction hSo with
        | basic s hs =>
          rcases hs with ⟨b, rfl | rfl⟩
          · have heq : inrL '' Ioi b = Ioi (inrL b) := by
              ext x; obtain ⟨x, rfl⟩ := toLex.surjective x
              rcases x with a' | b' <;> simp [inrL, hlt_inr, hnot_rl]
            rw [heq]; exact hIoi_o _
          · have heq : inrL '' Iio b = range inrL ∩ Iio (inrL b) := by
              ext x; obtain ⟨x, rfl⟩ := toLex.surjective x
              rcases x with a' | b' <;> simp [inrL, hlt_inr]
            rw [heq]; exact hB_open.inter (hIio_o _)
        | univ => rw [image_univ]; exact hB_open
        | inter s t _ _ ihs iht =>
          rw [image_inter hinrL_inj]; exact ihs.inter iht
        | sUnion T _ ih =>
          rw [image_sUnion]
          exact @isOpen_sUnion _ tOrd _ fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸ ih s hs
      intro U hUo
      rw [hisOpen_lex] at hUo
      have heq : U = (inlL '' (Sum.inl ⁻¹' (toLex ⁻¹' U))) ∪
          (inrL '' (Sum.inr ⁻¹' (toLex ⁻¹' U))) := by
        ext x; obtain ⟨x, rfl⟩ := toLex.surjective x
        rcases x with a | b <;> simp [inlL, inrL]
      rw [heq]
      exact (hliftA _ hUo.1).union (hliftB _ hUo.2)
  exact ⟨LinearOrder.lift' eLex eLex.injective,
    orderTopology_lift_of_homeomorph eLex inferInstance hLexOrd, fun _ _ ↦ Iff.rfl⟩

/-- Simplified concatenation of two linearly ordered spaces whose boundary endpoints match,
preserving the disjoint-sum topology and tracking lack of maximum. -/
private theorem sum_linearlyOrderable_noMax {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B]
    (oA : LinearOrder A) (hA : @OrderTopology A _ oA.toPreorder)
    (oB : LinearOrder B) (hB : @OrderTopology B _ oB.toPreorder)
    (hBne : Nonempty B)
    (hBnoMax : ∀ b : B, ∃ b' : B, oB.lt b b')
    (hmatch : ((∃ mA : A, ∀ a, oA.le a mA) ∧ (∃ mB : B, ∀ b, oB.le mB b)) ∨
      ((∀ a : A, ∃ a' : A, oA.lt a a') ∧ (∀ b : B, ∃ b' : B, oB.lt b' b))) :
    ∃ o : LinearOrder (A ⊕ B), @OrderTopology (A ⊕ B) _ o.toPreorder ∧
      (∀ x : A ⊕ B, ∃ y : A ⊕ B, o.lt x y) := by
  let _ : LinearOrder A := oA
  let _ : LinearOrder B := oB
  have _ : OrderTopology A := hA
  have _ : OrderTopology B := hB
  obtain ⟨oSum, hord, hlt⟩ := sum_lex_orderTopology hmatch
  refine ⟨oSum, hord, fun x ↦ ?_⟩
  rcases x with a | b
  · obtain ⟨b₀⟩ := hBne
    exact ⟨Sum.inr b₀, (hlt _ _).2 (Sum.Lex.sep a b₀)⟩
  · obtain ⟨b', hb'⟩ := hBnoMax b
    exact ⟨Sum.inr b', (hlt _ _).2 (Sum.Lex.inr hb')⟩

/-- Helper: splitting a space into three pairwise disjoint clopen pieces `W`, `N`, `U` gives a
homeomorphism `(W ⊕ N) ⊕ U ≃ₜ X`. -/
private def threeClopenSplitHomeo {U W N : Set X} (hUcl : IsClopen U) (hWcl : IsClopen W)
    (hNcl : IsClopen N) (hWU : Disjoint W U) (hNU : Disjoint N U) (hWN : Disjoint W N)
    (hcov : ∀ x : X, x ∈ U ∨ x ∈ W ∨ x ∈ N) : (W ⊕ N) ⊕ U ≃ₜ X := by
  classical
  let toFun : (W ⊕ N) ⊕ U → X :=
    Sum.elim (Sum.elim Subtype.val Subtype.val) Subtype.val
  let invFun : X → (W ⊕ N) ⊕ U := fun x ↦
    if hu : x ∈ U then Sum.inr ⟨x, hu⟩
    else if hw : x ∈ W then Sum.inl (Sum.inl ⟨x, hw⟩)
    else Sum.inl (Sum.inr ⟨x, (hcov x).resolve_left hu |>.resolve_left hw⟩)
  have hto_cont : Continuous toFun :=
    (continuous_subtype_val.sumElim continuous_subtype_val).sumElim continuous_subtype_val
  have hinv_cont : Continuous invFun := by
    rw [continuous_def]
    intro O hOo
    rw [isOpen_sum_iff, isOpen_sum_iff] at hOo
    have hpre : invFun ⁻¹' O =
        (Subtype.val '' (Sum.inl ⁻¹' (Sum.inl ⁻¹' O) : Set W)) ∪
        (Subtype.val '' (Sum.inr ⁻¹' (Sum.inl ⁻¹' O) : Set N)) ∪
        (Subtype.val '' (Sum.inr ⁻¹' O : Set U)) := by
      ext x
      simp only [mem_preimage, mem_union, mem_image]
      by_cases hu : x ∈ U
      · have hnotW : x ∉ W := Set.disjoint_right.1 hWU hu
        have hnotN : x ∉ N := Set.disjoint_right.1 hNU hu
        simp only [invFun, hu, ↓reduceDIte]
        constructor
        · intro hx; exact Or.inr ⟨⟨x, hu⟩, hx, rfl⟩
        · rintro ((⟨w, _, rfl⟩ | ⟨n, _, rfl⟩) | ⟨u, huO, rfl⟩)
          · exact (hnotW w.property).elim
          · exact (hnotN n.property).elim
          · exact huO
      · by_cases hw : x ∈ W
        · have hnotN : x ∉ N := Set.disjoint_left.1 hWN hw
          simp only [invFun, hu, hw, ↓reduceDIte]
          constructor
          · intro hx; exact Or.inl (Or.inl ⟨⟨x, hw⟩, hx, rfl⟩)
          · rintro ((⟨w, hwO, rfl⟩ | ⟨n, _, rfl⟩) | ⟨u, _, rfl⟩)
            · exact hwO
            · exact (hnotN n.property).elim
            · exact (hu u.property).elim
        · simp only [invFun, hu, hw, ↓reduceDIte]
          constructor
          · intro hx
            exact Or.inl (Or.inr ⟨⟨x, (hcov x).resolve_left hu |>.resolve_left hw⟩, hx, rfl⟩)
          · rintro ((⟨w, _, rfl⟩ | ⟨n, hnO, rfl⟩) | ⟨u, _, rfl⟩)
            · exact (hw w.property).elim
            · exact hnO
            · exact (hu u.property).elim
    rw [hpre]
    exact ((hWcl.isOpen.isOpenMap_subtype_val _ hOo.1.1).union
      (hNcl.isOpen.isOpenMap_subtype_val _ hOo.1.2)).union
      (hUcl.isOpen.isOpenMap_subtype_val _ hOo.2)
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := fun p ↦ by
        rcases p with (⟨w, hw⟩ | ⟨n, hn⟩) | ⟨u, hu⟩
        · have hnu : w ∉ U := Set.disjoint_left.1 hWU hw
          simp [toFun, invFun, hnu, hw]
        · have hnu : n ∉ U := Set.disjoint_left.1 hNU hn
          have hnw : n ∉ W := Set.disjoint_right.1 hWN hn
          simp [toFun, invFun, hnu, hnw]
        · simp [toFun, invFun, hu]
      right_inv := fun x ↦ by
        by_cases hu : x ∈ U
        · simp [toFun, invFun, hu]
        · by_cases hw : x ∈ W
          · simp [toFun, invFun, hu, hw]
          · simp [toFun, invFun, hu, hw]
      continuous_toFun := hto_cont
      continuous_invFun := hinv_cont }

/-- Helper: an embedding into an open subset of `ℝ` induces a compatible linear order with no
minimum. -/
private theorem orderable_noMin_of_open_real_image {f : X → ℝ} (hf : Topology.IsEmbedding f)
    {U : Set X} (hU_img_open : IsOpen (f '' U)) :
    ∃ oU : LinearOrder U, @OrderTopology U _ oU.toPreorder ∧
      (∀ u : U, ∃ u' : U, oU.lt u' u) := by
  let efU : U ≃ₜ (f '' U) :=
    { toFun := fun u ↦ ⟨f u.val, u.val, u.property, rfl⟩
      invFun := fun r ↦ ⟨r.property.choose, r.property.choose_spec.1⟩
      left_inv := fun u ↦ Subtype.ext (hf.injective (by
        have h := (show ∃ w ∈ U, f w = f u.val from ⟨u.val, u.property, rfl⟩)
        exact h.choose_spec.2))
      right_inv := fun r ↦ Subtype.ext r.property.choose_spec.2
      continuous_toFun := (hf.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        rw [Topology.IsInducing.subtypeVal.continuous_iff, hf.isInducing.continuous_iff]
        have heq : (f ∘ Subtype.val ∘ fun r : f '' U ↦
            (⟨r.property.choose, r.property.choose_spec.1⟩ : U)) = Subtype.val := by
          ext r; exact r.property.choose_spec.2
        rw [heq]; exact continuous_subtype_val }
  have hfU_ord : OrderTopology (f '' U) := isOpen_real_subset_orderTopology hU_img_open
  let oU : LinearOrder U := LinearOrder.lift' efU efU.injective
  have hUord : @OrderTopology U _ oU.toPreorder :=
    orderTopology_lift_of_homeomorph efU inferInstance hfU_ord
  refine ⟨oU, hUord, fun u ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hU_img_open.mem_nhds ⟨u.val, u.property, rfl⟩)
  have hmem : f u.val - ε / 2 ∈ f '' U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  obtain ⟨u', hu'U, hfu'⟩ := hmem
  refine ⟨⟨u', hu'U⟩, ?_⟩
  change f u' < f u.val
  linarith

/-- Every non-locally-compact countable dense homogeneous Polish space embeddable in `ℝ` is
linearly orderable. -/
theorem not_locallyCompact_embeddableInRealLine_cdh_polish_linearlyOrderable
    [IsCompletelyMetrizableSpace X] [EmbeddableInRealLine X] [CountableDenseHomogeneousSpace X]
    (hnlc : ¬LocallyCompactSpace X) :
    ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder := by
  obtain ⟨f, hf⟩ := EmbeddableInRealLine.out (X := X)
  have _ : SecondCountableTopology X := hf.isInducing.secondCountableTopology
  let U : Set X := {x : X | (connectedComponent x).Nontrivial}
  have hU_img_open : IsOpen (f '' U) := by
    have heq : f '' U = ⋃ x : U, f '' connectedComponent x.val := by
      ext r
      simp only [mem_image, mem_iUnion]
      constructor
      · rintro ⟨x, hxU, rfl⟩
        exact ⟨⟨x, hxU⟩, x, mem_connectedComponent, rfl⟩
      · rintro ⟨⟨x, hxU⟩, y, hyC, rfl⟩
        have hCeq : connectedComponent y = connectedComponent x := (connectedComponent_eq hyC).symm
        exact ⟨y, show (connectedComponent y).Nontrivial from hCeq ▸ hxU, rfl⟩
    rw [heq]
    exact isOpen_iUnion fun x ↦
      isOpen_image_connectedComponent_of_no_endpoints hf fun y hy ↦
        embeddableInRealLine_cdh_no_component_endpoints y
          ((connectedComponent_eq hy).symm ▸ x.property)
  have hUo : IsOpen U := by
    have heq : U = f ⁻¹' (f '' U) := (preimage_image_eq U hf.injective).symm
    rw [heq]
    exact hU_img_open.preimage hf.continuous
  have hU_inv : ∀ h : X ≃ₜ X, h '' U = U := by
    intro h
    ext y
    simp only [mem_image, U, mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← image_connectedComponent_homeo h]
      obtain ⟨a, ha, b, hb, hab⟩ := hx
      exact ⟨h a, ⟨a, ha, rfl⟩, h b, ⟨b, hb, rfl⟩, fun heq ↦ hab (h.injective heq)⟩
    · intro hy
      refine ⟨h.symm y, ?_, h.apply_symm_apply y⟩
      rw [← image_connectedComponent_homeo h.symm]
      obtain ⟨a, ha, b, hb, hab⟩ := hy
      exact ⟨h.symm a, ⟨a, ha, rfl⟩, h.symm b, ⟨b, hb, rfl⟩,
        fun heq ↦ hab (h.symm.injective heq)⟩
  have hUcl : IsClopen U := cdh_secondCountable_invariant_open_isClopen hUo hU_inv
  let Z : Set X := Uᶜ
  have hZcl : IsClopen Z := hUcl.compl
  let W : Set X := {x : X | x ∈ Z ∧ ∃ K ∈ 𝓝 x, IsCompact K}
  have hWo : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hxZ, K, hKnhds, hKcmp⟩
    refine Filter.mem_of_superset
      (Filter.inter_mem (hZcl.isOpen.mem_nhds hxZ) (interior_mem_nhds.2 hKnhds)) ?_
    rintro y ⟨hyZ, hyint⟩
    exact ⟨hyZ, K, mem_interior_iff_mem_nhds.1 hyint, hKcmp⟩
  have hW_inv : ∀ h : X ≃ₜ X, h '' W = W := by
    intro h
    ext y
    simp only [mem_image, W, mem_ofPred_eq]
    have hZinv : h '' Z = Z := by
      dsimp only [Z]; rw [image_compl_eq h.bijective, hU_inv h]
    constructor
    · rintro ⟨x, ⟨hxZ, K, hKnhds, hKcmp⟩, rfl⟩
      refine ⟨hZinv ▸ ⟨x, hxZ, rfl⟩, h '' K, ?_, hKcmp.image h.continuous⟩
      have hmem : h x ∈ interior (h '' K) := by
        rw [← h.image_interior]
        exact ⟨x, mem_interior_iff_mem_nhds.2 hKnhds, rfl⟩
      exact mem_interior_iff_mem_nhds.1 hmem
    · rintro ⟨hyZ, K, hKnhds, hKcmp⟩
      have hsymZ : h.symm y ∈ Z := by
        have : y ∈ h '' Z := hZinv.symm ▸ hyZ
        rcases this with ⟨x, hxZ, hxy⟩
        exact h.injective (hxy.trans (h.apply_symm_apply y).symm) ▸ hxZ
      refine ⟨h.symm y, ⟨hsymZ, h.symm '' K, ?_, hKcmp.image h.symm.continuous⟩,
        h.apply_symm_apply y⟩
      have hmem : h.symm y ∈ interior (h.symm '' K) := by
        rw [← h.symm.image_interior]
        exact ⟨y, mem_interior_iff_mem_nhds.2 hKnhds, rfl⟩
      exact mem_interior_iff_mem_nhds.1 hmem
  have hWcl : IsClopen W := cdh_secondCountable_invariant_open_isClopen hWo hW_inv
  let N : Set X := Z \ W
  have hNcl : IsClopen N := hZcl.diff hWcl
  have hNne : N.Nonempty := by
    by_contra hNe
    rw [not_nonempty_iff_eq_empty] at hNe
    apply hnlc
    have _ : WeaklyLocallyCompactSpace X := by
      refine ⟨fun x ↦ ?_⟩
      by_cases hxU : x ∈ U
      · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hU_img_open.mem_nhds ⟨x, hxU, rfl⟩)
        let K : Set X := f ⁻¹' Icc (f x - ε / 2) (f x + ε / 2)
        have hKcmp : IsCompact K := by
          rw [hf.isInducing.isCompact_iff]
          have himg : f '' K = Icc (f x - ε / 2) (f x + ε / 2) := by
            ext r
            simp only [mem_image, K, mem_preimage]
            refine ⟨fun ⟨_, hr, h⟩ ↦ h ▸ hr, fun hr ↦ ?_⟩
            have hrU : r ∈ f '' U := hball (by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
            obtain ⟨z, _, rfl⟩ := hrU
            exact ⟨z, hr, rfl⟩
          rw [himg]; exact isCompact_Icc
        refine ⟨K, hKcmp, Filter.mem_of_superset
          ((isOpen_Ioo.preimage hf.continuous).mem_nhds
            (show f x ∈ Ioo (f x - ε / 2) (f x + ε / 2) from ⟨by linarith, by linarith⟩))
          fun z hz ↦ ⟨hz.1.le, hz.2.le⟩⟩
      · have hxZ : x ∈ Z := hxU
        have hxW : x ∈ W := by
          by_contra hxnotW
          have : x ∈ N := ⟨hxZ, hxnotW⟩
          rw [hNe] at this; exact this
        obtain ⟨_, K, hKnhds, hKcmp⟩ := hxW
        exact ⟨K, hKcmp, hKnhds⟩
    exact inferInstance
  -- Establish zero-dimensionality of `W` and `N`, and `N ≃ₜ (ℕ → ℕ)`
  have hZ_zd : ∀ S : Set X, S ⊆ Z → ZeroDimensionalSpace S := fun S hSZ ↦ by
    have _ : EmbeddableInRealLine S := ⟨f ∘ Subtype.val, hf.comp Topology.IsEmbedding.subtypeVal⟩
    have _ : TotallyDisconnectedSpace S := by
      refine ⟨fun s _ hs a ha b hb ↦ ?_⟩
      have hsub : Subtype.val '' s ⊆ connectedComponent a.val :=
        (hs.image Subtype.val continuous_subtype_val.continuousOn).subset_connectedComponent
          ⟨a, ha, rfl⟩
      have hsing : (connectedComponent a.val).Subsingleton := by
        by_contra hnt
        exact hSZ a.property (Set.not_subsingleton_iff.1 hnt)
      exact Subtype.ext (hsing (hsub ⟨a, ha, rfl⟩) (hsub ⟨b, hb, rfl⟩))
    have _ : PunctiformSpace S := totallyDisconnected_punctiform
    exact embeddableInRealLine_punctiform_zeroDimensional
  have _ : ZeroDimensionalSpace W := hZ_zd W fun _ hx ↦ hx.1
  have _ : ZeroDimensionalSpace N := hZ_zd N fun _ hx ↦ hx.1
  have _ : Nonempty N := hNne.to_subtype
  have _ : IsCompletelyMetrizableSpace N := hNcl.isClosed.isCompletelyMetrizableSpace
  have hN_nlc : NowhereLocallyCompactSpace N := by
    rw [nowhereLocallyCompactSpace_iff_no_compact_nhds]
    rintro ⟨x, hxN⟩ ⟨K, hKnhds, hKcmp⟩
    have hxW : x ∈ W := ⟨hxN.1, Subtype.val '' K, by
      have hint : (⟨x, hxN⟩ : N) ∈ interior K := mem_interior_iff_mem_nhds.2 hKnhds
      have hmem : x ∈ Subtype.val '' interior K := ⟨⟨x, hxN⟩, hint, rfl⟩
      exact Filter.mem_of_superset
        ((hNcl.isOpen.isOpenMap_subtype_val _ isOpen_interior).mem_nhds hmem)
        (image_mono interior_subset), hKcmp.image continuous_subtype_val⟩
    exact hxN.2 hxW
  obtain ⟨eN⟩ :=
    nonempty_homeomorph_baireSpace_of_nowhereLocallyCompact_zeroDimensional_polish (X := N)
  -- Linear order on `W` via Herrlich
  obtain ⟨oW, hWord⟩ := zeroDimensional_secondCountable_t1_linearlyOrderable (X := W)
  -- Linear order on `W ⊕ N` with no maximum
  have hWN : ∃ o : LinearOrder (W ⊕ N), @OrderTopology (W ⊕ N) _ o.toPreorder ∧
      (∀ p : W ⊕ N, ∃ q : W ⊕ N, o.lt p q) := by
    by_cases hWmax : ∃ mW : W, ∀ w : W, oW.le w mW
    · obtain ⟨oB, hBord, ⟨mB, hmB⟩, hBnoMax⟩ := baireSpace_orderable_hasMin_noMax
      let _ : LinearOrder (ℕ → ℕ) := oB
      let oN : LinearOrder N := LinearOrder.lift' eN eN.injective
      have hNord : @OrderTopology N _ oN.toPreorder :=
        orderTopology_lift_of_homeomorph eN oB hBord
      exact sum_linearlyOrderable_noMax oW hWord oN hNord inferInstance
        (fun n ↦ let ⟨b, hb⟩ := hBnoMax (eN n); ⟨eN.symm b, by
          change oB.lt (eN n) (eN (eN.symm b)); simpa using hb⟩)
        (Or.inl ⟨hWmax, ⟨eN.symm mB, fun n ↦ by
          change oB.le (eN (eN.symm mB)) (eN n); simpa using hmB (eN n)⟩⟩)
    · push Not at hWmax
      obtain ⟨oB, hBord, hBnoMin, hBnoMax⟩ := baireSpace_orderable_noMin_noMax
      let _ : LinearOrder (ℕ → ℕ) := oB
      let oN : LinearOrder N := LinearOrder.lift' eN eN.injective
      have hNord : @OrderTopology N _ oN.toPreorder :=
        orderTopology_lift_of_homeomorph eN oB hBord
      exact sum_linearlyOrderable_noMax oW hWord oN hNord inferInstance
        (fun n ↦ let ⟨b, hb⟩ := hBnoMax (eN n); ⟨eN.symm b, by
          change oB.lt (eN n) (eN (eN.symm b)); simpa using hb⟩)
        (Or.inr ⟨fun w ↦ hWmax w,
          fun n ↦ let ⟨b, hb⟩ := hBnoMin (eN n); ⟨eN.symm b, by
            change oB.lt (eN (eN.symm b)) (eN n); simpa using hb⟩⟩)
  obtain ⟨oWN, hWNord, hWNnoMax⟩ := hWN
  obtain ⟨oU, hUord, hUnoMin⟩ := orderable_noMin_of_open_real_image hf hU_img_open
  let _ : LinearOrder (W ⊕ N) := oWN
  let _ : LinearOrder U := oU
  have _ : OrderTopology (W ⊕ N) := hWNord
  have _ : OrderTopology U := hUord
  obtain ⟨oAll, hAllord, _⟩ := sum_lex_orderTopology (Or.inr ⟨hWNnoMax, hUnoMin⟩)
  let eSplit : (W ⊕ N) ⊕ U ≃ₜ X := threeClopenSplitHomeo hUcl hWcl hNcl
    (Set.disjoint_left.2 fun _ hw hu ↦ hw.1 hu)
    (Set.disjoint_left.2 fun _ hn hu ↦ hn.1 hu)
    (Set.disjoint_left.2 fun _ hw hn ↦ hn.2 hw)
    fun x ↦ by
      by_cases hu : x ∈ U
      · exact Or.inl hu
      · by_cases hw : x ∈ W
        · exact Or.inr (Or.inl hw)
        · exact Or.inr (Or.inr ⟨hu, hw⟩)
  exact linearlyOrderable_of_homeomorph eSplit ⟨oAll, hAllord⟩

end RealLineAndOrder

/-! ### Section 4: Base-space evaluations -/

section BaseSpaces

/-! #### 4.1: `three-real-lines` and `four-real-lines` -/

/-- Helper: disjoint sum of two spaces embeddable in `ℝ` embeds in `ℝ`. -/
private theorem embeddableInRealLine_sum {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [EmbeddableInRealLine A] [EmbeddableInRealLine B] : EmbeddableInRealLine (A ⊕ B) := by
  obtain ⟨fA, hfA⟩ := EmbeddableInRealLine.out (X := A)
  obtain ⟨fB, hfB⟩ := EmbeddableInRealLine.out (X := B)
  let eR : ℝ ≃ₜ Ioo (-1 : ℝ) 1 :=
    { toFun := fun t ↦ ⟨t / (1 + |t|), by
        have hden : 0 < 1 + |t| := by positivity
        change -1 < t / (1 + |t|) ∧ t / (1 + |t|) < 1
        rw [lt_div_iff₀ hden, div_lt_iff₀ hden]
        constructor <;> linarith [neg_abs_le t, le_abs_self t]⟩
      invFun := fun y ↦ y.val / (1 - |y.val|)
      left_inv := fun t ↦ by
        have h1 : 0 < 1 + |t| := by positivity
        have habs : |t / (1 + |t|)| = |t| / (1 + |t|) := by rw [abs_div, abs_of_pos h1]
        have h2 : 1 - |t| / (1 + |t|) = 1 / (1 + |t|) := by field_simp [h1.ne']; ring
        dsimp only; rw [habs, h2]; field_simp [h1.ne']
      right_inv := fun y ↦ Subtype.ext (by
        have h1 : 0 < 1 - |y.val| := by have := abs_lt.2 y.property; linarith
        have habs : |y.val / (1 - |y.val|)| = |y.val| / (1 - |y.val|) := by
          rw [abs_div, abs_of_pos h1]
        have h2 : 1 + |y.val| / (1 - |y.val|) = 1 / (1 - |y.val|) := by
          field_simp [h1.ne']; ring
        dsimp only; rw [habs, h2]; field_simp [h1.ne'])
      continuous_toFun := Continuous.subtype_mk
        (continuous_id.div (continuous_const.add continuous_abs)
          fun t ↦ (by positivity : (0 : ℝ) < 1 + |t|).ne') fun t ↦ by
        have hden : 0 < 1 + |t| := by positivity
        change -1 < t / (1 + |t|) ∧ t / (1 + |t|) < 1
        rw [lt_div_iff₀ hden, div_lt_iff₀ hden]
        constructor <;> linarith [neg_abs_le t, le_abs_self t]
      continuous_invFun := continuous_subtype_val.div
        (continuous_const.sub continuous_subtype_val.abs)
        fun y ↦ by have := abs_lt.2 y.property; linarith }
  let gA : A → ℝ := fun a ↦ (eR (fA a)).val
  let gB : B → ℝ := fun b ↦ (eR (fB b)).val + 4
  have hgA_emb : Topology.IsEmbedding gA :=
    (Topology.IsEmbedding.subtypeVal.comp eR.isEmbedding).comp hfA
  have hgB_emb : Topology.IsEmbedding gB :=
    ((Homeomorph.addRight (4 : ℝ)).isEmbedding.comp
      (Topology.IsEmbedding.subtypeVal.comp eR.isEmbedding)).comp hfB
  have hdisj_rng : ∀ a b, gA a < 2 ∧ 2 < gB b := fun a b ↦
    ⟨by linarith [(eR (fA a)).property.2], by linarith [(eR (fB b)).property.1]⟩
  let g : A ⊕ B → ℝ := Sum.elim gA gB
  have hg_cont : Continuous g := hgA_emb.continuous.sumElim hgB_emb.continuous
  have hg_inj : Injective g := by
    rintro (a₁ | b₁) (a₂ | b₂) h
    · exact congrArg Sum.inl (hgA_emb.injective h)
    · exfalso; dsimp [g] at h; linarith [(hdisj_rng a₁ b₂).1, (hdisj_rng a₁ b₂).2]
    · exfalso; dsimp [g] at h; linarith [(hdisj_rng a₂ b₁).1, (hdisj_rng a₂ b₁).2]
    · exact congrArg Sum.inr (hgB_emb.injective h)
  have hg_ind : Topology.IsInducing g := by
    rw [Topology.isInducing_iff]
    ext U
    constructor
    · intro hUo
      rw [isOpen_sum_iff] at hUo
      obtain ⟨WA, hWAo, hWA⟩ := hgA_emb.isInducing.isOpen_iff.1 hUo.1
      obtain ⟨WB, hWBo, hWB⟩ := hgB_emb.isInducing.isOpen_iff.1 hUo.2
      refine ⟨(WA ∩ Iio 2) ∪ (WB ∩ Ioi 2),
        (hWAo.inter isOpen_Iio).union (hWBo.inter isOpen_Ioi), ?_⟩
      ext (a | b)
      · simp only [mem_preimage, mem_union, mem_inter_iff, mem_Iio, mem_Ioi, g, Sum.elim_inl]
        have hlt : gA a < 2 := by linarith [(eR (fA a)).property.2]
        have hnotgt : ¬(2 < gA a) := not_lt.2 hlt.le
        simp only [hlt, and_true, hnotgt, and_false, or_false]
        exact (Set.ext_iff.1 hWA a)
      · simp only [mem_preimage, mem_union, mem_inter_iff, mem_Iio, mem_Ioi, g, Sum.elim_inr]
        have hgt : 2 < gB b := by linarith [(eR (fB b)).property.1]
        have hnotlt : ¬(gB b < 2) := not_lt.2 hgt.le
        simp only [hnotlt, and_false, false_or, hgt, and_true]
        exact (Set.ext_iff.1 hWB b)
    · rintro ⟨W, hWo, rfl⟩
      exact hWo.preimage hg_cont
  exact ⟨g, ⟨hg_ind, hg_inj⟩⟩

/-- Homeomorphism `(ℝ ⊕ ℝ) ⊕ ℝ ≃ₜ Fin 3 × ℝ`. -/
private def threeRealLinesHomeoFin3 : ((ℝ ⊕ ℝ) ⊕ ℝ) ≃ₜ (Fin 3 × ℝ) := by
  let toFun : ((ℝ ⊕ ℝ) ⊕ ℝ) → Fin 3 × ℝ :=
    Sum.elim (Sum.elim (fun r ↦ (0, r)) (fun r ↦ (1, r))) (fun r ↦ (2, r))
  let invFun : Fin 3 × ℝ → ((ℝ ⊕ ℝ) ⊕ ℝ) := fun p ↦
    match p.1 with
    | ⟨0, _⟩ => Sum.inl (Sum.inl p.2)
    | ⟨1, _⟩ => Sum.inl (Sum.inr p.2)
    | ⟨2, _⟩ => Sum.inr p.2
  have hto : Continuous toFun :=
    ((continuous_const.prodMk continuous_id).sumElim
      (continuous_const.prodMk continuous_id)).sumElim
      (continuous_const.prodMk continuous_id)
  have hinv : Continuous invFun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨k, r⟩
    have hmem : ({k} : Set (Fin 3)) ×ˢ univ ∈ 𝓝 (k, r) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod ((isOpen_discrete {k}).mem_nhds rfl) univ_mem
    fin_cases k
    · refine ((continuous_inl.comp continuous_inl).comp continuous_snd).continuousAt.congr ?_
      filter_upwards [hmem] with p hp
      have hp1 : p.1 = 0 := hp.1
      simp [invFun, hp1]
    · refine ((continuous_inl.comp continuous_inr).comp continuous_snd).continuousAt.congr ?_
      filter_upwards [hmem] with p hp
      have hp1 : p.1 = 1 := hp.1
      simp [invFun, hp1]
    · refine (continuous_inr.comp continuous_snd).continuousAt.congr ?_
      filter_upwards [hmem] with p hp
      have hp1 : p.1 = 2 := hp.1
      simp [invFun, hp1]
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := by
        rintro ((r | r) | r) <;> rfl
      right_inv := by
        rintro ⟨k, r⟩
        fin_cases k <;> rfl
      continuous_toFun := hto
      continuous_invFun := hinv }

/-- `(ℝ ⊕ ℝ) ⊕ ℝ` embeds into `ℝ`. -/
theorem threeRealLines_embeddableInRealLine : EmbeddableInRealLine ((ℝ ⊕ ℝ) ⊕ ℝ) := by
  have _ : EmbeddableInRealLine ℝ := realLine_embeddableInRealLine
  have _ : EmbeddableInRealLine (ℝ ⊕ ℝ) := embeddableInRealLine_sum
  exact embeddableInRealLine_sum

/-- `(ℝ ⊕ ℝ) ⊕ ℝ` admits a topological group structure (as `Fin 3 × ℝ` via `ZMod 3`). -/
theorem threeRealLines_admitsTopologicalGroupStructure :
    AdmitsTopologicalGroupStructure ((ℝ ⊕ ℝ) ⊕ ℝ) := by
  let _ : TopologicalSpace (ZMod 3) := ⊥
  have _ : DiscreteTopology (ZMod 3) := ⟨rfl⟩
  have _ : IsTopologicalAddGroup (ZMod 3) :=
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  have hZ : AdmitsTopologicalGroupStructure (ZMod 3) := admitsTopologicalGroupStructure_of_addGroup
  let eFZ : Fin 3 ≃ₜ ZMod 3 :=
    { toEquiv := (ZMod.finEquiv 3).toEquiv
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  have hF : AdmitsTopologicalGroupStructure (Fin 3) :=
    (Homeomorph.admitsTopologicalGroupStructure_iff eFZ).2 hZ
  have hR : AdmitsTopologicalGroupStructure ℝ := realLine_admitsTopologicalGroupStructure
  have hP : AdmitsTopologicalGroupStructure (Fin 3 × ℝ) := prod_admitsTopologicalGroupStructure
  exact (Homeomorph.admitsTopologicalGroupStructure_iff threeRealLinesHomeoFin3).2 hP

/-- `(ℝ ⊕ ℝ) ⊕ ℝ` is bihomogeneous. -/
theorem threeRealLines_bihomogeneous : BihomogeneousSpace ((ℝ ⊕ ℝ) ⊕ ℝ) := by
  have _ : AdmitsTopologicalGroupStructure ((ℝ ⊕ ℝ) ⊕ ℝ) :=
    threeRealLines_admitsTopologicalGroupStructure
  exact admitsTopologicalGroupStructure_bihomogeneous

/-- `(ℝ ⊕ ℝ) ⊕ ℝ` is homogeneous. -/
theorem threeRealLines_homogeneous : HomogeneousSpace ((ℝ ⊕ ℝ) ⊕ ℝ) := by
  have _ : BihomogeneousSpace ((ℝ ⊕ ℝ) ⊕ ℝ) := threeRealLines_bihomogeneous
  exact bihomogeneous_homogeneous

/-- `(ℝ ⊕ ℝ) ⊕ ℝ` is countable dense homogeneous. -/
theorem threeRealLines_countableDenseHomogeneous :
    CountableDenseHomogeneousSpace ((ℝ ⊕ ℝ) ⊕ ℝ) := by
  have _ : CountableDenseHomogeneousSpace ℝ := realLine_countableDenseHomogeneous
  have hP : CountableDenseHomogeneousSpace (Fin 3 × ℝ) := prod_cdh_of_discrete_cdh
  exact (Homeomorph.countableDenseHomogeneousSpace_iff threeRealLinesHomeoFin3).2 hP

/-- `(ℝ ⊕ ℝ) ⊕ ℝ` is linearly orderable. -/
theorem threeRealLines_linearlyOrderable :
    ∃ o : LinearOrder ((ℝ ⊕ ℝ) ⊕ ℝ), @OrderTopology ((ℝ ⊕ ℝ) ⊕ ℝ) _ o.toPreorder := by
  have _ : EmbeddableInRealLine ((ℝ ⊕ ℝ) ⊕ ℝ) := threeRealLines_embeddableInRealLine
  have _ : HomogeneousSpace ((ℝ ⊕ ℝ) ⊕ ℝ) := threeRealLines_homogeneous
  have hntd : ¬TotallyDisconnectedSpace ((ℝ ⊕ ℝ) ⊕ ℝ) := fun h ↦ by
    have hconn : IsPreconnected (range (Sum.inl ∘ Sum.inl : ℝ → (ℝ ⊕ ℝ) ⊕ ℝ)) :=
      isPreconnected_range (continuous_inl.comp continuous_inl)
    have hsub := h.isTotallyDisconnected_univ _ (subset_univ _) hconn
    have h01 := hsub ⟨0, rfl⟩ ⟨1, rfl⟩
    have : (0 : ℝ) = 1 := Sum.inl_injective (Sum.inl_injective h01)
    norm_num at this
  exact embeddableInRealLine_homogeneous_not_totallyDisconnected_linearlyOrderable hntd

/-- `(ℝ ⊕ ℝ) ⊕ ℝ` has no isolated points. -/
theorem threeRealLines_not_hasIsolatedPoint : ¬HasIsolatedPoint ((ℝ ⊕ ℝ) ⊕ ℝ) := by
  rintro ⟨x, hx⟩
  rcases x with (r | r) | r
  · have hopen : IsOpen ({r} : Set ℝ) := by
      have : ({r} : Set ℝ) =
          (Sum.inl ∘ Sum.inl : ℝ → (ℝ ⊕ ℝ) ⊕ ℝ) ⁻¹' {Sum.inl (Sum.inl r)} := by ext t; simp
      rw [this]; exact hx.preimage (continuous_inl.comp continuous_inl)
    exact not_isOpen_singleton r hopen
  · have hopen : IsOpen ({r} : Set ℝ) := by
      have : ({r} : Set ℝ) =
          (Sum.inl ∘ Sum.inr : ℝ → (ℝ ⊕ ℝ) ⊕ ℝ) ⁻¹' {Sum.inl (Sum.inr r)} := by ext t; simp
      rw [this]; exact hx.preimage (continuous_inl.comp continuous_inr)
    exact not_isOpen_singleton r hopen
  · have hopen : IsOpen ({r} : Set ℝ) := by
      have : ({r} : Set ℝ) =
          (Sum.inr : ℝ → (ℝ ⊕ ℝ) ⊕ ℝ) ⁻¹' {Sum.inr r} := by ext t; simp
      rw [this]; exact hx.preimage continuous_inr
    exact not_isOpen_singleton r hopen

/-- `(ℝ ⊕ ℝ) ⊕ (ℝ ⊕ ℝ)` admits a topological group structure. -/
theorem fourRealLines_admitsTopologicalGroupStructure :
    AdmitsTopologicalGroupStructure ((ℝ ⊕ ℝ) ⊕ (ℝ ⊕ ℝ)) := by
  have _ : AdmitsTopologicalGroupStructure ℝ := realLine_admitsTopologicalGroupStructure
  have _ : AdmitsTopologicalGroupStructure (ℝ ⊕ ℝ) := sum_admitsTopologicalGroupStructure_self
  exact sum_admitsTopologicalGroupStructure_self

/-- `(ℝ ⊕ ℝ) ⊕ (ℝ ⊕ ℝ)` is bihomogeneous. -/
theorem fourRealLines_bihomogeneous : BihomogeneousSpace ((ℝ ⊕ ℝ) ⊕ (ℝ ⊕ ℝ)) := by
  have _ : AdmitsTopologicalGroupStructure ((ℝ ⊕ ℝ) ⊕ (ℝ ⊕ ℝ)) :=
    fourRealLines_admitsTopologicalGroupStructure
  exact admitsTopologicalGroupStructure_bihomogeneous

/-- `(ℝ ⊕ ℝ) ⊕ (ℝ ⊕ ℝ)` is homogeneous. -/
theorem fourRealLines_homogeneous : HomogeneousSpace ((ℝ ⊕ ℝ) ⊕ (ℝ ⊕ ℝ)) := by
  have _ : BihomogeneousSpace ((ℝ ⊕ ℝ) ⊕ (ℝ ⊕ ℝ)) := fourRealLines_bihomogeneous
  exact bihomogeneous_homogeneous

/-- `(ℝ ⊕ ℝ) ⊕ (ℝ ⊕ ℝ)` embeds into `ℝ`. -/
theorem fourRealLines_embeddableInRealLine : EmbeddableInRealLine ((ℝ ⊕ ℝ) ⊕ (ℝ ⊕ ℝ)) := by
  have _ : EmbeddableInRealLine ℝ := realLine_embeddableInRealLine
  have _ : EmbeddableInRealLine (ℝ ⊕ ℝ) := embeddableInRealLine_sum
  exact embeddableInRealLine_sum

/-- `(ℝ ⊕ ℝ) ⊕ (ℝ ⊕ ℝ)` is countable dense homogeneous. -/
theorem fourRealLines_countableDenseHomogeneous :
    CountableDenseHomogeneousSpace ((ℝ ⊕ ℝ) ⊕ (ℝ ⊕ ℝ)) := by
  have _ : EmbeddableInRealLine ((ℝ ⊕ ℝ) ⊕ (ℝ ⊕ ℝ)) := fourRealLines_embeddableInRealLine
  have _ : HomogeneousSpace ((ℝ ⊕ ℝ) ⊕ (ℝ ⊕ ℝ)) := fourRealLines_homogeneous
  have hntd : ¬TotallyDisconnectedSpace ((ℝ ⊕ ℝ) ⊕ (ℝ ⊕ ℝ)) := fun h ↦ by
    have hconn : IsPreconnected (range (Sum.inl ∘ Sum.inl : ℝ → (ℝ ⊕ ℝ) ⊕ (ℝ ⊕ ℝ))) :=
      isPreconnected_range (continuous_inl.comp continuous_inl)
    have hsub := h.isTotallyDisconnected_univ _ (subset_univ _) hconn
    have h01 := hsub ⟨0, rfl⟩ ⟨1, rfl⟩
    have : (0 : ℝ) = 1 := Sum.inl_injective (Sum.inl_injective h01)
    norm_num at this
  exact embeddableInRealLine_homogeneous_not_totallyDisconnected_countableDenseHomogeneous hntd

/-- `(ℝ ⊕ ℝ) ⊕ (ℝ ⊕ ℝ)` is linearly orderable. -/
theorem fourRealLines_linearlyOrderable :
    ∃ o : LinearOrder ((ℝ ⊕ ℝ) ⊕ (ℝ ⊕ ℝ)),
      @OrderTopology ((ℝ ⊕ ℝ) ⊕ (ℝ ⊕ ℝ)) _ o.toPreorder := by
  have _ : EmbeddableInRealLine ((ℝ ⊕ ℝ) ⊕ (ℝ ⊕ ℝ)) := fourRealLines_embeddableInRealLine
  have _ : HomogeneousSpace ((ℝ ⊕ ℝ) ⊕ (ℝ ⊕ ℝ)) := fourRealLines_homogeneous
  have hntd : ¬TotallyDisconnectedSpace ((ℝ ⊕ ℝ) ⊕ (ℝ ⊕ ℝ)) := fun h ↦ by
    have hconn : IsPreconnected (range (Sum.inl ∘ Sum.inl : ℝ → (ℝ ⊕ ℝ) ⊕ (ℝ ⊕ ℝ))) :=
      isPreconnected_range (continuous_inl.comp continuous_inl)
    have hsub := h.isTotallyDisconnected_univ _ (subset_univ _) hconn
    have h01 := hsub ⟨0, rfl⟩ ⟨1, rfl⟩
    have : (0 : ℝ) = 1 := Sum.inl_injective (Sum.inl_injective h01)
    norm_num at this
  exact embeddableInRealLine_homogeneous_not_totallyDisconnected_linearlyOrderable hntd

/-- `(ℝ ⊕ ℝ) ⊕ (ℝ ⊕ ℝ)` has no isolated points. -/
theorem fourRealLines_not_hasIsolatedPoint : ¬HasIsolatedPoint ((ℝ ⊕ ℝ) ⊕ (ℝ ⊕ ℝ)) := by
  rintro ⟨x, hx⟩
  rcases x with (r | r) | (r | r)
  · have hopen : IsOpen ({r} : Set ℝ) := by
      have : ({r} : Set ℝ) =
          (Sum.inl ∘ Sum.inl : ℝ → (ℝ ⊕ ℝ) ⊕ (ℝ ⊕ ℝ)) ⁻¹' {Sum.inl (Sum.inl r)} := by ext t; simp
      rw [this]; exact hx.preimage (continuous_inl.comp continuous_inl)
    exact not_isOpen_singleton r hopen
  · have hopen : IsOpen ({r} : Set ℝ) := by
      have : ({r} : Set ℝ) =
          (Sum.inl ∘ Sum.inr : ℝ → (ℝ ⊕ ℝ) ⊕ (ℝ ⊕ ℝ)) ⁻¹' {Sum.inl (Sum.inr r)} := by ext t; simp
      rw [this]; exact hx.preimage (continuous_inl.comp continuous_inr)
    exact not_isOpen_singleton r hopen
  · have hopen : IsOpen ({r} : Set ℝ) := by
      have : ({r} : Set ℝ) =
          (Sum.inr ∘ Sum.inl : ℝ → (ℝ ⊕ ℝ) ⊕ (ℝ ⊕ ℝ)) ⁻¹' {Sum.inr (Sum.inl r)} := by ext t; simp
      rw [this]; exact hx.preimage (continuous_inr.comp continuous_inl)
    exact not_isOpen_singleton r hopen
  · have hopen : IsOpen ({r} : Set ℝ) := by
      have : ({r} : Set ℝ) =
          (Sum.inr ∘ Sum.inr : ℝ → (ℝ ⊕ ℝ) ⊕ (ℝ ⊕ ℝ)) ⁻¹' {Sum.inr (Sum.inr r)} := by ext t; simp
      rw [this]; exact hx.preimage (continuous_inr.comp continuous_inr)
    exact not_isOpen_singleton r hopen

/-! #### 4.2: Closed-ray sums (`two-closed-rays-and-interval`, `...two-intervals`, `...point`) -/

/-- Closed subset of `ℝ` homeomorphic to `ClosedRealRaySums.Space`. -/
private theorem closedRealRaySums_homeomorph_closed :
    ∃ (S : Set ℝ), IsClosed S ∧ Nonempty (S ≃ₜ ClosedRealRaySums.Space) :=
  ⟨(Iic (2 : ℝ) ∪ Icc 4 5) ∪ Ici 6,
    (isClosed_Iic.union isClosed_Icc).union isClosed_Ici,
    ⟨ClosedRealRaySums.basicHomeomorph⟩⟩

/-- `ClosedRealRaySums.Space` embeds into `ℝ`. -/
theorem twoClosedRaysAndInterval_embeddableInRealLine :
    EmbeddableInRealLine ClosedRealRaySums.Space :=
  ⟨Subtype.val ∘ ClosedRealRaySums.basicHomeomorph.symm,
    Topology.IsEmbedding.subtypeVal.comp ClosedRealRaySums.basicHomeomorph.symm.isEmbedding⟩

/-- `ClosedRealRaySums.Space` is linearly orderable. -/
theorem twoClosedRaysAndInterval_linearlyOrderable :
    ∃ o : LinearOrder ClosedRealRaySums.Space,
      @OrderTopology ClosedRealRaySums.Space _ o.toPreorder := by
  have hcl : IsClosed ((Iic (2 : ℝ) ∪ Icc 4 5) ∪ Ici 6) :=
    (isClosed_Iic.union isClosed_Icc).union isClosed_Ici
  exact linearlyOrderable_of_homeomorph ClosedRealRaySums.basicHomeomorph
    ⟨inferInstance, isClosed_real_subset_orderTopology hcl⟩

/-- `ClosedRealRaySums.Space` has a countable dispersion set. -/
theorem twoClosedRaysAndInterval_hasCountableDispersionSet :
    HasCountableDispersionSet ClosedRealRaySums.Space := by
  have _ : EmbeddableInRealLine ClosedRealRaySums.Space :=
    twoClosedRaysAndInterval_embeddableInRealLine
  exact embeddableInRealLine_hasCountableDispersionSet

/-- `ClosedRealRaySums.Space` has covering dimension at most `1`. -/
theorem twoClosedRaysAndInterval_dimAtMostOne :
    DimAtMostOneSpace ClosedRealRaySums.Space := by
  have _ : SigmaCompactSpace ClosedRealRaySums.Space :=
    ClosedRealRaySums.sigmaLocallyCompact_space.1
  have _ : HasCountableDispersionSet ClosedRealRaySums.Space :=
    twoClosedRaysAndInterval_hasCountableDispersionSet
  exact sigmaCompact_regular_t1_hasCountableDispersionSet_dimAtMostOne

/-- `ClosedRealRaySums.Space` is locally compact. -/
theorem twoClosedRaysAndInterval_locallyCompact :
    LocallyCompactSpace ClosedRealRaySums.Space := by
  have _ : WeaklyLocallyCompactSpace ClosedRealRaySums.Space :=
    ClosedRealRaySums.sigmaLocallyCompact_space.2
  exact inferInstance

/-- `ClosedRealRaySums.Space` is not punctiform. -/
theorem twoClosedRaysAndInterval_not_punctiform :
    ¬PunctiformSpace ClosedRealRaySums.Space := by
  intro _
  let ι : I → ClosedRealRaySums.Space := Sum.inl ∘ Sum.inr
  have hsub := PunctiformSpace.out (range ι)
    (isCompact_range (continuous_inl.comp continuous_inr))
    (isPreconnected_range (continuous_inl.comp continuous_inr))
  have h01 := hsub ⟨0, rfl⟩ ⟨1, rfl⟩
  have : (0 : I) = 1 := Sum.inr_injective (Sum.inl_injective h01)
  exact zero_ne_one this

/-- `ClosedRealRaySums.Space` is not rigid. -/
theorem twoClosedRaysAndInterval_not_rigid : ¬RigidSpace ClosedRealRaySums.Space := by
  have _ : EmbeddableInRealLine ClosedRealRaySums.Space :=
    twoClosedRaysAndInterval_embeddableInRealLine
  exact embeddableInRealLine_not_punctiform_not_rigid twoClosedRaysAndInterval_not_punctiform

/-- `ClosedRealRaySums.Space` has no isolated points. -/
theorem twoClosedRaysAndInterval_not_hasIsolatedPoint :
    ¬HasIsolatedPoint ClosedRealRaySums.Space := by
  rintro ⟨x, hx⟩
  have hray : ∀ r : ClosedRealRaySums.Ray, ¬IsOpen ({r} : Set ClosedRealRaySums.Ray) := by
    intro r hr
    rw [isOpen_induced_iff] at hr
    obtain ⟨U, hUo, hUeq⟩ := hr
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hUo.mem_nhds (by
      have : r ∈ Subtype.val ⁻¹' U := hUeq.symm ▸ rfl; exact this))
    have hr0 : (0 : ℝ) ≤ r.val := r.property
    let r' : ClosedRealRaySums.Ray := ⟨r.val + ε / 2, by change (0 : ℝ) ≤ r.val + ε / 2; linarith⟩
    have hr' : r' ∈ Subtype.val ⁻¹' U := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      change -ε < (r.val + ε / 2) - r.val ∧ (r.val + ε / 2) - r.val < ε
      constructor <;> linarith)
    rw [hUeq] at hr'
    have := congrArg Subtype.val hr'
    dsimp [r'] at this
    linarith
  rcases x with (r | t) | r
  · exact hray r (by
      have heq : ({r} : Set ClosedRealRaySums.Ray) =
          (Sum.inl ∘ Sum.inl : ClosedRealRaySums.Ray → ClosedRealRaySums.Space) ⁻¹'
            {Sum.inl (Sum.inl r)} := by ext z; simp
      rw [heq]; exact hx.preimage (continuous_inl.comp continuous_inl))
  · exact not_isOpen_singleton t (by
      have heq : ({t} : Set I) =
          (Sum.inl ∘ Sum.inr : I → ClosedRealRaySums.Space) ⁻¹'
            {Sum.inl (Sum.inr t)} := by ext z; simp
      rw [heq]; exact hx.preimage (continuous_inl.comp continuous_inr))
  · exact hray r (by
      have heq : ({r} : Set ClosedRealRaySums.Ray) =
          (Sum.inr : ClosedRealRaySums.Ray → ClosedRealRaySums.Space) ⁻¹'
            {Sum.inr r} := by ext z; simp
      rw [heq]; exact hx.preimage continuous_inr)

/-- `ClosedRealRaySums.Space` is not countable dense homogeneous. -/
theorem twoClosedRaysAndInterval_not_countableDenseHomogeneous :
    ¬CountableDenseHomogeneousSpace ClosedRealRaySums.Space := by
  intro _
  have _ : EmbeddableInRealLine ClosedRealRaySums.Space :=
    twoClosedRaysAndInterval_embeddableInRealLine
  let p : ClosedRealRaySums.Space := Sum.inl (Sum.inr 0)
  have hC : connectedComponent p = range (Sum.inl ∘ Sum.inr : I → ClosedRealRaySums.Space) := by
    apply Subset.antisymm
    · have hcl : IsClopen (range (Sum.inl ∘ Sum.inr : I → ClosedRealRaySums.Space)) :=
        ⟨(IsClosedEmbedding.inl.comp IsClosedEmbedding.inr).isClosed_range,
         (IsOpenEmbedding.inl.comp IsOpenEmbedding.inr).isOpen_range⟩
      exact isPreconnected_connectedComponent.subset_left_of_subset_union
        hcl.isOpen hcl.isClosed.isOpen_compl disjoint_compl_right (by simp)
        ⟨p, mem_connectedComponent, ⟨0, rfl⟩⟩
    · exact (isPreconnected_range (continuous_inl.comp continuous_inr)).subset_connectedComponent
        ⟨0, rfl⟩
  have hnt : (connectedComponent p).Nontrivial := by
    rw [hC]
    exact ⟨Sum.inl (Sum.inr 0), ⟨0, rfl⟩, Sum.inl (Sum.inr 1), ⟨1, rfl⟩,
      fun h ↦ zero_ne_one (Sum.inr_injective (Sum.inl_injective h))⟩
  have hconn : IsPreconnected (connectedComponent p \ {p}) := by
    rw [hC]
    have heq : range (Sum.inl ∘ Sum.inr : I → ClosedRealRaySums.Space) \ {p} =
        (Sum.inl ∘ Sum.inr : I → ClosedRealRaySums.Space) '' ({(0 : I)}ᶜ) := by
      ext x
      simp only [Set.mem_sdiff, mem_range, mem_singleton_iff, mem_image, mem_compl_iff]
      constructor
      · rintro ⟨⟨t, rfl⟩, hne⟩
        exact ⟨t, fun h ↦ hne (by simp [p, h]), rfl⟩
      · rintro ⟨t, hne, rfl⟩
        exact ⟨⟨t, rfl⟩, fun h ↦ hne (Sum.inr_injective (Sum.inl_injective h))⟩
    rw [heq]
    have hI0 : IsPreconnected ({(0 : I)}ᶜ : Set I) := by
      have : ({(0 : I)}ᶜ : Set I) = Subtype.val ⁻¹' Ioc (0 : ℝ) 1 := by
        ext t
        simp only [mem_compl_iff, mem_singleton_iff, mem_preimage, mem_Ioc]
        exact ⟨fun ht ↦ ⟨lt_of_le_of_ne t.property.1 (fun h ↦ ht (Subtype.ext h.symm)),
          t.property.2⟩, fun ⟨h0, _⟩ h ↦ (h0.ne' (congrArg Subtype.val h)).elim⟩
      rw [this]
      have hord : (Subtype.val ⁻¹' Ioc (0 : ℝ) 1 : Set I).OrdConnected :=
        ⟨fun a ha b hb c hc ↦ ⟨lt_of_lt_of_le ha.1 hc.1, le_trans hc.2 hb.2⟩⟩
      exact hord.isPreconnected
    exact hI0.image _ (continuous_inl.comp continuous_inr).continuousOn
  exact embeddableInRealLine_cdh_no_component_endpoints p hnt hconn

/-- `ClosedRealRaySums.Space` is not homogeneous. -/
theorem twoClosedRaysAndInterval_not_homogeneous : ¬HomogeneousSpace ClosedRealRaySums.Space := by
  intro _
  have _ : EmbeddableInRealLine ClosedRealRaySums.Space :=
    twoClosedRaysAndInterval_embeddableInRealLine
  have hntd : ¬TotallyDisconnectedSpace ClosedRealRaySums.Space := fun _ ↦
    twoClosedRaysAndInterval_not_punctiform totallyDisconnected_punctiform
  exact twoClosedRaysAndInterval_not_countableDenseHomogeneous
    (embeddableInRealLine_homogeneous_not_totallyDisconnected_countableDenseHomogeneous hntd)

/-- `ClosedRealRaySums.Space` is not bihomogeneous. -/
theorem twoClosedRaysAndInterval_not_bihomogeneous :
    ¬BihomogeneousSpace ClosedRealRaySums.Space := fun _ ↦
  twoClosedRaysAndInterval_not_homogeneous bihomogeneous_homogeneous

/-- `ClosedRealRaySums.Space` does not admit a topological group structure. -/
theorem twoClosedRaysAndInterval_not_admitsTopologicalGroupStructure :
    ¬AdmitsTopologicalGroupStructure ClosedRealRaySums.Space := fun _ ↦
  twoClosedRaysAndInterval_not_bihomogeneous admitsTopologicalGroupStructure_bihomogeneous

/-- `ClosedRealRaySums.Space` is not nowhere locally compact. -/
theorem twoClosedRaysAndInterval_not_nowhereLocallyCompact :
    ¬NowhereLocallyCompactSpace ClosedRealRaySums.Space := fun _ ↦ by
  have _ : LocallyCompactSpace ClosedRealRaySums.Space := twoClosedRaysAndInterval_locallyCompact
  exact (locallyCompact_nowhereLocallyCompact_isEmpty (X := ClosedRealRaySums.Space)).false
    (Sum.inl (Sum.inr 0))

/-- Homeomorphism of `ClosedRealRaySums.Space ⊕ unitInterval` onto a closed subset of `ℝ`. -/
private def twoRaysTwoIntervalsHomeoClosed :
    (((Iic (2 : ℝ) ∪ Icc 4 5) ∪ Ici 8) ∪ Icc 6 7 : Set ℝ) ≃ₜ
      ClosedRealRaySums.Space ⊕ unitInterval := by
  let e1 : ((Iic (2 : ℝ) ∪ Icc 4 5) ∪ Ici 8 : Set ℝ) ≃ₜ ClosedRealRaySums.Space :=
    (SeparatedRealSubsets.cutHomeomorph (Iic 2 ∪ Icc 4 5) (Ici 8) (11 / 2)
      (by rintro x (hx | hx); · change x < 11 / 2; have : x ≤ 2 := hx; linarith
          · change x < 11 / 2; linarith [hx.2])
      (by intro x hx; change 11 / 2 < x; have : 8 ≤ x := hx; linarith)).trans
      (ClosedRealRaySums.firstPair.sumCongr (ClosedRealRaySums.upper 8))
  have hcl1 : IsClosed ((Iic (2 : ℝ) ∪ Icc 4 5) ∪ Ici 8) :=
    (isClosed_Iic.union isClosed_Icc).union isClosed_Ici
  have hdisj : Disjoint ((Iic (2 : ℝ) ∪ Icc 4 5) ∪ Ici 8) (Icc 6 7) := by
    refine Set.disjoint_left.2 fun x hx1 hx2 ↦ ?_
    rcases hx1 with (h | h) | h
    · have : x ≤ 2 := h; linarith [hx2.1]
    · linarith [h.2, hx2.1]
    · have : 8 ≤ x := h; linarith [hx2.2]
  exact (ClosedRealRaySums.closedUnion _ _ hcl1 isClosed_Icc hdisj).trans
    (e1.sumCongr (iccHomeoI 6 7 (by norm_num)))

/-- `ClosedRealRaySums.Space ⊕ unitInterval` embeds into `ℝ`. -/
theorem twoClosedRaysAndTwoIntervals_embeddableInRealLine :
    EmbeddableInRealLine (ClosedRealRaySums.Space ⊕ unitInterval) :=
  ⟨Subtype.val ∘ twoRaysTwoIntervalsHomeoClosed.symm,
    Topology.IsEmbedding.subtypeVal.comp twoRaysTwoIntervalsHomeoClosed.symm.isEmbedding⟩

/-- `ClosedRealRaySums.Space ⊕ unitInterval` is linearly orderable. -/
theorem twoClosedRaysAndTwoIntervals_linearlyOrderable :
    ∃ o : LinearOrder (ClosedRealRaySums.Space ⊕ unitInterval),
      @OrderTopology (ClosedRealRaySums.Space ⊕ unitInterval) _ o.toPreorder := by
  have hcl : IsClosed (((Iic (2 : ℝ) ∪ Icc 4 5) ∪ Ici 8) ∪ Icc 6 7) :=
    ((isClosed_Iic.union isClosed_Icc).union isClosed_Ici).union isClosed_Icc
  exact linearlyOrderable_of_homeomorph twoRaysTwoIntervalsHomeoClosed
    ⟨inferInstance, isClosed_real_subset_orderTopology hcl⟩

/-- `ClosedRealRaySums.Space ⊕ unitInterval` has a countable dispersion set. -/
theorem twoClosedRaysAndTwoIntervals_hasCountableDispersionSet :
    HasCountableDispersionSet (ClosedRealRaySums.Space ⊕ unitInterval) := by
  have _ : EmbeddableInRealLine (ClosedRealRaySums.Space ⊕ unitInterval) :=
    twoClosedRaysAndTwoIntervals_embeddableInRealLine
  exact embeddableInRealLine_hasCountableDispersionSet

/-- `ClosedRealRaySums.Space ⊕ unitInterval` has covering dimension at most `1`. -/
theorem twoClosedRaysAndTwoIntervals_dimAtMostOne :
    DimAtMostOneSpace (ClosedRealRaySums.Space ⊕ unitInterval) := by
  have _ : SigmaCompactSpace ClosedRealRaySums.Space :=
    ClosedRealRaySums.sigmaLocallyCompact_space.1
  have _ : HasCountableDispersionSet (ClosedRealRaySums.Space ⊕ unitInterval) :=
    twoClosedRaysAndTwoIntervals_hasCountableDispersionSet
  exact sigmaCompact_regular_t1_hasCountableDispersionSet_dimAtMostOne

/-- `ClosedRealRaySums.Space ⊕ unitInterval` is locally compact. -/
theorem twoClosedRaysAndTwoIntervals_locallyCompact :
    LocallyCompactSpace (ClosedRealRaySums.Space ⊕ unitInterval) := by
  have hcl : IsClosed (((Iic (2 : ℝ) ∪ Icc 4 5) ∪ Ici 8) ∪ Icc 6 7) :=
    ((isClosed_Iic.union isClosed_Icc).union isClosed_Ici).union isClosed_Icc
  have _ : LocallyCompactSpace (((Iic (2 : ℝ) ∪ Icc 4 5) ∪ Ici 8) ∪ Icc 6 7 : Set ℝ) :=
    hcl.locallyCompactSpace
  exact twoRaysTwoIntervalsHomeoClosed.symm.isOpenEmbedding.locallyCompactSpace

/-- `ClosedRealRaySums.Space ⊕ unitInterval` is not punctiform. -/
theorem twoClosedRaysAndTwoIntervals_not_punctiform :
    ¬PunctiformSpace (ClosedRealRaySums.Space ⊕ unitInterval) := by
  intro _
  have hsub := PunctiformSpace.out (range (Sum.inr : I → ClosedRealRaySums.Space ⊕ I))
    (isCompact_range continuous_inr) (isPreconnected_range continuous_inr)
  exact zero_ne_one (Sum.inr_injective (hsub ⟨0, rfl⟩ ⟨1, rfl⟩))

/-- `ClosedRealRaySums.Space ⊕ unitInterval` is not rigid. -/
theorem twoClosedRaysAndTwoIntervals_not_rigid :
    ¬RigidSpace (ClosedRealRaySums.Space ⊕ unitInterval) := by
  have _ : EmbeddableInRealLine (ClosedRealRaySums.Space ⊕ unitInterval) :=
    twoClosedRaysAndTwoIntervals_embeddableInRealLine
  exact embeddableInRealLine_not_punctiform_not_rigid twoClosedRaysAndTwoIntervals_not_punctiform

/-- `ClosedRealRaySums.Space ⊕ unitInterval` has no isolated points. -/
theorem twoClosedRaysAndTwoIntervals_not_hasIsolatedPoint :
    ¬HasIsolatedPoint (ClosedRealRaySums.Space ⊕ unitInterval) := by
  rintro ⟨x | t, hx⟩
  · exact twoClosedRaysAndInterval_not_hasIsolatedPoint ⟨x, by
      have heq : ({x} : Set ClosedRealRaySums.Space) =
          (Sum.inl : ClosedRealRaySums.Space → ClosedRealRaySums.Space ⊕ unitInterval) ⁻¹'
            {Sum.inl x} := by ext z; simp
      rw [heq]; exact hx.preimage continuous_inl⟩
  · exact not_isOpen_singleton t (by
      have heq : ({t} : Set I) =
          (Sum.inr : unitInterval → ClosedRealRaySums.Space ⊕ unitInterval) ⁻¹'
            {Sum.inr t} := by ext z; simp
      rw [heq]; exact hx.preimage continuous_inr)

/-- `ClosedRealRaySums.Space ⊕ unitInterval` is not countable dense homogeneous. -/
theorem twoClosedRaysAndTwoIntervals_not_countableDenseHomogeneous :
    ¬CountableDenseHomogeneousSpace (ClosedRealRaySums.Space ⊕ unitInterval) := by
  intro _
  have _ : EmbeddableInRealLine (ClosedRealRaySums.Space ⊕ unitInterval) :=
    twoClosedRaysAndTwoIntervals_embeddableInRealLine
  let p : ClosedRealRaySums.Space ⊕ I := Sum.inr 0
  have hC : connectedComponent p = range (Sum.inr : I → ClosedRealRaySums.Space ⊕ I) := by
    apply Subset.antisymm
    · exact isPreconnected_connectedComponent.subset_left_of_subset_union
        IsOpenEmbedding.inr.isOpen_range IsClosedEmbedding.inr.isClosed_range.isOpen_compl
        disjoint_compl_right (by rw [union_compl_self]; exact subset_univ _)
          ⟨p, mem_connectedComponent, ⟨0, rfl⟩⟩
    · exact (isPreconnected_range continuous_inr).subset_connectedComponent ⟨0, rfl⟩
  have hnt : (connectedComponent p).Nontrivial := by
    rw [hC]; exact ⟨Sum.inr 0, ⟨0, rfl⟩, Sum.inr 1, ⟨1, rfl⟩,
      fun h ↦ zero_ne_one (Sum.inr_injective h)⟩
  have hconn : IsPreconnected (connectedComponent p \ {p}) := by
    rw [hC]
    have heq : range (Sum.inr : I → ClosedRealRaySums.Space ⊕ I) \ {p} =
        Sum.inr '' ({(0 : I)}ᶜ) := by
      ext x; simp only [Set.mem_sdiff, mem_range, mem_singleton_iff, mem_image, mem_compl_iff]
      exact ⟨fun ⟨⟨t, ht⟩, hne⟩ ↦ ⟨t, fun h ↦ hne (by simp [p, ← ht, h]), ht⟩,
        fun ⟨t, hne, ht⟩ ↦ ⟨⟨t, ht⟩, fun h ↦ hne (Sum.inr_injective (ht.trans h))⟩⟩
    rw [heq]
    have hI0 : IsPreconnected ({(0 : I)}ᶜ : Set I) := by
      have : ({(0 : I)}ᶜ : Set I) = Subtype.val ⁻¹' Ioc (0 : ℝ) 1 := by
        ext t; simp only [mem_compl_iff, mem_singleton_iff, mem_preimage, mem_Ioc]
        exact ⟨fun ht ↦ ⟨lt_of_le_of_ne t.property.1 (fun h ↦ ht (Subtype.ext h.symm)),
          t.property.2⟩, fun ⟨h0, _⟩ h ↦ (h0.ne' (congrArg Subtype.val h)).elim⟩
      rw [this]
      exact (⟨fun a ha b hb c hc ↦ ⟨lt_of_lt_of_le ha.1 hc.1, le_trans hc.2 hb.2⟩⟩ :
        (Subtype.val ⁻¹' Ioc (0 : ℝ) 1 : Set I).OrdConnected).isPreconnected
    exact hI0.image _ continuous_inr.continuousOn
  exact embeddableInRealLine_cdh_no_component_endpoints p hnt hconn

/-- `ClosedRealRaySums.Space ⊕ unitInterval` is not homogeneous. -/
theorem twoClosedRaysAndTwoIntervals_not_homogeneous :
    ¬HomogeneousSpace (ClosedRealRaySums.Space ⊕ unitInterval) := by
  intro _
  have _ : EmbeddableInRealLine (ClosedRealRaySums.Space ⊕ unitInterval) :=
    twoClosedRaysAndTwoIntervals_embeddableInRealLine
  have hntd : ¬TotallyDisconnectedSpace (ClosedRealRaySums.Space ⊕ unitInterval) := fun _ ↦
    twoClosedRaysAndTwoIntervals_not_punctiform totallyDisconnected_punctiform
  exact twoClosedRaysAndTwoIntervals_not_countableDenseHomogeneous
    (embeddableInRealLine_homogeneous_not_totallyDisconnected_countableDenseHomogeneous hntd)

/-- `ClosedRealRaySums.Space ⊕ unitInterval` is not bihomogeneous. -/
theorem twoClosedRaysAndTwoIntervals_not_bihomogeneous :
    ¬BihomogeneousSpace (ClosedRealRaySums.Space ⊕ unitInterval) := fun _ ↦
  twoClosedRaysAndTwoIntervals_not_homogeneous bihomogeneous_homogeneous

/-- `ClosedRealRaySums.Space ⊕ unitInterval` does not admit a topological group structure. -/
theorem twoClosedRaysAndTwoIntervals_not_admitsTopologicalGroupStructure :
    ¬AdmitsTopologicalGroupStructure (ClosedRealRaySums.Space ⊕ unitInterval) := fun _ ↦
  twoClosedRaysAndTwoIntervals_not_bihomogeneous admitsTopologicalGroupStructure_bihomogeneous

/-- `ClosedRealRaySums.Space ⊕ unitInterval` is not nowhere locally compact. -/
theorem twoClosedRaysAndTwoIntervals_not_nowhereLocallyCompact :
    ¬NowhereLocallyCompactSpace (ClosedRealRaySums.Space ⊕ unitInterval) := fun _ ↦ by
  have _ : LocallyCompactSpace (ClosedRealRaySums.Space ⊕ unitInterval) :=
    twoClosedRaysAndTwoIntervals_locallyCompact
  exact (locallyCompact_nowhereLocallyCompact_isEmpty
    (X := ClosedRealRaySums.Space ⊕ unitInterval)).false (Sum.inr 0)

/-- Homeomorphism of `ClosedRealRaySums.Space ⊕ Unit` onto a closed subset of `ℝ`. -/
private def twoRaysIntervalPointHomeoClosed :
    (((Iic (2 : ℝ) ∪ Icc 4 5) ∪ Ici 8) ∪ {(6 : ℝ)} : Set ℝ) ≃ₜ
      ClosedRealRaySums.Space ⊕ Unit := by
  let e1 : ((Iic (2 : ℝ) ∪ Icc 4 5) ∪ Ici 8 : Set ℝ) ≃ₜ ClosedRealRaySums.Space :=
    (SeparatedRealSubsets.cutHomeomorph (Iic 2 ∪ Icc 4 5) (Ici 8) (11 / 2)
      (by rintro x (hx | hx); · change x < 11 / 2; have : x ≤ 2 := hx; linarith
          · change x < 11 / 2; linarith [hx.2])
      (by intro x hx; change 11 / 2 < x; have : 8 ≤ x := hx; linarith)).trans
      (ClosedRealRaySums.firstPair.sumCongr (ClosedRealRaySums.upper 8))
  have hcl1 : IsClosed ((Iic (2 : ℝ) ∪ Icc 4 5) ∪ Ici 8) :=
    (isClosed_Iic.union isClosed_Icc).union isClosed_Ici
  have hdisj : Disjoint ((Iic (2 : ℝ) ∪ Icc 4 5) ∪ Ici 8) {(6 : ℝ)} := by
    refine Set.disjoint_left.2 fun x hx1 hx2 ↦ ?_
    have hx6 : x = 6 := hx2
    subst hx6
    rcases hx1 with (h | h) | h
    · have : (6 : ℝ) ≤ 2 := h; linarith
    · linarith [h.2]
    · have : (8 : ℝ) ≤ 6 := h; linarith
  let ePt : ({(6 : ℝ)} : Set ℝ) ≃ₜ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨6, rfl⟩
      left_inv := fun x ↦ Subtype.ext x.property.symm
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  exact (ClosedRealRaySums.closedUnion _ _ hcl1 isClosed_singleton hdisj).trans
    (e1.sumCongr ePt)

/-- `ClosedRealRaySums.Space ⊕ Unit` embeds into `ℝ`. -/
theorem twoClosedRaysIntervalAndPoint_embeddableInRealLine :
    EmbeddableInRealLine (ClosedRealRaySums.Space ⊕ Unit) :=
  ⟨Subtype.val ∘ twoRaysIntervalPointHomeoClosed.symm,
    Topology.IsEmbedding.subtypeVal.comp twoRaysIntervalPointHomeoClosed.symm.isEmbedding⟩

/-- `ClosedRealRaySums.Space ⊕ Unit` is linearly orderable. -/
theorem twoClosedRaysIntervalAndPoint_linearlyOrderable :
    ∃ o : LinearOrder (ClosedRealRaySums.Space ⊕ Unit),
      @OrderTopology (ClosedRealRaySums.Space ⊕ Unit) _ o.toPreorder := by
  have hcl : IsClosed (((Iic (2 : ℝ) ∪ Icc 4 5) ∪ Ici 8) ∪ {(6 : ℝ)}) :=
    ((isClosed_Iic.union isClosed_Icc).union isClosed_Ici).union isClosed_singleton
  exact linearlyOrderable_of_homeomorph twoRaysIntervalPointHomeoClosed
    ⟨inferInstance, isClosed_real_subset_orderTopology hcl⟩

/-- `ClosedRealRaySums.Space ⊕ Unit` has a countable dispersion set. -/
theorem twoClosedRaysIntervalAndPoint_hasCountableDispersionSet :
    HasCountableDispersionSet (ClosedRealRaySums.Space ⊕ Unit) := by
  have _ : EmbeddableInRealLine (ClosedRealRaySums.Space ⊕ Unit) :=
    twoClosedRaysIntervalAndPoint_embeddableInRealLine
  exact embeddableInRealLine_hasCountableDispersionSet

/-- `ClosedRealRaySums.Space ⊕ Unit` has covering dimension at most `1`. -/
theorem twoClosedRaysIntervalAndPoint_dimAtMostOne :
    DimAtMostOneSpace (ClosedRealRaySums.Space ⊕ Unit) := by
  have _ : SigmaCompactSpace ClosedRealRaySums.Space :=
    ClosedRealRaySums.sigmaLocallyCompact_space.1
  have _ : HasCountableDispersionSet (ClosedRealRaySums.Space ⊕ Unit) :=
    twoClosedRaysIntervalAndPoint_hasCountableDispersionSet
  exact sigmaCompact_regular_t1_hasCountableDispersionSet_dimAtMostOne

/-- `ClosedRealRaySums.Space ⊕ Unit` is locally compact. -/
theorem twoClosedRaysIntervalAndPoint_locallyCompact :
    LocallyCompactSpace (ClosedRealRaySums.Space ⊕ Unit) := by
  have hcl : IsClosed (((Iic (2 : ℝ) ∪ Icc 4 5) ∪ Ici 8) ∪ {(6 : ℝ)}) :=
    ((isClosed_Iic.union isClosed_Icc).union isClosed_Ici).union isClosed_singleton
  have _ : LocallyCompactSpace (((Iic (2 : ℝ) ∪ Icc 4 5) ∪ Ici 8) ∪ {(6 : ℝ)} : Set ℝ) :=
    hcl.locallyCompactSpace
  exact twoRaysIntervalPointHomeoClosed.symm.isOpenEmbedding.locallyCompactSpace

/-- `ClosedRealRaySums.Space ⊕ Unit` has an isolated point. -/
theorem twoClosedRaysIntervalAndPoint_hasIsolatedPoint :
    HasIsolatedPoint (ClosedRealRaySums.Space ⊕ Unit) := by
  refine ⟨Sum.inr (), ?_⟩
  have heq : ({Sum.inr ()} : Set (ClosedRealRaySums.Space ⊕ Unit)) = range Sum.inr := by
    ext x; rcases x with _ | ⟨⟩ <;> simp
  rw [heq]
  exact IsOpenEmbedding.inr.isOpen_range

/-- `ClosedRealRaySums.Space ⊕ Unit` is not punctiform. -/
theorem twoClosedRaysIntervalAndPoint_not_punctiform :
    ¬PunctiformSpace (ClosedRealRaySums.Space ⊕ Unit) := by
  intro _
  let ι : I → ClosedRealRaySums.Space ⊕ Unit := Sum.inl ∘ Sum.inl ∘ Sum.inr
  have hsub := PunctiformSpace.out (range ι)
    (isCompact_range (continuous_inl.comp (continuous_inl.comp continuous_inr)))
    (isPreconnected_range (continuous_inl.comp (continuous_inl.comp continuous_inr)))
  exact zero_ne_one
    (Sum.inr_injective (Sum.inl_injective (Sum.inl_injective (hsub ⟨0, rfl⟩ ⟨1, rfl⟩))))

/-- `ClosedRealRaySums.Space ⊕ Unit` is not rigid. -/
theorem twoClosedRaysIntervalAndPoint_not_rigid :
    ¬RigidSpace (ClosedRealRaySums.Space ⊕ Unit) := by
  have _ : EmbeddableInRealLine (ClosedRealRaySums.Space ⊕ Unit) :=
    twoClosedRaysIntervalAndPoint_embeddableInRealLine
  exact embeddableInRealLine_not_punctiform_not_rigid twoClosedRaysIntervalAndPoint_not_punctiform

/-- `ClosedRealRaySums.Space ⊕ Unit` is not countable dense homogeneous. -/
theorem twoClosedRaysIntervalAndPoint_not_countableDenseHomogeneous :
    ¬CountableDenseHomogeneousSpace (ClosedRealRaySums.Space ⊕ Unit) := by
  intro _
  have _ : EmbeddableInRealLine (ClosedRealRaySums.Space ⊕ Unit) :=
    twoClosedRaysIntervalAndPoint_embeddableInRealLine
  let ι : I → ClosedRealRaySums.Space ⊕ Unit := Sum.inl ∘ Sum.inl ∘ Sum.inr
  let p : ClosedRealRaySums.Space ⊕ Unit := ι 0
  have hC : connectedComponent p = range ι := by
    apply Subset.antisymm
    · exact isPreconnected_connectedComponent.subset_left_of_subset_union
        (IsOpenEmbedding.inl.comp (IsOpenEmbedding.inl.comp IsOpenEmbedding.inr)).isOpen_range
        (IsClosedEmbedding.inl.comp
          (IsClosedEmbedding.inl.comp IsClosedEmbedding.inr)).isClosed_range.isOpen_compl
        disjoint_compl_right (by rw [union_compl_self]; exact subset_univ _)
          ⟨p, mem_connectedComponent, ⟨0, rfl⟩⟩
    · exact (isPreconnected_range
        (continuous_inl.comp (continuous_inl.comp continuous_inr))).subset_connectedComponent
        ⟨0, rfl⟩
  have hnt : (connectedComponent p).Nontrivial := by
    rw [hC]; exact ⟨ι 0, ⟨0, rfl⟩, ι 1, ⟨1, rfl⟩,
      fun h ↦ zero_ne_one (Sum.inr_injective (Sum.inl_injective (Sum.inl_injective h)))⟩
  have hconn : IsPreconnected (connectedComponent p \ {p}) := by
    rw [hC]
    have heq : range ι \ {p} = ι '' ({(0 : I)}ᶜ) := by
      ext x; simp only [Set.mem_sdiff, mem_range, mem_singleton_iff, mem_image, mem_compl_iff]
      exact ⟨fun ⟨⟨t, ht⟩, hne⟩ ↦ ⟨t, fun h ↦ hne (ht.symm.trans (by rw [h])), ht⟩,
        fun ⟨t, hne, ht⟩ ↦ ⟨⟨t, ht⟩, fun h ↦
          hne (Sum.inr_injective (Sum.inl_injective (Sum.inl_injective (ht.trans h))))⟩⟩
    rw [heq]
    have hI0 : IsPreconnected ({(0 : I)}ᶜ : Set I) := by
      have : ({(0 : I)}ᶜ : Set I) = Subtype.val ⁻¹' Ioc (0 : ℝ) 1 := by
        ext t; simp only [mem_compl_iff, mem_singleton_iff, mem_preimage, mem_Ioc]
        exact ⟨fun ht ↦ ⟨lt_of_le_of_ne t.property.1 (fun h ↦ ht (Subtype.ext h.symm)),
          t.property.2⟩, fun ⟨h0, _⟩ h ↦ (h0.ne' (congrArg Subtype.val h)).elim⟩
      rw [this]
      exact (⟨fun a ha b hb c hc ↦ ⟨lt_of_lt_of_le ha.1 hc.1, le_trans hc.2 hb.2⟩⟩ :
        (Subtype.val ⁻¹' Ioc (0 : ℝ) 1 : Set I).OrdConnected).isPreconnected
    exact hI0.image _ (continuous_inl.comp (continuous_inl.comp continuous_inr)).continuousOn
  exact embeddableInRealLine_cdh_no_component_endpoints p hnt hconn

/-- `ClosedRealRaySums.Space ⊕ Unit` is not homogeneous. -/
theorem twoClosedRaysIntervalAndPoint_not_homogeneous :
    ¬HomogeneousSpace (ClosedRealRaySums.Space ⊕ Unit) := by
  intro _
  have _ : HasIsolatedPoint (ClosedRealRaySums.Space ⊕ Unit) :=
    twoClosedRaysIntervalAndPoint_hasIsolatedPoint
  have _ : DiscreteTopology (ClosedRealRaySums.Space ⊕ Unit) :=
    homogeneous_hasIsolatedPoint_discrete
  exact twoClosedRaysIntervalAndPoint_not_punctiform totallyDisconnected_punctiform

/-- `ClosedRealRaySums.Space ⊕ Unit` is not bihomogeneous. -/
theorem twoClosedRaysIntervalAndPoint_not_bihomogeneous :
    ¬BihomogeneousSpace (ClosedRealRaySums.Space ⊕ Unit) := fun _ ↦
  twoClosedRaysIntervalAndPoint_not_homogeneous bihomogeneous_homogeneous

/-- `ClosedRealRaySums.Space ⊕ Unit` does not admit a topological group structure. -/
theorem twoClosedRaysIntervalAndPoint_not_admitsTopologicalGroupStructure :
    ¬AdmitsTopologicalGroupStructure (ClosedRealRaySums.Space ⊕ Unit) := fun _ ↦
  twoClosedRaysIntervalAndPoint_not_bihomogeneous admitsTopologicalGroupStructure_bihomogeneous

/-- `ClosedRealRaySums.Space ⊕ Unit` is not nowhere locally compact. -/
theorem twoClosedRaysIntervalAndPoint_not_nowhereLocallyCompact :
    ¬NowhereLocallyCompactSpace (ClosedRealRaySums.Space ⊕ Unit) := by
  have _ : HasIsolatedPoint (ClosedRealRaySums.Space ⊕ Unit) :=
    twoClosedRaysIntervalAndPoint_hasIsolatedPoint
  exact hasIsolatedPoint_not_nowhereLocallyCompact

/-! #### 4.3: `closed-half-plane` and `hyperbolic-region` (boundary vs interior via Brouwer) -/

/-- Boundary of the unit `L∞` square `[-1, 1]²`. -/
private abbrev SquareBdy := {p : ℝ × ℝ // max |p.1| |p.2| = 1}

/-- Closed unit `L∞` square `[-1, 1]²`. -/
private abbrev SquareDisc := {p : ℝ × ℝ // max |p.1| |p.2| ≤ 1}

/-- Homeomorphism between `SquareDisc` and `Fin 2 → unitInterval`. -/
private def squareDiscHomeoFin2I : SquareDisc ≃ₜ (Fin 2 → I) where
  toFun p i := match i with
    | ⟨0, _⟩ => ⟨(p.val.1 + 1) / 2, by
        have h := abs_le.1 (le_trans (le_max_left _ _) p.property)
        constructor <;> linarith⟩
    | ⟨1, _⟩ => ⟨(p.val.2 + 1) / 2, by
        have h := abs_le.1 (le_trans (le_max_right _ _) p.property)
        constructor <;> linarith⟩
  invFun f := ⟨(2 * (f 0 : ℝ) - 1, 2 * (f 1 : ℝ) - 1), by
    rw [max_le_iff, abs_le, abs_le]
    exact ⟨⟨by linarith [(f 0).property.1], by linarith [(f 0).property.2]⟩,
      ⟨by linarith [(f 1).property.1], by linarith [(f 1).property.2]⟩⟩⟩
  left_inv p := Subtype.ext (Prod.ext (by ring) (by ring))
  right_inv f := by
    ext i
    fin_cases i <;> dsimp <;> ring
  continuous_toFun := continuous_pi fun i ↦ by
    fin_cases i
    · exact (((continuous_fst.comp continuous_subtype_val).add
        continuous_const).div_const 2).subtype_mk _
    · exact (((continuous_snd.comp continuous_subtype_val).add
        continuous_const).div_const 2).subtype_mk _
  continuous_invFun := Continuous.subtype_mk
    (((continuous_const.mul (continuous_subtype_val.comp (continuous_apply 0))).sub
      continuous_const).prodMk
      ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply 1))).sub
        continuous_const)) fun f ↦ by
    dsimp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
    rw [max_le_iff, abs_le, abs_le]
    exact ⟨⟨by linarith [(f 0).property.1], by linarith [(f 0).property.2]⟩,
      ⟨by linarith [(f 1).property.1], by linarith [(f 1).property.2]⟩⟩

/-- `SquareDisc` has the fixed-point property (from Brouwer's theorem for `Fin 2 → I`). -/
private theorem squareDisc_fixedPointProperty : FixedPointProperty SquareDisc :=
  (Homeomorph.fixedPointProperty_iff squareDiscHomeoFin2I).2 (fixedPointProperty_fin_unitInterval 2)

/-- `SquareBdy` is compact. -/
private theorem squareBdy_compact : CompactSpace SquareBdy := by
  have hcl : IsClosed {p : ℝ × ℝ | max |p.1| |p.2| = 1} :=
    isClosed_eq ((continuous_fst.abs).max (continuous_snd.abs)) continuous_const
  have hsub : {p : ℝ × ℝ | max |p.1| |p.2| = 1} ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    rintro ⟨x, y⟩ h
    have hx : |x| ≤ 1 := le_trans (le_max_left _ _) h.le
    have hy : |y| ≤ 1 := le_trans (le_max_right _ _) h.le
    exact ⟨abs_le.1 hx, abs_le.1 hy⟩
  have hcmp : IsCompact {p : ℝ × ℝ | max |p.1| |p.2| = 1} :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl hsub
  exact isCompact_iff_compactSpace.1 hcmp

/-- No null-homotopy of the inclusion `SquareBdy → ℝ × ℝ \ {0}` exists. -/
private theorem squareBdy_not_nullhomotopic_in_puncturedPlane :
    ¬∃ (H : I × SquareBdy → ℝ × ℝ), Continuous H ∧
      (∀ t u, H (t, u) ≠ (0, 0)) ∧
      (∀ u, H (0, u) = u.val) ∧
      (∃ c, ∀ u, H (1, u) = c) := by
  rintro ⟨H, hHcont, hHne, hH0, c, hH1⟩
  let _ : CompactSpace SquareBdy := squareBdy_compact
  -- Radial projection `ℝ × ℝ \ {0} → SquareBdy`
  let normInf : ℝ × ℝ → ℝ := fun p ↦ max |p.1| |p.2|
  have hnorm_pos : ∀ p : ℝ × ℝ, p ≠ (0, 0) → 0 < normInf p := fun p hp ↦ by
    by_contra hle; push Not at hle
    have h1 : |p.1| ≤ 0 := le_trans (le_max_left _ _) hle
    have h2 : |p.2| ≤ 0 := le_trans (le_max_right _ _) hle
    exact hp (Prod.ext (abs_nonpos_iff.1 h1) (abs_nonpos_iff.1 h2))
  let rad : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 / normInf p, p.2 / normInf p)
  have hrad_norm : ∀ p : ℝ × ℝ, p ≠ (0, 0) → normInf (rad p) = 1 := fun p hp ↦ by
    have hpos : 0 < normInf p := hnorm_pos p hp
    dsimp [rad, normInf]
    rw [abs_div, abs_div, abs_of_pos hpos]
    rw [show max (|p.1| / max |p.1| |p.2|) (|p.2| / max |p.1| |p.2|) =
        max |p.1| |p.2| / max |p.1| |p.2| from by
      rcases le_total |p.1| |p.2| with h | h
      · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h (abs_nonneg p.2))]
      · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h (abs_nonneg p.1))]]
    exact div_self hpos.ne'
  -- Normalized homotopy `G : I × SquareBdy → ℝ × ℝ` landing in `SquareBdy`
  let G : I × SquareBdy → ℝ × ℝ := fun x ↦ rad (H x)
  have hGcont : Continuous G := by
    have hnorm_cont : Continuous (fun x : I × SquareBdy ↦ normInf (H x)) :=
      (continuous_fst.comp hHcont).abs.max (continuous_snd.comp hHcont).abs
    exact ((continuous_fst.comp hHcont).div hnorm_cont
        fun x ↦ (hnorm_pos _ (hHne x.1 x.2)).ne').prodMk
      ((continuous_snd.comp hHcont).div hnorm_cont
        fun x ↦ (hnorm_pos _ (hHne x.1 x.2)).ne')
  have hG0 : ∀ u : SquareBdy, G (0, u) = u.val := fun u ↦ by
    dsimp [G, rad]
    rw [hH0 u]
    have h1 : normInf u.val = 1 := u.property
    simp [h1]
  have hG1 : ∀ u : SquareBdy, G (1, u) = rad c := fun u ↦ by
    dsimp [G]; rw [hH1 u]
  -- Retraction `R : SquareDisc → ℝ × ℝ` landing in `SquareBdy`, followed by antipodal map `-R`
  let R : SquareDisc → ℝ × ℝ := fun p ↦
    if hp : p.val = (0, 0) then rad c
    else
      let s : I := ⟨1 - normInf p.val, sub_nonneg.2 p.property,
        by linarith [hnorm_pos p.val hp]⟩
      G (s, ⟨rad p.val, hrad_norm p.val hp⟩)
  have hR_norm : ∀ p : SquareDisc, normInf (R p) = 1 := fun p ↦ by
    by_cases hp : p.val = (0, 0)
    · simp only [R, hp, ↓reduceDIte]
      have hcne : c ≠ (0, 0) := by
        have u₀ : SquareBdy := ⟨(1, 0), by norm_num⟩
        exact hH1 u₀ ▸ hHne 1 u₀
      exact hrad_norm c hcne
    · simp only [R, hp, ↓reduceDIte]
      exact hrad_norm _ (hHne _ _)
  have hR_bdy : ∀ p : SquareDisc, normInf p.val = 1 → R p = p.val := fun p hp1 ↦ by
    have hp0 : p.val ≠ (0, 0) := fun h ↦ by simp [normInf, h] at hp1
    simp only [R, hp0, ↓reduceDIte]
    have hs0 : (⟨1 - normInf p.val, sub_nonneg.2 p.property,
        by linarith [hnorm_pos p.val hp0]⟩ : I) = 0 := Subtype.ext (by simp [hp1])
    rw [hs0, hG0]
    dsimp [rad]; simp [hp1]
  have hR_cont : Continuous R := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p.val = (0, 0)
    · -- Continuity at `(0, 0)` using compactness of `SquareBdy`
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hopen_tube : IsOpen {x : I × SquareBdy | dist (G x) (rad c) < ε} :=
        isOpen_lt (hGcont.dist continuous_const) continuous_const
      have h1_mem : ∀ u : SquareBdy, (1, u) ∈ {x : I × SquareBdy | dist (G x) (rad c) < ε} :=
        fun u ↦ by simp [hG1 u, hε]
      have hδ_ex : ∀ u : SquareBdy, ∃ (δ : ℝ) (W : Set SquareBdy),
          0 < δ ∧ IsOpen W ∧ u ∈ W ∧
          ∀ t : I, 1 - δ < (t : ℝ) → ∀ v ∈ W, dist (G (t, v)) (rad c) < ε := fun u ↦ by
        obtain ⟨U₁, U₂, hU₁o, hU₂o, h1U₁, huU₂, hsub⟩ :=
          isOpen_prod_iff.1 hopen_tube 1 u (h1_mem u)
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hU₁o.mem_nhds h1U₁)
        refine ⟨δ, U₂, hδ, hU₂o, huU₂, fun t ht v hv ↦ hsub ?_⟩
        refine ⟨hball ?_, hv⟩
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        change -δ < (t : ℝ) - 1 ∧ (t : ℝ) - 1 < δ
        constructor <;> linarith [t.property.2]
      choose δ W hδ hWo huW hWprop using hδ_ex
      have hcov : (univ : Set SquareBdy) ⊆ ⋃ u : SquareBdy, W u := fun u _ ↦
        mem_iUnion.2 ⟨u, huW u⟩
      obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover W hWo hcov
      have hFne : F.Nonempty := by
        have u₀ : SquareBdy := ⟨(1, 0), by norm_num⟩
        obtain ⟨u, huF, _⟩ := mem_iUnion₂.1 (hFcov (mem_univ u₀))
        exact ⟨u, huF⟩
      let δ₀ := F.inf' hFne δ
      have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff hFne).2 fun u _ ↦ hδ u
      have hnhds : {q : SquareDisc | normInf q.val < δ₀} ∈ 𝓝 p := by
        have hopen : IsOpen {q : SquareDisc | normInf q.val < δ₀} :=
          isOpen_lt ((continuous_fst.comp continuous_subtype_val).abs.max
            (continuous_snd.comp continuous_subtype_val).abs) continuous_const
        exact hopen.mem_nhds (by simp [normInf, hp, hδ₀])
      filter_upwards [hnhds] with q hq
      have hRp : R p = rad c := by simp [R, hp]
      rw [hRp]
      by_cases hq0 : q.val = (0, 0)
      · simp [R, hq0, hε]
      · simp only [R, hq0, ↓reduceDIte]
        let v : SquareBdy := ⟨rad q.val, hrad_norm q.val hq0⟩
        obtain ⟨u, huF, hvW⟩ := mem_iUnion₂.1 (hFcov (mem_univ v))
        have hδle : δ₀ ≤ δ u := Finset.inf'_le δ huF
        exact hWprop u ⟨1 - normInf q.val, sub_nonneg.2 q.property,
          by linarith [hnorm_pos q.val hq0]⟩ (by dsimp; linarith) v hvW
    · -- Continuity away from `(0, 0)`
      have hnhds : {q : SquareDisc | q.val ≠ (0, 0)} ∈ 𝓝 p :=
        (isClosed_singleton.isOpen_compl.preimage continuous_subtype_val).mem_nhds hp
      let f0 : SquareDisc → ℝ × ℝ := fun q ↦
        G (⟨max 0 (min 1 (1 - normInf q.val)), le_max_left _ _,
            max_le zero_le_one (min_le_left _ _)⟩,
          if hq : q.val = (0, 0) then ⟨(1, 0), by norm_num⟩
          else ⟨rad q.val, hrad_norm q.val hq⟩)
      have hrad_contAt : ContinuousAt (fun q : SquareDisc ↦
          (if hq : q.val = (0, 0) then (⟨(1, 0), by norm_num⟩ : SquareBdy)
           else ⟨rad q.val, hrad_norm q.val hq⟩)) p := by
        rw [ContinuousAt, tendsto_subtype_rng]
        change ContinuousAt (fun q : SquareDisc ↦
          (if hq : q.val = (0, 0) then (⟨(1, 0), by norm_num⟩ : SquareBdy)
           else ⟨rad q.val, hrad_norm q.val hq⟩).val) p
        have hnorm_cont : Continuous (fun q : SquareDisc ↦ normInf q.val) :=
          (continuous_fst.comp continuous_subtype_val).abs.max
            (continuous_snd.comp continuous_subtype_val).abs
        have hrad_at : ContinuousAt (fun q : SquareDisc ↦ rad q.val) p :=
          ((continuous_fst.comp continuous_subtype_val).continuousAt.div hnorm_cont.continuousAt
            (hnorm_pos p.val hp).ne').prodMk
          ((continuous_snd.comp continuous_subtype_val).continuousAt.div hnorm_cont.continuousAt
            (hnorm_pos p.val hp).ne')
        refine hrad_at.congr ?_
        filter_upwards [hnhds] with q hq
        simp [hq]
      have hs_cont : Continuous (fun q : SquareDisc ↦
          (⟨max 0 (min 1 (1 - normInf q.val)), le_max_left _ _,
            max_le zero_le_one (min_le_left _ _)⟩ : I)) := by
        have hnorm_cont : Continuous (fun q : SquareDisc ↦ normInf q.val) :=
          (continuous_fst.comp continuous_subtype_val).abs.max
            (continuous_snd.comp continuous_subtype_val).abs
        exact (continuous_const.max (continuous_const.min
          (continuous_const.sub hnorm_cont))).subtype_mk _
      have hf0_at : ContinuousAt f0 p :=
        hGcont.continuousAt.comp (hs_cont.continuousAt.prodMk hrad_contAt)
      refine hf0_at.congr ?_
      filter_upwards [hnhds] with q hq
      simp only [f0, R, hq, ↓reduceDIte]
      congr 1
      apply Prod.ext
      · apply Subtype.ext
        have h1 : 0 ≤ 1 - normInf q.val := sub_nonneg.2 q.property
        have h2 : 1 - normInf q.val ≤ 1 := by linarith [hnorm_pos q.val hq]
        simp [min_eq_right h2, max_eq_right h1]
      · rfl
  -- Antipodal map composed with retraction has no fixed point on `SquareDisc`
  let F : SquareDisc → SquareDisc := fun p ↦
    ⟨(-(R p).1, -(R p).2), by
      have h := hR_norm p
      dsimp [normInf] at h
      simp [abs_neg, h]⟩
  have hF_cont : Continuous F :=
    ((continuous_fst.comp hR_cont).neg.prodMk (continuous_snd.comp hR_cont).neg).subtype_mk _
  obtain ⟨p, hp⟩ := squareDisc_fixedPointProperty.out F hF_cont
  have hRp_eq : (-(R p).1, -(R p).2) = p.val := congrArg Subtype.val hp
  have hp_norm : normInf p.val = 1 := by
    rw [← hRp_eq]
    have h := hR_norm p
    dsimp [normInf] at h ⊢
    simpa [abs_neg] using h
  have hRp_self : R p = p.val := hR_bdy p hp_norm
  rw [hRp_self] at hRp_eq
  have h1 : -p.val.1 = p.val.1 := congrArg Prod.fst hRp_eq
  have h2 : -p.val.2 = p.val.2 := congrArg Prod.snd hRp_eq
  have hx0 : p.val.1 = 0 := by linarith
  have hy0 : p.val.2 = 0 := by linarith
  simp [normInf, hx0, hy0] at hp_norm

/-- Local punctured-neighbourhood contractibility of `SquareBdy`-loops around a point `p`. -/
private def HasNullHomotopicPuncturedLoops (X : Type*) [TopologicalSpace X] (p : X) : Prop :=
  ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧
    ∀ (f : SquareBdy → X), Continuous f → (∀ u, f u ∈ V \ {p}) →
      ∃ H : I × SquareBdy → X, Continuous H ∧
        (∀ t u, H (t, u) ∈ U \ {p}) ∧ (∀ u, H (0, u) = f u) ∧ ∃ c, ∀ u, H (1, u) = c

/-- `HasNullHomotopicPuncturedLoops` is invariant under homeomorphisms. -/
private theorem hasNullHomotopicPuncturedLoops_of_homeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) {p : X}
    (h : HasNullHomotopicPuncturedLoops X p) : HasNullHomotopicPuncturedLoops Y (e p) := by
  intro U hU
  have hpre : e ⁻¹' U ∈ 𝓝 p := e.continuous.continuousAt.preimage_mem_nhds hU
  obtain ⟨V, hV, hVU, hloop⟩ := h (e ⁻¹' U) hpre
  refine ⟨e '' V, e.isOpenMap.image_mem_nhds hV, image_subset_iff.2 hVU, fun f hf hfm ↦ ?_⟩
  obtain ⟨H, hHcont, hHmem, hH0, c, hH1⟩ := hloop (e.symm ∘ f) (e.symm.continuous.comp hf)
    fun u ↦ by
      obtain ⟨⟨v, hvV, hvf⟩, hne⟩ := hfm u
      refine ⟨?_, fun heq ↦ hne ?_⟩
      · change e.symm (f u) ∈ V
        rw [← hvf, e.symm_apply_apply]; exact hvV
      · have hfeq : e.symm (f u) = p := heq
        have := congrArg e hfeq
        simpa using this
  refine ⟨e ∘ H, e.continuous.comp hHcont, fun t u ↦ ?_, fun u ↦ by simp [hH0 u], e c,
    fun u ↦ by simp [hH1 u]⟩
  obtain ⟨h1, h2⟩ := hHmem t u
  exact ⟨h1, fun heq ↦ h2 (e.injective heq)⟩

/-- Boundary points `(x, 0)` of `ℝ × Set.Ico 0 1` satisfy `HasNullHomotopicPuncturedLoops`. -/
private theorem closedHalfPlane_boundary_loops (x : ℝ) :
    HasNullHomotopicPuncturedLoops (ℝ × Set.Ico (0 : ℝ) 1) (x, ⟨0, le_rfl, zero_lt_one⟩) := by
  intro U hU
  obtain ⟨U₁, hU₁, U₂, hU₂, hUsub⟩ := mem_nhds_prod_iff.1 hU
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.mem_nhds_iff.1 hU₁
  rw [nhds_subtype_eq_comap] at hU₂
  obtain ⟨W₂, hW₂, hW₂sub⟩ := Filter.mem_comap.1 hU₂
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.mem_nhds_iff.1 hW₂
  let ε := min (min ε₁ ε₂) (1 / 2 : ℝ)
  have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) (by norm_num)
  have hε1 : ε ≤ ε₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε2 : ε ≤ ε₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hεhalf : ε ≤ 1 / 2 := min_le_right _ _
  let V : Set (ℝ × Set.Ico (0 : ℝ) 1) :=
    Ioo (x - ε) (x + ε) ×ˢ {t : Set.Ico (0 : ℝ) 1 | (t : ℝ) < ε}
  have hVo : IsOpen V :=
    isOpen_Ioo.prod (isOpen_Iio.preimage continuous_subtype_val)
  have hVmem : (x, (⟨0, le_rfl, zero_lt_one⟩ : Set.Ico (0 : ℝ) 1)) ∈ V :=
    ⟨⟨by linarith, by linarith⟩, hε⟩
  have hVU : V ⊆ U := by
    rintro ⟨a, t⟩ ⟨⟨ha1, ha2⟩, ht⟩
    have htlt : (t : ℝ) < ε := ht
    refine hUsub ⟨hball₁ ?_, hW₂sub (hball₂ ?_)⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [t.property.1]
  refine ⟨V, hVo.mem_nhds hVmem, hVU, fun f hf hfm ↦ ?_⟩
  let c : ℝ × Set.Ico (0 : ℝ) 1 := (x, ⟨ε / 2, by linarith, by linarith⟩)
  let H : I × SquareBdy → ℝ × Set.Ico (0 : ℝ) 1 := fun p ↦
    ((1 - (p.1 : ℝ)) * (f p.2).1 + (p.1 : ℝ) * x,
     ⟨(1 - (p.1 : ℝ)) * ((f p.2).2 : ℝ) + (p.1 : ℝ) * (ε / 2), by
        nlinarith [p.1.property.1, p.1.property.2, (f p.2).2.property.1, hε],
      by
        have ht : ((f p.2).2 : ℝ) < ε := (hfm p.2).1.2
        nlinarith [p.1.property.1, p.1.property.2, hεhalf]⟩)
  have hHcont : Continuous H := by
    refine Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _)
    · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_fst.comp (hf.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
    · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp (continuous_snd.comp (hf.comp continuous_snd)))).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  refine ⟨H, hHcont, fun t u ↦ ⟨hVU ?_, ?_⟩, fun u ↦ ?_, c, fun u ↦ ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · have h1 := (hfm u).1.1.1; dsimp [H]
      have ht0 : 0 ≤ (t : ℝ) := t.property.1
      have ht1 : (t : ℝ) ≤ 1 := t.property.2
      rcases eq_or_lt_of_le ht0 with ht0' | ht0'
      · rw [← ht0']; linarith
      · nlinarith [h1, hε, ht0', ht1]
    · have h2 := (hfm u).1.1.2; dsimp [H]
      have ht0 : 0 ≤ (t : ℝ) := t.property.1
      have ht1 : (t : ℝ) ≤ 1 := t.property.2
      rcases eq_or_lt_of_le ht0 with ht0' | ht0'
      · rw [← ht0']; linarith
      · nlinarith [h2, hε, ht0', ht1]
    · have ht : ((f u).2 : ℝ) < ε := (hfm u).1.2
      have ht0 : 0 ≤ (t : ℝ) := t.property.1
      have ht1 : (t : ℝ) ≤ 1 := t.property.2
      change (1 - (t : ℝ)) * ((f u).2 : ℝ) + (t : ℝ) * (ε / 2) < ε
      rcases eq_or_lt_of_le ht0 with ht0' | ht0'
      · rw [← ht0']; linarith
      · nlinarith [ht, hε, ht0', ht1]
  · intro heq
    by_cases ht0 : (t : ℝ) = 0
    · have ht' : t = 0 := Subtype.ext ht0
      have : H (0, u) = f u := by ext <;> simp [H]
      exact (hfm u).2 (by simpa [ht', this] using heq)
    · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht0)
      have h2 := congrArg (fun q : ℝ × Set.Ico (0 : ℝ) 1 ↦ (q.2 : ℝ)) heq
      dsimp [H] at h2
      nlinarith [t.property.2, (f u).2.property.1]
  · ext <;> simp [H]
  · ext <;> simp [H, c]

/-- Interior points `(x, y)` with `0 < y < 1` of `ℝ × Set.Ico 0 1` fail
`HasNullHomotopicPuncturedLoops`. -/
private theorem closedHalfPlane_interior_not_loops (x : ℝ) (y : Set.Ico (0 : ℝ) 1)
    (hy : 0 < (y : ℝ)) :
    ¬HasNullHomotopicPuncturedLoops (ℝ × Set.Ico (0 : ℝ) 1) (x, y) := by
  intro hloops
  let U : Set (ℝ × Set.Ico (0 : ℝ) 1) := univ ×ˢ {t : Set.Ico (0 : ℝ) 1 | 0 < (t : ℝ)}
  have hUo : IsOpen U := isOpen_univ.prod (isOpen_Ioi.preimage continuous_subtype_val)
  obtain ⟨V, hV, hVU, hnull⟩ := hloops U (hUo.mem_nhds ⟨trivial, hy⟩)
  obtain ⟨U₁, hU₁, U₂, hU₂, hVsub⟩ := mem_nhds_prod_iff.1 hV
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.mem_nhds_iff.1 hU₁
  rw [nhds_subtype_eq_comap] at hU₂
  obtain ⟨W₂, hW₂, hW₂sub⟩ := Filter.mem_comap.1 hU₂
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.mem_nhds_iff.1 hW₂
  let m := min (min ε₁ ε₂) (min (y : ℝ) (1 - (y : ℝ)))
  let δ := m / 2
  have hm : 0 < m := lt_min (lt_min hε₁ hε₂) (lt_min hy (sub_pos.2 y.property.2))
  have hδ : 0 < δ := half_pos hm
  have hδ1 : δ < ε₁ := by
    have : m ≤ ε₁ := le_trans (min_le_left _ _) (min_le_left _ _)
    dsimp [δ]; linarith
  have hδ2 : δ < ε₂ := by
    have : m ≤ ε₂ := le_trans (min_le_left _ _) (min_le_right _ _)
    dsimp [δ]; linarith
  have hδy : δ < (y : ℝ) := by
    have : m ≤ (y : ℝ) := le_trans (min_le_right _ _) (min_le_left _ _)
    dsimp [δ]; linarith
  have hδ1y : δ < 1 - (y : ℝ) := by
    have : m ≤ 1 - (y : ℝ) := le_trans (min_le_right _ _) (min_le_right _ _)
    dsimp [δ]; linarith
  let f : SquareBdy → ℝ × Set.Ico (0 : ℝ) 1 := fun u ↦
    (x + δ * u.val.1, ⟨(y : ℝ) + δ * u.val.2, by
      have hu2 : |u.val.2| ≤ 1 := le_trans (le_max_right _ _) u.property.le
      have := abs_le.1 hu2
      constructor <;> nlinarith⟩)
  have hf_cont : Continuous f :=
    (continuous_const.add (continuous_const.mul
      (continuous_fst.comp continuous_subtype_val))).prodMk
      ((continuous_const.add (continuous_const.mul
        (continuous_snd.comp continuous_subtype_val))).subtype_mk _)
  have hf_mem : ∀ u : SquareBdy, f u ∈ V \ {(x, y)} := fun u ↦ by
    have hu1 : |u.val.1| ≤ 1 := le_trans (le_max_left _ _) u.property.le
    have hu2 : |u.val.2| ≤ 1 := le_trans (le_max_right _ _) u.property.le
    refine ⟨hVsub ⟨hball₁ ?_, hW₂sub (hball₂ ?_)⟩, fun heq ↦ ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hδ]
      nlinarith
    · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hδ]
      nlinarith
    · have h1 : δ * u.val.1 = 0 := by
        have := congrArg Prod.fst heq; dsimp [f] at this; linarith
      have h2 : δ * u.val.2 = 0 := by
        have := congrArg (fun q : ℝ × Set.Ico (0 : ℝ) 1 ↦ (q.2 : ℝ)) heq
        dsimp [f] at this; linarith
      have hu10 : u.val.1 = 0 := (mul_eq_zero.1 h1).resolve_left hδ.ne'
      have hu20 : u.val.2 = 0 := (mul_eq_zero.1 h2).resolve_left hδ.ne'
      have := u.property
      simp [hu10, hu20] at this
  obtain ⟨H, hHcont, hHmem, hH0, c, hH1⟩ := hnull f hf_cont hf_mem
  apply squareBdy_not_nullhomotopic_in_puncturedPlane
  let H' : I × SquareBdy → ℝ × ℝ := fun p ↦
    (((H p).1 - x) / δ, (((H p).2 : ℝ) - (y : ℝ)) / δ)
  have hH'cont : Continuous H' :=
    (((continuous_fst.comp hHcont).sub continuous_const).div_const δ).prodMk
      (((continuous_subtype_val.comp (continuous_snd.comp hHcont)).sub
        continuous_const).div_const δ)
  refine ⟨H', hH'cont, fun t u heq ↦ ?_, fun u ↦ ?_, (((c.1 - x) / δ), ((c.2 : ℝ) - (y : ℝ)) / δ),
    fun u ↦ by simp [H', hH1 u]⟩
  · have h1 : (H (t, u)).1 = x := by
      have := congrArg Prod.fst heq; dsimp [H'] at this
      have := (div_eq_zero_iff.1 this).resolve_right hδ.ne'; linarith
    have h2 : ((H (t, u)).2 : ℝ) = (y : ℝ) := by
      have := congrArg Prod.snd heq; dsimp [H'] at this
      have := (div_eq_zero_iff.1 this).resolve_right hδ.ne'; linarith
    exact (hHmem t u).2 (Prod.ext h1 (Subtype.ext h2))
  · dsimp [H']
    rw [hH0 u]
    dsimp [f]
    ext <;> field_simp [hδ.ne'] <;> ring

/-- `ℝ × Set.Ico (0 : ℝ) 1` is not homogeneous. -/
theorem closedHalfPlane_not_homogeneous : ¬HomogeneousSpace (ℝ × Set.Ico (0 : ℝ) 1) := by
  intro _
  let p0 : ℝ × Set.Ico (0 : ℝ) 1 := (0, ⟨0, le_rfl, zero_lt_one⟩)
  let p1 : ℝ × Set.Ico (0 : ℝ) 1 := (0, ⟨1 / 2, by norm_num, by norm_num⟩)
  obtain ⟨e, he⟩ := HomogeneousSpace.out p0 p1
  have h1 : HasNullHomotopicPuncturedLoops (ℝ × Set.Ico (0 : ℝ) 1) p1 :=
    he ▸ hasNullHomotopicPuncturedLoops_of_homeomorph e (closedHalfPlane_boundary_loops 0)
  exact closedHalfPlane_interior_not_loops 0 ⟨1 / 2, by norm_num, by norm_num⟩ (by norm_num) h1

/-- `ℝ × Set.Ico (0 : ℝ) 1` is not bihomogeneous. -/
theorem closedHalfPlane_not_bihomogeneous : ¬BihomogeneousSpace (ℝ × Set.Ico (0 : ℝ) 1) := fun _ ↦
  closedHalfPlane_not_homogeneous bihomogeneous_homogeneous

/-- `ℝ × Set.Ico (0 : ℝ) 1` does not admit a topological group structure. -/
theorem closedHalfPlane_not_admitsTopologicalGroupStructure :
    ¬AdmitsTopologicalGroupStructure (ℝ × Set.Ico (0 : ℝ) 1) := fun _ ↦
  closedHalfPlane_not_bihomogeneous admitsTopologicalGroupStructure_bihomogeneous

/-- `ℝ × Set.Ico (0 : ℝ) 1` is not countable dense homogeneous. -/
theorem closedHalfPlane_not_countableDenseHomogeneous :
    ¬CountableDenseHomogeneousSpace (ℝ × Set.Ico (0 : ℝ) 1) := by
  intro _
  let U : Set (ℝ × Set.Ico (0 : ℝ) 1) := {p | ¬HasNullHomotopicPuncturedLoops _ p}
  have hUeq : U = univ ×ˢ {t : Set.Ico (0 : ℝ) 1 | 0 < (t : ℝ)} := by
    ext ⟨x, t⟩
    simp only [U, mem_ofPred_eq, mem_prod, mem_univ, true_and]
    constructor
    · intro hnot
      by_contra hle
      have ht0 : (t : ℝ) = 0 := le_antisymm (not_lt.1 hle) t.property.1
      have hteq : t = ⟨0, le_rfl, zero_lt_one⟩ := Subtype.ext ht0
      exact hnot (hteq ▸ closedHalfPlane_boundary_loops x)
    · exact closedHalfPlane_interior_not_loops x t
  have hUo : IsOpen U := hUeq ▸ isOpen_univ.prod (isOpen_Ioi.preimage continuous_subtype_val)
  have hUinv : ∀ h : (ℝ × Set.Ico (0 : ℝ) 1) ≃ₜ (ℝ × Set.Ico (0 : ℝ) 1), h '' U = U := by
    intro h
    ext y
    simp only [mem_image, U, mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩ hy
      exact hx (by simpa using hasNullHomotopicPuncturedLoops_of_homeomorph h.symm hy)
    · intro hy
      refine ⟨h.symm y, fun hx ↦ hy ?_, h.apply_symm_apply y⟩
      simpa using hasNullHomotopicPuncturedLoops_of_homeomorph h hx
  have hUcl : IsClopen U := cdh_secondCountable_invariant_open_isClopen hUo hUinv
  have hconn : PreconnectedSpace (ℝ × Set.Ico (0 : ℝ) 1) := by
    have _ : ConnectedSpace (Set.Ico (0 : ℝ) 1) :=
      isConnected_iff_connectedSpace.1 (isConnected_Ico zero_lt_one)
    infer_instance
  rcases isClopen_iff.1 hUcl with h0 | h1
  · have hmem : (0, (⟨1 / 2, by norm_num, by norm_num⟩ : Set.Ico (0 : ℝ) 1)) ∈ U := by
      rw [hUeq]; exact ⟨trivial, by norm_num⟩
    rw [h0] at hmem; exact hmem
  · have hmem : (0, (⟨0, le_rfl, zero_lt_one⟩ : Set.Ico (0 : ℝ) 1)) ∈ U := h1 ▸ trivial
    rw [hUeq] at hmem
    exact (lt_irrefl (0 : ℝ)) hmem.2

/-- `ℝ × Set.Ico (0 : ℝ) 1` has no isolated points. -/
theorem closedHalfPlane_not_hasIsolatedPoint :
    ¬HasIsolatedPoint (ℝ × Set.Ico (0 : ℝ) 1) := by
  rintro ⟨⟨x, t⟩, hx⟩
  have hopen : IsOpen ({x} : Set ℝ) := by
    have heq : ({x} : Set ℝ) = (fun r : ℝ ↦ (r, t)) ⁻¹' {(x, t)} := by ext r; simp
    rw [heq]; exact hx.preimage (continuous_id.prodMk continuous_const)
  exact not_isOpen_singleton x hopen

/-- `ℝ × Set.Ico (0 : ℝ) 1` is not rigid. -/
theorem closedHalfPlane_not_rigid : ¬RigidSpace (ℝ × Set.Ico (0 : ℝ) 1) := by
  intro hrig
  let e : (ℝ × Set.Ico (0 : ℝ) 1) ≃ₜ (ℝ × Set.Ico (0 : ℝ) 1) :=
    (Homeomorph.addRight (1 : ℝ)).prodCongr (Homeomorph.refl _)
  have h1 := congrArg (fun f : (ℝ × Set.Ico (0 : ℝ) 1) ≃ₜ _ ↦
    (f (0, ⟨0, le_rfl, zero_lt_one⟩)).1) (RigidSpace.out e)
  norm_num [e] at h1

/-- Homeomorphism between `HyperbolicRegion` and `(ℝ × Set.Ico 0 1) ⊕ (ℝ × Set.Ico 0 1)`. -/
private def hyperbolicRegionHomeoTwoHalfPlanes :
    HyperbolicRegion ≃ₜ (ℝ × Set.Ico (0 : ℝ) 1) ⊕ (ℝ × Set.Ico (0 : ℝ) 1) := by
  let eNz : {x : ℝ | x ≠ 0} ≃ₜ ℝ ⊕ ℝ :=
    { toFun := fun x ↦ if 0 < x.val then Sum.inr (Real.log x.val) else Sum.inl (Real.log (-x.val))
      invFun := Sum.elim (fun t ↦ ⟨-Real.exp t, neg_ne_zero.2 (Real.exp_pos t).ne'⟩)
        (fun t ↦ ⟨Real.exp t, (Real.exp_pos t).ne'⟩)
      left_inv := fun x ↦ Subtype.ext (by
        by_cases h : 0 < x.val
        · simp [h, Real.exp_log h]
        · have hneg : 0 < -x.val := by
            have : x.val < 0 := lt_of_le_of_ne (not_lt.1 h) x.property
            linarith
          simp only [h, ↓reduceIte, Sum.elim_inl]
          rw [Real.exp_log hneg, neg_neg])
      right_inv := fun s ↦ by
        rcases s with t | t
        · have hnot : ¬(0 < -Real.exp t) := not_lt.2 (by linarith [Real.exp_pos t])
          simp [hnot]
        · simp [Real.exp_pos t]
      continuous_toFun := by
        rw [continuous_iff_continuousAt]
        intro x
        by_cases h : 0 < x.val
        · have hmem : {y : {x : ℝ | x ≠ 0} | 0 < y.val} ∈ 𝓝 x :=
            (isOpen_Ioi.preimage continuous_subtype_val).mem_nhds h
          have hc : ContinuousAt (fun y : {x : ℝ | x ≠ 0} ↦ Sum.inr (Real.log y.val) :
              {x : ℝ | x ≠ 0} → ℝ ⊕ ℝ) x :=
            continuous_inr.continuousAt.comp
              (Real.continuousAt_log h.ne' |>.comp continuous_subtype_val.continuousAt)
          refine hc.congr ?_
          filter_upwards [hmem] with y hy
          simp [hy]
        · have hlt : x.val < 0 := lt_of_le_of_ne (not_lt.1 h) x.property
          have hmem : {y : {x : ℝ | x ≠ 0} | y.val < 0} ∈ 𝓝 x :=
            (isOpen_Iio.preimage continuous_subtype_val).mem_nhds hlt
          have hc : ContinuousAt (fun y : {x : ℝ | x ≠ 0} ↦ Sum.inl (Real.log (-y.val)) :
              {x : ℝ | x ≠ 0} → ℝ ⊕ ℝ) x :=
            continuous_inl.continuousAt.comp
              ((Real.continuousAt_log (by linarith)).comp
                (continuous_subtype_val.neg.continuousAt))
          refine hc.congr ?_
          filter_upwards [hmem] with y hy
          simp [not_lt.2 (le_of_lt hy)]
      continuous_invFun :=
        ((Real.continuous_exp.neg).subtype_mk _).sumElim (Real.continuous_exp.subtype_mk _) }
  let eRay : Ici (1 : ℝ) ≃ₜ Set.Ico (0 : ℝ) 1 :=
    (ClosedRealRaySums.upper 1).trans HalfOpenInterval.homeomorphIci.symm
  let eSumProd : ((ℝ ⊕ ℝ) × Set.Ico (0 : ℝ) 1) ≃ₜ
      (ℝ × Set.Ico (0 : ℝ) 1) ⊕ (ℝ × Set.Ico (0 : ℝ) 1) :=
    Homeomorph.sumProdDistrib
  exact (HyperbolicRegion.productHomeomorph.trans (eNz.prodCongr eRay)).trans eSumProd

/-- Helper: boundary vs interior points in `(ℝ × Set.Ico 0 1) ⊕ (ℝ × Set.Ico 0 1)`. -/
private theorem sumClosedHalfPlane_loops_iff
    (p : (ℝ × Set.Ico (0 : ℝ) 1) ⊕ (ℝ × Set.Ico (0 : ℝ) 1)) :
    HasNullHomotopicPuncturedLoops _ p ↔
      (match p with | Sum.inl q => (q.2 : ℝ) = 0 | Sum.inr q => (q.2 : ℝ) = 0) := by
  have haux : ∀ (q : ℝ × Set.Ico (0 : ℝ) 1),
      HasNullHomotopicPuncturedLoops ((ℝ × Set.Ico (0 : ℝ) 1) ⊕ (ℝ × Set.Ico (0 : ℝ) 1))
        (Sum.inl q) ↔ HasNullHomotopicPuncturedLoops (ℝ × Set.Ico (0 : ℝ) 1) q := by
    intro q
    constructor
    · intro h U hU
      have hU' : Sum.inl '' U ∈ 𝓝 (Sum.inl q :
          (ℝ × Set.Ico (0 : ℝ) 1) ⊕ (ℝ × Set.Ico (0 : ℝ) 1)) :=
        IsOpenEmbedding.inl.isOpenMap.image_mem_nhds hU
      obtain ⟨V, hV, hVU, hloop⟩ := h (Sum.inl '' U) hU'
      refine ⟨Sum.inl ⁻¹' V, continuous_inl.continuousAt.preimage_mem_nhds hV,
        fun z hz ↦ by rcases hVU hz with ⟨w, hw, hwz⟩; exact Sum.inl_injective hwz ▸ hw,
        fun f hf hfm ↦ ?_⟩
      obtain ⟨H, hHcont, hHmem, hH0, c, hH1⟩ := hloop (Sum.inl ∘ f) (continuous_inl.comp hf)
        fun u ↦ ⟨(hfm u).1, fun heq ↦ (hfm u).2 (Sum.inl_injective heq)⟩
      have hHinl : ∀ t u, ∃ w ∈ U, Sum.inl w = H (t, u) := fun t u ↦ (hHmem t u).1
      let H' : I × SquareBdy → ℝ × Set.Ico (0 : ℝ) 1 := fun x ↦ (hHinl x.1 x.2).choose
      have hH'eq : ∀ x, Sum.inl (H' x) = H x := fun x ↦ (hHinl x.1 x.2).choose_spec.2
      have hH'cont : Continuous H' := by
        rw [(IsOpenEmbedding.inl (X := ℝ × Set.Ico (0 : ℝ) 1)
          (Y := ℝ × Set.Ico (0 : ℝ) 1)).isInducing.continuous_iff]
        have : Sum.inl ∘ H' = H := funext hH'eq
        rwa [this]
      refine ⟨H', hH'cont, fun t u ↦ ⟨(hHinl t u).choose_spec.1, fun heq ↦ (hHmem t u).2 (by
        have heq' : H' (t, u) = q := heq
        change H (t, u) = Sum.inl q
        rw [← hH'eq, heq'])⟩, fun u ↦ Sum.inl_injective (by rw [hH'eq, hH0 u]; rfl),
        H' (1, ⟨(1, 0), by norm_num⟩), fun u ↦ Sum.inl_injective (by
          rw [hH'eq, hH'eq, hH1 u, hH1])⟩
    · intro h U hU
      have hpre : Sum.inl ⁻¹' U ∈ 𝓝 q := continuous_inl.continuousAt.preimage_mem_nhds hU
      obtain ⟨V, hV, hVU, hloop⟩ := h (Sum.inl ⁻¹' U) hpre
      refine ⟨Sum.inl '' V, IsOpenEmbedding.inl.isOpenMap.image_mem_nhds hV,
        image_subset_iff.2 hVU, fun f hf hfm ↦ ?_⟩
      have hfinl : ∀ u, ∃ v ∈ V, Sum.inl v = f u := fun u ↦ (hfm u).1
      let f' : SquareBdy → ℝ × Set.Ico (0 : ℝ) 1 := fun u ↦ (hfinl u).choose
      have hf'eq : ∀ u, Sum.inl (f' u) = f u := fun u ↦ (hfinl u).choose_spec.2
      have hf'cont : Continuous f' := by
        rw [(IsOpenEmbedding.inl (X := ℝ × Set.Ico (0 : ℝ) 1)
          (Y := ℝ × Set.Ico (0 : ℝ) 1)).isInducing.continuous_iff]
        have : Sum.inl ∘ f' = f := funext hf'eq
        rwa [this]
      obtain ⟨H, hHcont, hHmem, hH0, c, hH1⟩ := hloop f' hf'cont fun u ↦
        ⟨(hfinl u).choose_spec.1, fun heq ↦ (hfm u).2 (by
          change f u = Sum.inl q
          rw [← hf'eq, heq])⟩
      refine ⟨Sum.inl ∘ H, continuous_inl.comp hHcont, fun t u ↦
        ⟨(hHmem t u).1, fun heq ↦ (hHmem t u).2 (Sum.inl_injective heq)⟩,
        fun u ↦ by simp [hH0 u, hf'eq u], Sum.inl c, fun u ↦ by simp [hH1 u]⟩
  rcases p with q | q
  · rw [haux q]
    constructor
    · intro h
      by_contra hne
      have hpos : 0 < (q.2 : ℝ) := lt_of_le_of_ne q.2.property.1 (Ne.symm hne)
      exact closedHalfPlane_interior_not_loops q.1 q.2 hpos h
    · intro h0
      have hqeq : q = (q.1, ⟨0, le_rfl, zero_lt_one⟩) := Prod.ext rfl (Subtype.ext h0)
      exact hqeq ▸ closedHalfPlane_boundary_loops q.1
  · let sw := Homeomorph.sumComm (ℝ × Set.Ico (0 : ℝ) 1) (ℝ × Set.Ico (0 : ℝ) 1)
    have hsw : HasNullHomotopicPuncturedLoops _ (Sum.inr q : _ ⊕ _) ↔
        HasNullHomotopicPuncturedLoops _ (Sum.inl q : _ ⊕ _) :=
      ⟨fun h ↦ by simpa [sw] using hasNullHomotopicPuncturedLoops_of_homeomorph sw h,
       fun h ↦ by simpa [sw] using hasNullHomotopicPuncturedLoops_of_homeomorph sw h⟩
    rw [hsw, haux q]
    constructor
    · intro h
      by_contra hne
      have hpos : 0 < (q.2 : ℝ) := lt_of_le_of_ne q.2.property.1 (Ne.symm hne)
      exact closedHalfPlane_interior_not_loops q.1 q.2 hpos h
    · intro h0
      have hqeq : q = (q.1, ⟨0, le_rfl, zero_lt_one⟩) := Prod.ext rfl (Subtype.ext h0)
      exact hqeq ▸ closedHalfPlane_boundary_loops q.1

/-- `HyperbolicRegion` is not homogeneous. -/
theorem hyperbolicRegion_not_homogeneous : ¬HomogeneousSpace HyperbolicRegion := by
  intro _
  have _ : HomogeneousSpace ((ℝ × Set.Ico (0 : ℝ) 1) ⊕ (ℝ × Set.Ico (0 : ℝ) 1)) :=
    (Homeomorph.homogeneousSpace_iff hyperbolicRegionHomeoTwoHalfPlanes).1 inferInstance
  let p0 : (ℝ × Set.Ico (0 : ℝ) 1) ⊕ (ℝ × Set.Ico (0 : ℝ) 1) :=
    Sum.inl (0, ⟨0, le_rfl, zero_lt_one⟩)
  let p1 : (ℝ × Set.Ico (0 : ℝ) 1) ⊕ (ℝ × Set.Ico (0 : ℝ) 1) :=
    Sum.inl (0, ⟨1 / 2, by norm_num, by norm_num⟩)
  obtain ⟨e, he⟩ := HomogeneousSpace.out p0 p1
  have h0 : HasNullHomotopicPuncturedLoops _ p0 := (sumClosedHalfPlane_loops_iff p0).2 rfl
  have h1 : HasNullHomotopicPuncturedLoops _ p1 :=
    he ▸ hasNullHomotopicPuncturedLoops_of_homeomorph e h0
  have hEq := (sumClosedHalfPlane_loops_iff p1).1 h1
  norm_num [p1] at hEq

/-- `HyperbolicRegion` is not bihomogeneous. -/
theorem hyperbolicRegion_not_bihomogeneous : ¬BihomogeneousSpace HyperbolicRegion := fun _ ↦
  hyperbolicRegion_not_homogeneous bihomogeneous_homogeneous

/-- `HyperbolicRegion` does not admit a topological group structure. -/
theorem hyperbolicRegion_not_admitsTopologicalGroupStructure :
    ¬AdmitsTopologicalGroupStructure HyperbolicRegion := fun _ ↦
  hyperbolicRegion_not_bihomogeneous admitsTopologicalGroupStructure_bihomogeneous

/-- `HyperbolicRegion` is not countable dense homogeneous. -/
theorem hyperbolicRegion_not_countableDenseHomogeneous :
    ¬CountableDenseHomogeneousSpace HyperbolicRegion := by
  intro _
  have _ : CountableDenseHomogeneousSpace ((ℝ × Set.Ico (0 : ℝ) 1) ⊕ (ℝ × Set.Ico (0 : ℝ) 1)) :=
    (Homeomorph.countableDenseHomogeneousSpace_iff hyperbolicRegionHomeoTwoHalfPlanes).1
      inferInstance
  let U : Set ((ℝ × Set.Ico (0 : ℝ) 1) ⊕ (ℝ × Set.Ico (0 : ℝ) 1)) :=
    {p | ¬HasNullHomotopicPuncturedLoops _ p}
  have hUeq : U = (Sum.inl '' (univ ×ˢ {t : Set.Ico (0 : ℝ) 1 | 0 < (t : ℝ)})) ∪
      (Sum.inr '' (univ ×ˢ {t : Set.Ico (0 : ℝ) 1 | 0 < (t : ℝ)})) := by
    ext p
    simp only [U, mem_ofPred_eq, sumClosedHalfPlane_loops_iff, mem_union, mem_image, mem_prod,
      mem_univ, true_and]
    rcases p with q | q
    · constructor
      · intro h
        exact Or.inl ⟨q, lt_of_le_of_ne q.2.property.1 (Ne.symm h), rfl⟩
      · rintro (⟨q', hq', heq⟩ | ⟨_, _, heq⟩)
        · have : q' = q := Sum.inl_injective heq
          subst this
          exact hq'.ne'
        · cases heq
    · constructor
      · intro h
        exact Or.inr ⟨q, lt_of_le_of_ne q.2.property.1 (Ne.symm h), rfl⟩
      · rintro (⟨_, _, heq⟩ | ⟨q', hq', heq⟩)
        · cases heq
        · have : q' = q := Sum.inr_injective heq
          subst this
          exact hq'.ne'
  have hUo : IsOpen U := hUeq ▸
    (IsOpenEmbedding.inl.isOpenMap _
      (isOpen_univ.prod (isOpen_Ioi.preimage continuous_subtype_val))).union
    (IsOpenEmbedding.inr.isOpenMap _
      (isOpen_univ.prod (isOpen_Ioi.preimage continuous_subtype_val)))
  have hUinv : ∀ h : ((ℝ × Set.Ico (0 : ℝ) 1) ⊕ (ℝ × Set.Ico (0 : ℝ) 1)) ≃ₜ _, h '' U = U := by
    intro h
    ext y
    simp only [mem_image, U, mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩ hy
      exact hx (by simpa using hasNullHomotopicPuncturedLoops_of_homeomorph h.symm hy)
    · intro hy
      refine ⟨h.symm y, fun hx ↦ hy ?_, h.apply_symm_apply y⟩
      simpa using hasNullHomotopicPuncturedLoops_of_homeomorph h hx
  have hUcl : IsClopen U := cdh_secondCountable_invariant_open_isClopen hUo hUinv
  have hpre_cl : IsClopen (Sum.inl ⁻¹' U : Set (ℝ × Set.Ico (0 : ℝ) 1)) :=
    hUcl.preimage continuous_inl
  have hconn : PreconnectedSpace (ℝ × Set.Ico (0 : ℝ) 1) := by
    have _ : ConnectedSpace (Set.Ico (0 : ℝ) 1) :=
      isConnected_iff_connectedSpace.1 (isConnected_Ico zero_lt_one)
    infer_instance
  rcases isClopen_iff.1 hpre_cl with h0 | h1
  · have hmem : (0, (⟨1 / 2, by norm_num, by norm_num⟩ : Set.Ico (0 : ℝ) 1)) ∈
        (Sum.inl ⁻¹' U : Set (ℝ × Set.Ico (0 : ℝ) 1)) := by
      change Sum.inl _ ∈ U; rw [hUeq]; exact Or.inl ⟨_, ⟨trivial, by norm_num⟩, rfl⟩
    rw [h0] at hmem; exact hmem
  · have hmem : (0, (⟨0, le_rfl, zero_lt_one⟩ : Set.Ico (0 : ℝ) 1)) ∈
        (Sum.inl ⁻¹' U : Set (ℝ × Set.Ico (0 : ℝ) 1)) := h1 ▸ trivial
    change Sum.inl _ ∈ U at hmem
    rw [hUeq] at hmem
    rcases hmem with ⟨q, ⟨_, hq⟩, heq⟩ | ⟨_, _, heq⟩
    · have hqpos : (0 : ℝ) < (q.2 : ℝ) := hq
      have h2 := congrArg (fun p : ℝ × Set.Ico (0 : ℝ) 1 ↦ (p.2 : ℝ)) (Sum.inl_injective heq)
      dsimp at h2; linarith
    · cases heq

/-- `HyperbolicRegion` is not rigid. -/
theorem hyperbolicRegion_not_rigid : ¬RigidSpace HyperbolicRegion := by
  intro _
  have hrig : RigidSpace ((ℝ × Set.Ico (0 : ℝ) 1) ⊕ (ℝ × Set.Ico (0 : ℝ) 1)) :=
    (Homeomorph.rigidSpace_iff hyperbolicRegionHomeoTwoHalfPlanes).1 inferInstance
  let e := Homeomorph.sumComm (ℝ × Set.Ico (0 : ℝ) 1) (ℝ × Set.Ico (0 : ℝ) 1)
  have h1 := congrArg (fun f : ((ℝ × Set.Ico (0 : ℝ) 1) ⊕ _) ≃ₜ _ ↦
    f (Sum.inl (0, ⟨0, le_rfl, zero_lt_one⟩))) (RigidSpace.out e)
  simp [e] at h1

/-- `HyperbolicRegion` is not nowhere locally compact. -/
theorem hyperbolicRegion_not_nowhereLocallyCompact :
    ¬NowhereLocallyCompactSpace HyperbolicRegion := fun _ ↦
  (locallyCompact_nowhereLocallyCompact_isEmpty (X := HyperbolicRegion)).false
    (Classical.arbitrary HyperbolicRegion)

/-! #### 4.4: `rational-tangent-disc` -/

/-- General covering-dimension bound for a metrizable space decomposing into an open set `H` of
covering dimension `≤ n` and a closed discrete complement `Hᶜ`. -/
private theorem coveringDimLe_of_open_and_closed_discrete {X : Type*} [TopologicalSpace X]
    [MetrizableSpace X] {H : Set X} (hHo : IsOpen H) (hAc : DiscreteTopology (Hᶜ : Set X))
    {n : ℕ} (hH : CoveringDimLe H n) : CoveringDimLe X (n + 1) := by
  classical
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  intro m U hUo hUcov
  -- For each `x ∈ Hᶜ`, pick an index `idx x` with `x ∈ U (idx x)` and a small radius `rad x`
  -- so the balls around distinct points of `Hᶜ` are pairwise disjoint.
  have hpick : ∀ x : (Hᶜ : Set X), ∃ (i : Fin m) (r : ℝ),
      0 < r ∧ Metric.ball x.val r ⊆ U i ∧ Metric.ball x.val (2 * r) ∩ Hᶜ ⊆ {x.val} := by
    intro x
    have hxU : x.val ∈ ⋃ i, U i := hUcov ▸ trivial
    obtain ⟨i, hi⟩ := mem_iUnion.1 hxU
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 ((hUo i).mem_nhds hi)
    have hsing : IsOpen ({x} : Set (Hᶜ : Set X)) := isOpen_discrete _
    rw [isOpen_induced_iff] at hsing
    obtain ⟨W, hWo, hWsing⟩ := hsing
    have hxW : x.val ∈ W := by
      have : x ∈ Subtype.val ⁻¹' W := hWsing.symm ▸ rfl; exact this
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.1 (hWo.mem_nhds hxW)
    let r := min r₁ (r₂ / 2)
    have hr : 0 < r := lt_min hr₁ (half_pos hr₂)
    refine ⟨i, r, hr, (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁, ?_⟩
    rintro y ⟨hyb, hyHc⟩
    have hyW : y ∈ W := hball₂ (Metric.ball_subset_ball (by
      have : r ≤ r₂ / 2 := min_le_right _ _; linarith) hyb)
    have hy_mem : (⟨y, hyHc⟩ : (Hᶜ : Set X)) ∈ Subtype.val ⁻¹' W := hyW
    rw [hWsing] at hy_mem
    exact congrArg Subtype.val hy_mem
  choose idx rad hrad hballU hballDisj using hpick
  -- Balls around distinct points of `Hᶜ` are pairwise disjoint
  have hballs_disj : ∀ x₁ x₂ : (Hᶜ : Set X), x₁ ≠ x₂ →
      Disjoint (Metric.ball x₁.val (rad x₁)) (Metric.ball x₂.val (rad x₂)) := by
    intro x₁ x₂ hne
    refine Set.disjoint_left.2 fun y hy1 hy2 ↦ ?_
    rw [Metric.mem_ball] at hy1 hy2
    rcases le_total (rad x₁) (rad x₂) with hle | hle
    · have hd : dist x₁.val x₂.val < 2 * rad x₂ := by
        calc dist x₁.val x₂.val ≤ dist x₁.val y + dist y x₂.val := dist_triangle _ _ _
          _ = dist y x₁.val + dist y x₂.val := by rw [dist_comm x₁.val y]
          _ < rad x₁ + rad x₂ := add_lt_add hy1 hy2
          _ ≤ 2 * rad x₂ := by linarith
      have hx1eq : x₁.val = x₂.val := hballDisj x₂ ⟨Metric.mem_ball.2 hd, x₁.property⟩
      exact hne (Subtype.ext hx1eq)
    · have hd : dist x₂.val x₁.val < 2 * rad x₁ := by
        calc dist x₂.val x₁.val ≤ dist x₂.val y + dist y x₁.val := dist_triangle _ _ _
          _ = dist y x₂.val + dist y x₁.val := by rw [dist_comm x₂.val y]
          _ < rad x₂ + rad x₁ := add_lt_add hy2 hy1
          _ ≤ 2 * rad x₁ := by linarith
      have hx2eq : x₂.val = x₁.val := hballDisj x₁ ⟨Metric.mem_ball.2 hd, x₂.property⟩
      exact hne (Subtype.ext hx2eq.symm)
  let W : Fin m → Set X := fun i ↦ ⋃ (x : (Hᶜ : Set X)) (_ : idx x = i), Metric.ball x.val (rad x)
  have hWo : ∀ i, IsOpen (W i) := fun i ↦
    isOpen_iUnion fun x ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hWU : ∀ i, W i ⊆ U i := fun i y hy ↦ by
    obtain ⟨x, rfl, hyb⟩ := mem_iUnion₂.1 hy
    exact hballU x hyb
  have hW_disj : Pairwise (Disjoint on W) := fun i₁ i₂ hne ↦
    Set.disjoint_left.2 fun y hy1 hy2 ↦ by
      obtain ⟨x₁, h1, hyb1⟩ := mem_iUnion₂.1 hy1
      obtain ⟨x₂, h2, hyb2⟩ := mem_iUnion₂.1 hy2
      have hxne : x₁ ≠ x₂ := fun heq ↦ hne (h1.symm.trans (heq ▸ h2))
      exact Set.disjoint_left.1 (hballs_disj x₁ x₂ hxne) hyb1 hyb2
  -- Shrink `(U i ∩ H)` on `H` with order `≤ n + 1`
  let UH : Fin m → Set H := fun i ↦ Subtype.val ⁻¹' U i
  have hUHo : ∀ i, IsOpen (UH i) := fun i ↦ (hUo i).preimage continuous_subtype_val
  have hUHcov : (⋃ i, UH i) = univ := by
    ext x
    simp only [mem_iUnion, UH, mem_preimage, mem_univ, iff_true]
    exact mem_iUnion.1 (hUcov ▸ mem_univ x.val)
  obtain ⟨VH, hVHo, hVHU, hVHcov, hVHord⟩ := hH m UH hUHo hUHcov
  let V : Fin m → Set X := fun i ↦ (Subtype.val '' VH i) ∪ W i
  refine ⟨V, fun i ↦ (hHo.isOpenMap_subtype_val _ (hVHo i)).union (hWo i), fun i y hy ↦ ?_, ?_, ?_⟩
  · rcases hy with ⟨z, hz, rfl⟩ | hyW
    · exact hVHU i hz
    · exact hWU i hyW
  · ext x
    simp only [mem_iUnion, V, mem_union, mem_univ, iff_true]
    by_cases hxH : x ∈ H
    · have hxV : (⟨x, hxH⟩ : H) ∈ ⋃ i, VH i := hVHcov ▸ trivial
      obtain ⟨i, hi⟩ := mem_iUnion.1 hxV
      exact ⟨i, Or.inl ⟨⟨x, hxH⟩, hi, rfl⟩⟩
    · refine ⟨idx ⟨x, hxH⟩, Or.inr (mem_iUnion₂.2 ⟨⟨x, hxH⟩, rfl,
        Metric.mem_ball_self (hrad ⟨x, hxH⟩)⟩)⟩
  · intro x
    have hsplit : {i : Fin m | x ∈ V i} =
        {i : Fin m | x ∈ Subtype.val '' VH i} ∪ {i : Fin m | x ∈ W i} := by
      ext i; simp [V]
    rw [hsplit]
    have hcardW : {i : Fin m | x ∈ W i}.ncard ≤ 1 := by
      have hsub : {i : Fin m | x ∈ W i}.Subsingleton := fun i₁ hi₁ i₂ hi₂ ↦ by
        by_contra hne
        exact Set.disjoint_left.1 (hW_disj hne) hi₁ hi₂
      rcases hsub.eq_empty_or_singleton with h0 | ⟨i₀, hi₀⟩
      · rw [h0, ncard_empty]; omega
      · rw [hi₀, ncard_singleton]
    have hcardH : {i : Fin m | x ∈ Subtype.val '' VH i}.ncard ≤ n + 1 := by
      by_cases hxH : x ∈ H
      · have heq : {i : Fin m | x ∈ Subtype.val '' VH i} =
            {i : Fin m | (⟨x, hxH⟩ : H) ∈ VH i} := by
          ext i
          simp only [mem_ofPred_eq, mem_image]
          refine ⟨fun ⟨z, hz, hzx⟩ ↦ ?_, fun h ↦ ⟨⟨x, hxH⟩, h, rfl⟩⟩
          have hz_eq : z = ⟨x, hxH⟩ := Subtype.ext hzx
          exact hz_eq ▸ hz
        rw [heq]
        exact hVHord ⟨x, hxH⟩
      · have heq : {i : Fin m | x ∈ Subtype.val '' VH i} = ∅ := by
          ext i
          simp only [mem_ofPred_eq, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
          rintro z _ rfl; exact hxH z.property
        rw [heq, ncard_empty]
        exact Nat.zero_le _
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add hcardH hcardW)

/-- `RationalTangentDisc` is finite-dimensional (`CoveringDimLe RationalTangentDisc 16`). -/
theorem rationalTangentDisc_finiteDimensional : FiniteDimensionalSpace RationalTangentDisc := by
  have hupper_open : IsOpen RationalTangentDisc.upper :=
    isClosed_singleton.isOpen_compl.preimage
      (continuous_snd.comp (Niemytzki.continuous_toPlane.comp RationalTangentDisc.continuous_val))
  have hcompl_eq : RationalTangentDisc.upperᶜ = RationalTangentDisc.axisPart := by
    ext p
    simp [RationalTangentDisc.upper, RationalTangentDisc.axisPart]
  have hdisc_compl : DiscreteTopology (RationalTangentDisc.upperᶜ : Set RationalTangentDisc) := by
    rw [hcompl_eq]
    exact inferInstance
  -- `RationalTangentDisc.upper ≃ₜ {q : ℝ × ℝ // 0 < q.2} ≃ₜ ℝ × ℝ`
  let eHalfPlane : {q : ℝ × ℝ // 0 < q.2} ≃ₜ (ℝ × ℝ) :=
    { toFun := fun q ↦ (q.val.1, Real.log q.val.2)
      invFun := fun p ↦ ⟨(p.1, Real.exp p.2), Real.exp_pos p.2⟩
      left_inv := fun q ↦ Subtype.ext (Prod.ext rfl (Real.exp_log q.property))
      right_inv := fun p ↦ Prod.ext rfl (Real.log_exp p.2)
      continuous_toFun :=
        (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).log fun q ↦ q.property.ne')
      continuous_invFun :=
        (continuous_fst.prodMk (Real.continuous_exp.comp continuous_snd)).subtype_mk _ }
  obtain ⟨n, hn⟩ := plane_finiteDimensional.out
  have hupper_dim : CoveringDimLe RationalTangentDisc.upper n :=
    Homeomorph.coveringDimLe_of_homeomorph
      (RationalTangentDisc.upperHomeomorph.trans eHalfPlane).symm hn
  exact ⟨n + 1, coveringDimLe_of_open_and_closed_discrete hupper_open hdisc_compl hupper_dim⟩

/-- `RationalTangentDisc` has no isolated points. -/
theorem rationalTangentDisc_not_hasIsolatedPoint : ¬HasIsolatedPoint RationalTangentDisc := by
  intro _
  have hconn : PreconnectedSpace RationalTangentDisc := inferInstance
  have hsub : Subsingleton RationalTangentDisc := connected_t1_hasIsolatedPoint_subsingleton
  have h01 : RationalTangentDisc.ofRat 0 = RationalTangentDisc.ofRat 1 := Subsingleton.elim _ _
  have h1 := congrArg (fun x : RationalTangentDisc ↦ x.val.toPlane.1) h01
  norm_num [RationalTangentDisc.ofRat, RationalTangentDisc.val] at h1

/-- `RationalTangentDisc` is not nowhere locally compact (its open upper half-plane is locally
compact). -/
theorem rationalTangentDisc_not_nowhereLocallyCompact :
    ¬NowhereLocallyCompactSpace RationalTangentDisc := by
  intro _
  let K : Set RationalTangentDisc :=
    RationalTangentDisc.ofHalfPlane ''
      ((Icc (0 : ℝ) 1 ×ˢ Icc (1 : ℝ) 2).preimage Subtype.val)
  let emb : (Icc (0 : ℝ) 1 ×ˢ Icc (1 : ℝ) 2 : Set (ℝ × ℝ)) → RationalTangentDisc :=
    fun p ↦ RationalTangentDisc.ofHalfPlane ⟨p.val, by linarith [p.property.2.1]⟩
  have hemb_cont : Continuous emb :=
    RationalTangentDisc.continuous_ofHalfPlane.comp (continuous_subtype_val.subtype_mk _)
  have hKcmp : IsCompact (range emb) := by
    have _ : CompactSpace (Icc (0 : ℝ) 1 ×ˢ Icc (1 : ℝ) 2 : Set (ℝ × ℝ)) :=
      isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
    exact isCompact_range hemb_cont
  have hOpen_in : IsOpen (RationalTangentDisc.ofHalfPlane ''
      {q : {q : ℝ × ℝ // 0 < q.2} | q.val ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (1 : ℝ) 2}) := by
    have hupper_open : IsOpen RationalTangentDisc.upper :=
      isClosed_singleton.isOpen_compl.preimage
        (continuous_snd.comp (Niemytzki.continuous_toPlane.comp RationalTangentDisc.continuous_val))
    have hpre_o : IsOpen (RationalTangentDisc.upperHomeomorph ⁻¹'
        {q : {q : ℝ × ℝ // 0 < q.2} | q.val ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (1 : ℝ) 2}) :=
      ((isOpen_Ioo.prod isOpen_Ioo).preimage continuous_subtype_val).preimage
        RationalTangentDisc.upperHomeomorph.continuous
    have himg : Subtype.val '' (RationalTangentDisc.upperHomeomorph ⁻¹'
        {q : {q : ℝ × ℝ // 0 < q.2} | q.val ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (1 : ℝ) 2}) =
        RationalTangentDisc.ofHalfPlane ''
        {q : {q : ℝ × ℝ // 0 < q.2} | q.val ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (1 : ℝ) 2} := by
      ext p
      simp only [mem_image, mem_preimage, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨x, hx⟩, hxmem, rfl⟩
        refine ⟨RationalTangentDisc.upperHomeomorph ⟨x, hx⟩, hxmem, ?_⟩
        exact congrArg Subtype.val (RationalTangentDisc.upperHomeomorph.symm_apply_apply ⟨x, hx⟩)
      · rintro ⟨q, hqmem, rfl⟩
        refine ⟨⟨RationalTangentDisc.ofHalfPlane q, RationalTangentDisc.ofHalfPlane_mem_upper q⟩,
          ?_, rfl⟩
        have heq : RationalTangentDisc.upperHomeomorph
            ⟨RationalTangentDisc.ofHalfPlane q, RationalTangentDisc.ofHalfPlane_mem_upper q⟩ = q :=
          RationalTangentDisc.upperHomeomorph.apply_symm_apply q
        rwa [heq]
    rw [← himg]
    exact hupper_open.isOpenMap_subtype_val _ hpre_o
  have hsub : RationalTangentDisc.ofHalfPlane ''
      {q : {q : ℝ × ℝ // 0 < q.2} | q.val ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (1 : ℝ) 2} ⊆ range emb := by
    rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    exact ⟨⟨q.val, ⟨hq1.1.le, hq1.2.le⟩, ⟨hq2.1.le, hq2.2.le⟩⟩, rfl⟩
  have hmem : RationalTangentDisc.ofHalfPlane ⟨(1 / 2, 3 / 2), by norm_num⟩ ∈
      interior (range emb) :=
    interior_maximal hsub hOpen_in ⟨⟨(1 / 2, 3 / 2), by norm_num⟩,
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, rfl⟩
  rw [NowhereLocallyCompactSpace.out (range emb) hKcmp] at hmem
  exact hmem

/-! #### 4.5: `closure-fourteen-set-example` -/

/-- `ClosureComplementSubsets.ClosureSpace` embeds into `ℝ`. -/
theorem closureFourteenSet_embeddableInRealLine :
    EmbeddableInRealLine ClosureComplementSubsets.ClosureSpace :=
  ⟨Subtype.val, Topology.IsEmbedding.subtypeVal⟩

/-- `ClosureComplementSubsets.ClosureSpace` is linearly orderable. -/
theorem closureFourteenSet_linearlyOrderable :
    ∃ o : LinearOrder ClosureComplementSubsets.ClosureSpace,
      @OrderTopology ClosureComplementSubsets.ClosureSpace _ o.toPreorder := by
  have _ : CompactSpace ClosureComplementSubsets.ClosureSpace :=
    ClosureComplementSubsets.compact_closure
  have _ : EmbeddableInRealLine ClosureComplementSubsets.ClosureSpace :=
    closureFourteenSet_embeddableInRealLine
  exact compact_embeddableInRealLine_linearlyOrderable

/-- `ClosureComplementSubsets.ClosureSpace` has an isolated point (namely `9 / 2`). -/
theorem closureFourteenSet_hasIsolatedPoint :
    HasIsolatedPoint ClosureComplementSubsets.ClosureSpace := by
  have hmem : (9 / 2 : ℝ) ∈ closure ClosureComplementSubsets.original := by
    rw [ClosureComplementSubsets.closure_original]
    exact Or.inl (Or.inl (Or.inr rfl))
  refine ⟨⟨9 / 2, hmem⟩, ?_⟩
  rw [isOpen_induced_iff]
  refine ⟨Ioo (4 : ℝ) 5, isOpen_Ioo, ?_⟩
  ext ⟨x, hx⟩
  simp only [mem_preimage, mem_Ioo, mem_singleton_iff, Subtype.mk.injEq]
  constructor
  · rintro ⟨h4, h5⟩
    rw [ClosureComplementSubsets.closure_original] at hx
    rcases hx with (((hx | ⟨n, rfl⟩) | hx) | hx) | (hx | hx)
    · have : x = 0 := hx; linarith
    · have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := ReciprocalSubsets.reciprocal_le_one n
      linarith
    · exact hx
    · linarith [hx.1]
    · linarith [hx.2]
    · linarith [hx.1]
  · rintro rfl; constructor <;> norm_num

/-- `ClosureComplementSubsets.ClosureSpace` is not punctiform (contains `[5, 6]`). -/
theorem closureFourteenSet_not_punctiform :
    ¬PunctiformSpace ClosureComplementSubsets.ClosureSpace := by
  intro _
  have hsub := PunctiformSpace.out (range ClosureComplementSubsets.closureInterval)
    (isCompact_range ClosureComplementSubsets.continuous_closureInterval)
    (isPreconnected_range ClosureComplementSubsets.continuous_closureInterval)
  have h01 := hsub ⟨0, rfl⟩ ⟨1, rfl⟩
  have := congrArg Subtype.val h01
  norm_num [ClosureComplementSubsets.closureInterval] at this

/-- `ClosureComplementSubsets.ClosureSpace` is not countable dense homogeneous. -/
theorem closureFourteenSet_not_countableDenseHomogeneous :
    ¬CountableDenseHomogeneousSpace ClosureComplementSubsets.ClosureSpace := by
  intro _
  have _ : CompactSpace ClosureComplementSubsets.ClosureSpace :=
    ClosureComplementSubsets.compact_closure
  have _ : EmbeddableInRealLine ClosureComplementSubsets.ClosureSpace :=
    closureFourteenSet_embeddableInRealLine
  have _ : TotallyDisconnectedSpace ClosureComplementSubsets.ClosureSpace :=
    compact_embeddableInRealLine_cdh_totallyDisconnected
  exact closureFourteenSet_not_punctiform totallyDisconnected_punctiform

/-- `ClosureComplementSubsets.ClosureSpace` is not homogeneous. -/
theorem closureFourteenSet_not_homogeneous :
    ¬HomogeneousSpace ClosureComplementSubsets.ClosureSpace := by
  intro _
  have _ : HasIsolatedPoint ClosureComplementSubsets.ClosureSpace :=
    closureFourteenSet_hasIsolatedPoint
  have _ : DiscreteTopology ClosureComplementSubsets.ClosureSpace :=
    homogeneous_hasIsolatedPoint_discrete
  exact closureFourteenSet_not_punctiform totallyDisconnected_punctiform

/-- `ClosureComplementSubsets.ClosureSpace` is not rigid. -/
theorem closureFourteenSet_not_rigid :
    ¬RigidSpace ClosureComplementSubsets.ClosureSpace := by
  have _ : EmbeddableInRealLine ClosureComplementSubsets.ClosureSpace :=
    closureFourteenSet_embeddableInRealLine
  exact embeddableInRealLine_not_punctiform_not_rigid closureFourteenSet_not_punctiform

/-- `ClosureComplementSubsets.ClosureSpace` has covering dimension at most `1`. -/
theorem closureFourteenSet_dimAtMostOne :
    DimAtMostOneSpace ClosureComplementSubsets.ClosureSpace := by
  have _ : CompactSpace ClosureComplementSubsets.ClosureSpace :=
    ClosureComplementSubsets.compact_closure
  have _ : EmbeddableInRealLine ClosureComplementSubsets.ClosureSpace :=
    closureFourteenSet_embeddableInRealLine
  have _ : HasCountableDispersionSet ClosureComplementSubsets.ClosureSpace :=
    embeddableInRealLine_hasCountableDispersionSet
  exact sigmaCompact_regular_t1_hasCountableDispersionSet_dimAtMostOne

end BaseSpaces

end TopologyByExample.PolishSpaces
