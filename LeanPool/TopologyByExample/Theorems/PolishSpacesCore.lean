/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.CountableDenseLinearOrder
public import LeanPool.TopologyByExample.Theorems.PolishSpacesProperties
public import LeanPool.TopologyByExample.Theorems.CompactBiconnectedObstructions
public import LeanPool.TopologyByExample.Theorems.CompleteLocallyConnected
public import LeanPool.TopologyByExample.Theorems.Connectedness
public import LeanPool.TopologyByExample.Theorems.CountableDispersionSet
public import LeanPool.TopologyByExample.Theorems.Disconnectedness

/-!
# Core ZFC obstruction theorems for Polish spaces

This file proves the core ZFC implication theorems among the thirty-one properties of the
Polish spaces study:

* Empty-space and subsingleton helpers.
* Homotopy, fixed-point property, and connectedness bridges:
  `contractible_pathPreconnected`, `fixedPointProperty_preconnected`,
  `totallyDisconnected_punctiform`, `punctiform_totallyPathDisconnected`,
  `biconnected_t2_punctiform`, `compact_t2_punctiform_totallyDisconnected`,
  `totallyDisconnected_hasCountableDispersionSet`,
  `hasDispersionPoint_hasCountableDispersionSet`,
  `locallyConnected_completelyMetrizable_totallyPathDisconnected_discrete`.
* Compactness, Baire category, scatteredness, and isolated points:
  `hasIsolatedPoint_not_nowhereLocallyCompact`,
  `locallyCompact_nowhereLocallyCompact_isEmpty`,
  `sigmaCompact_t2_baire_nowhereLocallyCompact_isEmpty`,
  `sigmaCompact_t2_normal_biconnected_subsingleton`,
  `scattered_secondCountable_countable`,
  `scattered_secondCountable_sigmaCompact`,
  `completelyMetrizable_countable_scattered`.
* Homogeneity, bihomogeneity, CDH, group structure, and rigidity:
  `admitsTopologicalGroupStructure_nonempty`,
  `admitsTopologicalGroupStructure_bihomogeneous`,
  `bihomogeneous_homogeneous`,
  `homogeneous_hasIsolatedPoint_discrete`,
  `homogeneous_scattered_discrete`,
  `homogeneous_sigmaCompact_t2_baire_locallyCompact`,
  `homogeneous_t2_not_locallyCompact_nowhereLocallyCompact`,
  `homogeneous_hasDispersionPoint_t1_subsingleton`,
  `homogeneous_rigid_subsingleton`,
  `countableDenseHomogeneous_rigid_t1_separable_subsingleton`,
  `admitsTopologicalGroupStructure_fixedPointProperty_subsingleton`,
  `scattered_t1_rigid_subsingleton`,
  `scattered_secondCountable_cdh_discrete`.
* Order and dimension bridges:
  `dimAtMostOne_finiteDimensional`,
  `zeroDimensional_countableDimensional`,
  `zeroDimensional_lindelof_coveringDimLe_zero`,
  `zeroDimensional_lindelof_dimAtMostOne`,
  `zeroDimensional_lindelof_weaklyInfiniteDimensional`,
  `embeddableInRealLine_hasCountableDispersionSet`,
  `embeddableInRealLine_punctiform_zeroDimensional`,
  `embeddableInRealLine_not_punctiform_not_rigid`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Function

namespace TopologyByExample.PolishSpaces

universe u

variable {X : Type u} [TopologicalSpace X]

/-! ### Private helper: isolated points in scattered spaces -/

/-- Every nonempty subset of a scattered space has a point isolated in that subset. -/
private theorem exists_isolated_in_of_scattered [ScatteredSpace X] {S : Set X} (hS : S.Nonempty) :
    ∃ x ∈ S, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ∩ S ⊆ {x} := by
  have hnot : ¬Preperfect S := fun hp ↦ hS.ne_empty (ScatteredSpace.eq_empty_of_preperfect S hp)
  unfold Preperfect at hnot
  push Not at hnot
  obtain ⟨x, hxS, hxnot⟩ := hnot
  rw [accPt_iff_nhds] at hxnot
  push Not at hxnot
  obtain ⟨V, hVnhds, hVsub⟩ := hxnot
  obtain ⟨U, hUV, hUo, hxU⟩ := mem_nhds_iff.1 hVnhds
  refine ⟨x, hxS, U, hUo, hxU, fun y ⟨hyU, hyS⟩ ↦ hVsub y ⟨hUV hyU, hyS⟩⟩

/-- Swapping two distinct isolated points of a T₁ space defines a nontrivial autohomeomorphism. -/
private theorem not_rigid_of_two_open_singletons [T1Space X] {a b : X} (hab : a ≠ b)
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
  have hrid := RigidSpace.out swap
  have hfix : swap a = a := by rw [hrid]; rfl
  exact hab (by simpa [swap] using hfix.symm)

/-! ### Empty-space and subsingleton helpers -/

/-- Every empty space is punctiform. -/
theorem punctiform_of_isEmpty [IsEmpty X] : PunctiformSpace X :=
  ⟨fun _ _ _ x _ ↦ isEmptyElim x⟩

/-- Every empty space is nowhere locally compact. -/
theorem nowhereLocallyCompact_of_isEmpty [IsEmpty X] : NowhereLocallyCompactSpace X :=
  ⟨fun K _ ↦ eq_empty_of_isEmpty (interior K)⟩

/-- Every empty space is homogeneous. -/
theorem homogeneous_of_isEmpty [IsEmpty X] : HomogeneousSpace X :=
  ⟨fun x ↦ isEmptyElim x⟩

/-- Every empty space is bihomogeneous. -/
theorem bihomogeneous_of_isEmpty [IsEmpty X] : BihomogeneousSpace X :=
  ⟨fun x ↦ isEmptyElim x⟩

/-- Every empty space is countable dense homogeneous. -/
theorem countableDenseHomogeneous_of_isEmpty [IsEmpty X] : CountableDenseHomogeneousSpace X :=
  ⟨fun D₁ D₂ _ _ _ _ ↦ ⟨Homeomorph.refl X, by
    simp [eq_empty_of_isEmpty D₁, eq_empty_of_isEmpty D₂]⟩⟩

/-- Every empty space is rigid. -/
theorem rigid_of_isEmpty [IsEmpty X] : RigidSpace X :=
  ⟨fun h ↦ by ext x; exact isEmptyElim x⟩

/-- Every empty space embeds into `ℝ`. -/
theorem embeddableInRealLine_of_isEmpty [IsEmpty X] : EmbeddableInRealLine X :=
  ⟨isEmptyElim, { toIsInducing := ⟨Subsingleton.elim _ _⟩, injective := fun x ↦ isEmptyElim x }⟩

/-- Every empty space has covering dimension at most `n`. -/
theorem coveringDimLe_of_isEmpty [IsEmpty X] (n : ℕ) : CoveringDimLe X n :=
  fun _ U hUo hUcov ↦ ⟨U, hUo, fun _ ↦ Subset.rfl, hUcov, fun x ↦ isEmptyElim x⟩

/-- Every empty space has dimension at most one. -/
theorem dimAtMostOne_of_isEmpty [IsEmpty X] : DimAtMostOneSpace X :=
  ⟨coveringDimLe_of_isEmpty 1⟩

/-- Every empty space is finite-dimensional. -/
theorem finiteDimensional_of_isEmpty [IsEmpty X] : FiniteDimensionalSpace X :=
  ⟨0, coveringDimLe_of_isEmpty 0⟩

/-- Every empty space is countable-dimensional. -/
theorem countableDimensional_of_isEmpty [IsEmpty X] : CountableDimensionalSpace X :=
  ⟨fun _ ↦ univ, iUnion_const univ, fun _ ↦ inferInstance⟩

/-- Every empty space is weakly infinite-dimensional. -/
theorem weaklyInfiniteDimensional_of_isEmpty [IsEmpty X] : WeaklyInfiniteDimensionalSpace X := by
  refine ⟨fun _ _ _ ↦ ⟨fun _ ↦ ∅, fun _ ↦ ?_, iInter_const ∅⟩⟩
  refine ⟨isClosed_empty, ∅, ∅, isOpen_empty, isOpen_empty, disjoint_empty _,
    fun x _ ↦ isEmptyElim x, fun x _ ↦ isEmptyElim x, ?_⟩
  ext x
  exact isEmptyElim x

/-- Every subsingleton space is punctiform. -/
theorem punctiform_of_subsingleton [Subsingleton X] : PunctiformSpace X :=
  ⟨fun _ _ _ ↦ subsingleton_of_subsingleton⟩

/-- Every subsingleton space is homogeneous. -/
theorem homogeneous_of_subsingleton [Subsingleton X] : HomogeneousSpace X :=
  ⟨fun x y ↦ ⟨Homeomorph.refl X, Subsingleton.elim x y⟩⟩

/-- Every subsingleton space is bihomogeneous. -/
theorem bihomogeneous_of_subsingleton [Subsingleton X] : BihomogeneousSpace X :=
  ⟨fun x y ↦ ⟨Homeomorph.refl X, Subsingleton.elim x y, Subsingleton.elim y x⟩⟩

/-- Every subsingleton space is rigid. -/
theorem rigid_of_subsingleton [Subsingleton X] : RigidSpace X :=
  ⟨fun h ↦ by ext x; exact Subsingleton.elim _ _⟩

/-- Every subsingleton space is countable dense homogeneous. -/
theorem countableDenseHomogeneous_of_subsingleton [Subsingleton X] :
    CountableDenseHomogeneousSpace X := by
  refine ⟨fun D₁ D₂ _ hD₁ _ hD₂ ↦ ⟨Homeomorph.refl X, ?_⟩⟩
  ext x
  simp only [mem_image, Homeomorph.refl_apply, id_eq, exists_eq_right]
  have h1 : x ∈ D₁ := by
    obtain ⟨y, hy⟩ := hD₁.nonempty_iff.2 ⟨x⟩
    rwa [Subsingleton.elim x y]
  have h2 : x ∈ D₂ := by
    obtain ⟨y, hy⟩ := hD₂.nonempty_iff.2 ⟨x⟩
    rwa [Subsingleton.elim x y]
  exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩

/-- Every subsingleton space embeds into `ℝ`. -/
theorem embeddableInRealLine_of_subsingleton [Subsingleton X] : EmbeddableInRealLine X :=
  ⟨fun _ ↦ 0,
    { toIsInducing := ⟨Subsingleton.elim _ _⟩
      injective := fun _ _ _ ↦ Subsingleton.elim _ _ }⟩

/-- Every subsingleton space has covering dimension at most `n`. -/
theorem coveringDimLe_of_subsingleton [Subsingleton X] (n : ℕ) : CoveringDimLe X n := by
  classical
  intro m U hUo hUcov
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    have hx : x₀ ∈ ⋃ i, U i := by rw [hUcov]; trivial
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 hx
    refine ⟨fun i ↦ if i = i₀ then univ else ∅, fun i ↦ ?_, ?_, ?_, ?_⟩
    · by_cases hi : i = i₀ <;> simp [hi]
    · intro i x hx'
      by_cases hi : i = i₀
      · subst hi
        rwa [Subsingleton.elim x x₀]
      · simp [hi] at hx'
    · ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      exact ⟨i₀, by simp⟩
    · intro x
      have heq : {i : Fin m | x ∈ (if i = i₀ then (univ : Set X) else ∅)} = {i₀} := by
        ext i
        by_cases h : i = i₀ <;> simp [h]
      rw [heq, ncard_singleton]
      exact Nat.le_add_left 1 n
  · have : IsEmpty X := not_nonempty_iff.1 hne
    exact coveringDimLe_of_isEmpty n m U hUo hUcov

/-- Every subsingleton space has dimension at most one. -/
theorem dimAtMostOne_of_subsingleton [Subsingleton X] : DimAtMostOneSpace X :=
  ⟨coveringDimLe_of_subsingleton 1⟩

/-- Every subsingleton space is finite-dimensional. -/
theorem finiteDimensional_of_subsingleton [Subsingleton X] : FiniteDimensionalSpace X :=
  ⟨0, coveringDimLe_of_subsingleton 0⟩

/-- Every subsingleton space is countable-dimensional. -/
theorem countableDimensional_of_subsingleton [Subsingleton X] : CountableDimensionalSpace X :=
  ⟨fun _ ↦ univ, iUnion_const univ, fun _ ↦ inferInstance⟩

/-- Every subsingleton space is weakly infinite-dimensional. -/
theorem weaklyInfiniteDimensional_of_subsingleton [Subsingleton X] :
    WeaklyInfiniteDimensionalSpace X := by
  refine ⟨fun A B hAB ↦ ⟨fun _ ↦ ∅, fun n ↦ ?_, iInter_const ∅⟩⟩
  by_cases hA : (A n).Nonempty
  · obtain ⟨a, ha⟩ := hA
    have hBe : B n = ∅ := eq_empty_iff_forall_notMem.2 fun b hb ↦
      Set.disjoint_left.1 (hAB n).2.2 ha (Subsingleton.elim a b ▸ hb)
    refine ⟨isClosed_empty, univ, ∅, isOpen_univ, isOpen_empty, disjoint_empty _,
      subset_univ _, hBe ▸ Subset.rfl, by simp⟩
  · have hAe : A n = ∅ := not_nonempty_iff_eq_empty.1 hA
    refine ⟨isClosed_empty, ∅, univ, isOpen_empty, isOpen_univ, empty_disjoint _,
      hAe ▸ Subset.rfl, subset_univ _, by simp⟩

/-- Every unique (one-point) space has the fixed-point property. -/
theorem fixedPointProperty_of_unique [Unique X] : FixedPointProperty X :=
  ⟨fun _ _ ↦ ⟨default, Subsingleton.elim _ _⟩⟩

/-- Every unique (one-point) space admits a topological group structure. -/
theorem admitsTopologicalGroupStructure_of_unique [Unique X] :
    AdmitsTopologicalGroupStructure X := by
  let g : Group X :=
    { mul := fun _ _ ↦ default
      one := default
      inv := fun _ ↦ default
      mul_assoc := fun _ _ _ ↦ rfl
      one_mul := fun a ↦ Subsingleton.elim _ a
      mul_one := fun a ↦ Subsingleton.elim _ a
      inv_mul_cancel := fun _ ↦ rfl }
  refine ⟨g, { continuous_mul := continuous_const, continuous_inv := continuous_const }⟩

/-! ### Homotopy, fixed-point property, and connectedness bridges -/

/-- Every contractible space is nonempty. -/
theorem nonempty_of_contractible [ContractibleSpace X] : Nonempty X := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  exact ⟨e.invFun ()⟩

/-- Every contractible space is path preconnected. -/
theorem contractible_pathPreconnected [ContractibleSpace X] : PathPreconnectedSpace X := by
  have _ : Nonempty X := nonempty_of_contractible
  have _ : PathConnectedSpace X := inferInstance
  exact ⟨fun x y ↦ PathConnectedSpace.joined x y⟩

/-- Every space with the fixed-point property is nonempty. -/
theorem nonempty_of_fixedPointProperty [FixedPointProperty X] : Nonempty X := by
  obtain ⟨x, _⟩ := FixedPointProperty.out (X := X) id continuous_id
  exact ⟨x⟩

/-- Every space with the fixed-point property is connected. -/
theorem fixedPointProperty_preconnected [FixedPointProperty X] : PreconnectedSpace X := by
  refine ⟨fun U V hUo hVo hcov hU hV ↦ ?_⟩
  by_contra hdisj
  rw [not_nonempty_iff_eq_empty] at hdisj
  obtain ⟨u, _, hu⟩ := hU
  obtain ⟨v, _, hv⟩ := hV
  have hdisj' : Disjoint U V := Set.disjoint_iff_inter_eq_empty.2 (by simpa using hdisj)
  classical
  let f : X → X := fun x ↦ if x ∈ U then v else u
  have hf : Continuous f := by
    rw [continuous_def]
    intro W _
    have hUV : U ∪ V = univ := eq_univ_of_univ_subset hcov
    have hUc : Uᶜ = V := by
      ext x
      constructor
      · intro hx
        have : x ∈ U ∪ V := hUV ▸ trivial
        exact this.resolve_left hx
      · intro hx hxU
        exact Set.disjoint_left.1 hdisj' hxU hx
    have hpre : f ⁻¹' W = (if v ∈ W then U else ∅) ∪ (if u ∈ W then V else ∅) := by
      ext x
      by_cases hxU : x ∈ U
      · have hxV : x ∉ V := Set.disjoint_left.1 hdisj' hxU
        simp [f, hxU, hxV]
      · have hxV : x ∈ V := hUc ▸ hxU
        simp [f, hxU, hxV]
    rw [hpre]
    have h1 : IsOpen (if v ∈ W then U else ∅) := by by_cases hvW : v ∈ W <;> simp [hvW, hUo]
    have h2 : IsOpen (if u ∈ W then V else ∅) := by by_cases huW : u ∈ W <;> simp [huW, hVo]
    exact h1.union h2
  obtain ⟨x, hx⟩ := FixedPointProperty.out f hf
  by_cases hxU : x ∈ U
  · have : v = x := by simpa [f, hxU] using hx
    exact Set.disjoint_left.1 hdisj' (this ▸ hxU) hv
  · have hxV : x ∈ V := (hcov trivial).resolve_left hxU
    have : u = x := by simpa [f, hxU] using hx
    exact Set.disjoint_left.1 hdisj' hu (this ▸ hxV)

/-- Every totally disconnected space is punctiform. -/
theorem totallyDisconnected_punctiform [TotallyDisconnectedSpace X] : PunctiformSpace X :=
  ⟨fun K _ hKconn ↦ TotallyDisconnectedSpace.isTotallyDisconnected_univ K (subset_univ K) hKconn⟩

/-- Every punctiform space is totally path-disconnected. -/
theorem punctiform_totallyPathDisconnected [PunctiformSpace X] :
    TotallyPathDisconnectedSpace X := by
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨γ⟩ := hxy
  have hcmp : IsCompact (range γ) := isCompact_range γ.continuous
  have hconn : IsPreconnected (range γ) := isPreconnected_range γ.continuous
  have hsub := PunctiformSpace.out (range γ) hcmp hconn
  have h01 : γ 0 = γ 1 := hsub ⟨0, rfl⟩ ⟨1, rfl⟩
  exact γ.source.symm.trans (h01.trans γ.target)

/-- Every Hausdorff biconnected space is punctiform. -/
theorem biconnected_t2_punctiform [T2Space X] [BiconnectedSpace X] : PunctiformSpace X :=
  ⟨fun K hKcmp hKconn ↦
    isTotallyDisconnected_of_isCompact_of_biconnectedSpace hKcmp K Subset.rfl hKconn⟩

/-- Every compact punctiform space is totally disconnected. -/
theorem compact_t2_punctiform_totallyDisconnected [CompactSpace X] [PunctiformSpace X] :
    TotallyDisconnectedSpace X := by
  refine ⟨fun s _ hs x hx y hy ↦ ?_⟩
  have hcl_conn : IsPreconnected (closure s) := hs.closure
  have hcl_cmp : IsCompact (closure s) := isClosed_closure.isCompact
  exact PunctiformSpace.out (closure s) hcl_cmp hcl_conn (subset_closure hx) (subset_closure hy)

/-- Every totally disconnected space has a countable dispersion set (the empty set). -/
theorem totallyDisconnected_hasCountableDispersionSet [TotallyDisconnectedSpace X] :
    HasCountableDispersionSet X :=
  ⟨∅, countable_empty, by
    simpa [compl_empty] using TotallyDisconnectedSpace.isTotallyDisconnected_univ (α := X)⟩

/-- Every space with a dispersion point has a countable dispersion set. -/
theorem hasDispersionPoint_hasCountableDispersionSet [HasDispersionPoint X] :
    HasCountableDispersionSet X := by
  obtain ⟨p, hp⟩ := HasDispersionPoint.exists_point (X := X)
  exact ⟨{p}, countable_singleton p, hp⟩

/-- Every locally connected, completely metrizable, totally path-disconnected space is discrete. -/
theorem locallyConnected_completelyMetrizable_totallyPathDisconnected_discrete
    [IsCompletelyMetrizableSpace X] [LocallyConnectedSpace X] [TotallyPathDisconnectedSpace X] :
    DiscreteTopology X := by
  have _ : LocallyPathConnectedSpace X :=
    locallyPathConnectedSpace_of_completelyMetrizable_locallyConnected
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  obtain ⟨U, ⟨hUo, hxU, hUpc⟩, _⟩ :=
    (isOpen_isPathConnected_basis x).mem_iff.1 (univ_mem : univ ∈ 𝓝 x)
  have hUeq : U = {x} := by
    ext y
    constructor
    · intro hy
      exact (TotallyPathDisconnectedSpace.eq_of_joined x y
        (hUpc.joinedIn x hxU y hy).joined).symm
    · rintro rfl
      exact hxU
  rwa [← hUeq]

/-! ### Compactness, Baire category, scatteredness, and isolated points -/

/-- A space with an isolated point is not nowhere locally compact. -/
theorem hasIsolatedPoint_not_nowhereLocallyCompact [HasIsolatedPoint X] :
    ¬NowhereLocallyCompactSpace X := by
  intro _
  obtain ⟨x, hx⟩ := HasIsolatedPoint.exists_isOpen_singleton (X := X)
  have hint : x ∈ interior ({x} : Set X) := by
    rw [hx.interior_eq]
    exact rfl
  rw [NowhereLocallyCompactSpace.out {x} isCompact_singleton] at hint
  exact hint

/-- A space that is both locally compact and nowhere locally compact is empty. -/
theorem locallyCompact_nowhereLocallyCompact_isEmpty [LocallyCompactSpace X]
    [NowhereLocallyCompactSpace X] : IsEmpty X := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨K, hKcmp, hKnhds⟩ := exists_compact_mem_nhds x
  exact (nowhereLocallyCompactSpace_iff_no_compact_nhds.1 inferInstance) x ⟨K, hKnhds, hKcmp⟩

/-- A Hausdorff Baire space that is both σ-compact and nowhere locally compact is empty. -/
theorem sigmaCompact_t2_baire_nowhereLocallyCompact_isEmpty [T2Space X] [BaireSpace X]
    [SigmaCompactSpace X] [NowhereLocallyCompactSpace X] : IsEmpty X := by
  refine ⟨fun x ↦ ?_⟩
  have hcl : ∀ n : ℕ, IsClosed (compactCovering X n) :=
    fun n ↦ (isCompact_compactCovering X n).isClosed
  have hdense : Dense (⋂ n : ℕ, (compactCovering X n)ᶜ) :=
    dense_iInter_of_isOpen (fun n ↦ (hcl n).isOpen_compl) (fun n ↦ by
      rw [← interior_eq_empty_iff_dense_compl]
      exact NowhereLocallyCompactSpace.out _ (isCompact_compactCovering X n))
  obtain ⟨y, hy⟩ := hdense.nonempty_iff.2 ⟨x⟩
  have hycov : y ∈ ⋃ n, compactCovering X n := (iUnion_compactCovering X) ▸ trivial
  obtain ⟨n, hn⟩ := mem_iUnion.1 hycov
  exact (mem_iInter.1 hy n) hn

/-- A Hausdorff Baire space that is both σ-compact and nowhere locally compact has at most one
point. -/
theorem sigmaCompact_t2_baire_nowhereLocallyCompact_subsingleton [T2Space X] [BaireSpace X]
    [SigmaCompactSpace X] [NowhereLocallyCompactSpace X] : Subsingleton X := by
  have _ : IsEmpty X := sigmaCompact_t2_baire_nowhereLocallyCompact_isEmpty
  infer_instance

/-- A Hausdorff Baire space that is both σ-compact and nowhere locally compact is not
contractible. -/
theorem sigmaCompact_t2_baire_nowhereLocallyCompact_not_contractible [T2Space X] [BaireSpace X]
    [SigmaCompactSpace X] [NowhereLocallyCompactSpace X] : ¬ContractibleSpace X := fun _ ↦
  (nonempty_of_contractible (X := X)).elim
    sigmaCompact_t2_baire_nowhereLocallyCompact_isEmpty.false

/-- A Hausdorff Baire space that is both σ-compact and nowhere locally compact lacks the
fixed-point property. -/
theorem sigmaCompact_t2_baire_nowhereLocallyCompact_not_fixedPointProperty [T2Space X]
    [BaireSpace X] [SigmaCompactSpace X] [NowhereLocallyCompactSpace X] :
    ¬FixedPointProperty X := fun _ ↦
  (nonempty_of_fixedPointProperty (X := X)).elim
    sigmaCompact_t2_baire_nowhereLocallyCompact_isEmpty.false

/-- A Hausdorff Baire space that is both σ-compact and nowhere locally compact does not admit a
topological group structure. -/
theorem sigmaCompact_t2_baire_nowhereLocallyCompact_not_admitsTopologicalGroupStructure [T2Space X]
    [BaireSpace X] [SigmaCompactSpace X] [NowhereLocallyCompactSpace X] :
    ¬AdmitsTopologicalGroupStructure X := fun h ↦ by
  obtain ⟨g, _⟩ := h.out
  let _ : Group X := g
  exact (sigmaCompact_t2_baire_nowhereLocallyCompact_isEmpty (X := X)).false (1 : X)

/-- A Hausdorff Baire space that is both σ-compact and nowhere locally compact has no dispersion
point. -/
theorem sigmaCompact_t2_baire_nowhereLocallyCompact_not_hasDispersionPoint [T2Space X]
    [BaireSpace X] [SigmaCompactSpace X] [NowhereLocallyCompactSpace X] :
    ¬HasDispersionPoint X := fun h ↦ by
  obtain ⟨p, _⟩ := h.exists_point
  exact sigmaCompact_t2_baire_nowhereLocallyCompact_isEmpty.false p

/-- Every σ-compact normal Hausdorff biconnected space has at most one point. -/
theorem sigmaCompact_t2_normal_biconnected_subsingleton [SigmaCompactSpace X] [T2Space X]
    [NormalSpace X] [BiconnectedSpace X] : Subsingleton X :=
  subsingleton_of_sigmaCompactSpace_of_t2Space_of_normalSpace_of_biconnectedSpace

/-- Every second-countable scattered space is countable. -/
theorem scattered_secondCountable_countable [SecondCountableTopology X] [ScatteredSpace X] :
    Countable X := by
  obtain ⟨B, hBc, -, hBbas⟩ := TopologicalSpace.exists_countable_basis X
  classical
  let V : Set X := ⋃ (U : Set X) (_ : U ∈ B) (_ : U.Countable), U
  have hVc : V.Countable := hBc.biUnion fun _ _ ↦ Set.countable_iUnion fun hUc ↦ hUc
  by_cases hVeq : V = univ
  · exact Set.countable_univ_iff.1 (hVeq ▸ hVc)
  · exfalso
    have hne : Vᶜ.Nonempty := nonempty_compl.2 hVeq
    obtain ⟨x, hxVc, W, hWo, hxW, hWsub⟩ := exists_isolated_in_of_scattered hne
    obtain ⟨U, hUB, hxU, hUW⟩ := hBbas.exists_subset_of_mem_open hxW hWo
    have hUc : U.Countable := by
      have hsub : U ⊆ V ∪ {x} := by
        intro y hy
        by_cases hyV : y ∈ V
        · exact Or.inl hyV
        · exact Or.inr (hWsub ⟨hUW hy, hyV⟩)
      exact (hVc.union (countable_singleton x)).mono hsub
    have hxV : x ∈ V := mem_iUnion.2 ⟨U, mem_iUnion.2 ⟨hUB, mem_iUnion.2 ⟨hUc, hxU⟩⟩⟩
    exact hxVc hxV

/-- Every second-countable scattered space is σ-compact. -/
theorem scattered_secondCountable_sigmaCompact [SecondCountableTopology X] [ScatteredSpace X] :
    SigmaCompactSpace X := by
  have _ : Countable X := scattered_secondCountable_countable
  let g := (exists_surjective_nat (Option X)).choose
  have hg : Surjective g := (exists_surjective_nat (Option X)).choose_spec
  refine ⟨⟨fun n ↦ match g n with | none => ∅ | some x => {x}, fun n ↦ ?_, ?_⟩⟩
  · cases hgn : g n with
    | none => simp [hgn]
    | some y => simp [hgn]
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := hg (some x)
    exact ⟨n, by simp [hn]⟩

/-- Every completely metrizable countable space is scattered. -/
theorem completelyMetrizable_countable_scattered [IsCompletelyMetrizableSpace X] [Countable X] :
    ScatteredSpace X := by
  refine ⟨fun S hSpp ↦ ?_⟩
  by_contra hSne
  obtain ⟨s₀, hs₀⟩ := (nonempty_iff_ne_empty.symm).1 hSne
  have _ : IsCompletelyMetrizableSpace (closure S) :=
    isClosed_closure.isCompletelyMetrizableSpace
  have _ : BaireSpace (closure S) := inferInstance
  have _ : Countable (closure S) := inferInstance
  have hnowhere : ∀ x : closure S, interior ({x} : Set (closure S)) = ∅ := by
    intro x
    by_contra hne
    obtain ⟨y, hy⟩ := (nonempty_iff_ne_empty.symm).1 hne
    have hyx : y = x := interior_subset hy
    subst hyx
    have hopen : IsOpen ({y} : Set (closure S)) :=
      interior_eq_iff_isOpen.1 (Subset.antisymm interior_subset (singleton_subset_iff.2 hy))
    rw [isOpen_induced_iff] at hopen
    obtain ⟨U, hUo, hUeq⟩ := hopen
    have hyU : y.val ∈ U := by
      have : y ∈ Subtype.val ⁻¹' U := hUeq.symm ▸ rfl
      exact this
    obtain ⟨z, hzU, hzS⟩ := mem_closure_iff.1 y.property U hUo hyU
    have hzy : z = y.val := by
      have hzmem : (⟨z, subset_closure hzS⟩ : closure S) ∈ Subtype.val ⁻¹' U := hzU
      rw [hUeq] at hzmem
      exact congrArg Subtype.val hzmem
    have hacc : AccPt z (𝓟 S) := hSpp z hzS
    rw [accPt_iff_nhds] at hacc
    obtain ⟨w, ⟨hwU, hwS⟩, hwz⟩ := hacc U (hUo.mem_nhds hzU)
    have hwmem : (⟨w, subset_closure hwS⟩ : closure S) ∈ Subtype.val ⁻¹' U := hwU
    rw [hUeq] at hwmem
    exact hwz ((congrArg Subtype.val hwmem).trans hzy.symm)
  have hdense : Dense (⋂ x : closure S, ({x} : Set (closure S))ᶜ) :=
    dense_iInter_of_isOpen (fun _ ↦ isClosed_singleton.isOpen_compl) (fun x ↦ by
      rw [← interior_eq_empty_iff_dense_compl]
      exact hnowhere x)
  obtain ⟨y, hy⟩ := hdense.nonempty_iff.2 ⟨⟨s₀, subset_closure hs₀⟩⟩
  exact (mem_iInter.1 hy y) rfl

/-! ### Homogeneity, bihomogeneity, CDH, group structure, and rigidity -/

/-- Every space admitting a topological group structure is nonempty. -/
theorem admitsTopologicalGroupStructure_nonempty [AdmitsTopologicalGroupStructure X] :
    Nonempty X := by
  obtain ⟨g, _⟩ := AdmitsTopologicalGroupStructure.out (X := X)
  let _ : Group X := g
  exact ⟨1⟩

/-- Every space admitting a topological group structure is bihomogeneous (via `a ↦ y * a⁻¹ * x`). -/
theorem admitsTopologicalGroupStructure_bihomogeneous [AdmitsTopologicalGroupStructure X] :
    BihomogeneousSpace X := by
  obtain ⟨g, hg⟩ := AdmitsTopologicalGroupStructure.out (X := X)
  let _ : Group X := g
  have _ : IsTopologicalGroup X := hg
  refine ⟨fun x y ↦ ?_⟩
  let h : X ≃ₜ X :=
    { toFun := fun a ↦ y * a⁻¹ * x
      invFun := fun b ↦ x * b⁻¹ * y
      left_inv := fun a ↦ by simp [mul_assoc]
      right_inv := fun b ↦ by simp [mul_assoc]
      continuous_toFun := (continuous_const.mul continuous_inv).mul continuous_const
      continuous_invFun := (continuous_const.mul continuous_inv).mul continuous_const }
  exact ⟨h, by simp [h, mul_assoc], by simp [h, mul_assoc]⟩

/-- Every bihomogeneous space is homogeneous. -/
theorem bihomogeneous_homogeneous [BihomogeneousSpace X] : HomogeneousSpace X :=
  ⟨fun x y ↦ let ⟨h, hxy, _⟩ := BihomogeneousSpace.out x y; ⟨h, hxy⟩⟩

/-- Every homogeneous space with an isolated point is discrete. -/
theorem homogeneous_hasIsolatedPoint_discrete [HomogeneousSpace X] [HasIsolatedPoint X] :
    DiscreteTopology X := by
  obtain ⟨x₀, hx₀⟩ := HasIsolatedPoint.exists_isOpen_singleton (X := X)
  rw [discreteTopology_iff_isOpen_singleton]
  intro y
  obtain ⟨h, hh⟩ := HomogeneousSpace.out x₀ y
  have himg : h '' {x₀} = {y} := by simp [hh]
  rw [← himg]
  exact h.isOpenMap _ hx₀

/-- Every homogeneous scattered space is discrete. -/
theorem homogeneous_scattered_discrete [HomogeneousSpace X] [ScatteredSpace X] :
    DiscreteTopology X := by
  by_cases hne : Nonempty X
  · obtain ⟨x, _, U, hUo, hxU, hUsub⟩ := exists_isolated_in_of_scattered (univ_nonempty (α := X))
    have hopen : IsOpen ({x} : Set X) := by
      have heq : ({x} : Set X) = U :=
        Subset.antisymm (singleton_subset_iff.2 hxU) (fun y hy ↦ hUsub ⟨hy, trivial⟩)
      rwa [heq]
    have _ : HasIsolatedPoint X := ⟨x, hopen⟩
    exact homogeneous_hasIsolatedPoint_discrete
  · have : IsEmpty X := not_nonempty_iff.1 hne
    infer_instance

/-- Every homogeneous σ-compact Hausdorff Baire space is locally compact. -/
theorem homogeneous_sigmaCompact_t2_baire_locallyCompact [HomogeneousSpace X]
    [SigmaCompactSpace X] [T2Space X] [BaireSpace X] : LocallyCompactSpace X := by
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    have hnot : ¬NowhereLocallyCompactSpace X := fun _ ↦
      (sigmaCompact_t2_baire_nowhereLocallyCompact_isEmpty (X := X)).false x₀
    rw [nowhereLocallyCompactSpace_iff_no_compact_nhds] at hnot
    push Not at hnot
    obtain ⟨x, K, hKnhds, hKcmp⟩ := hnot
    have _ : WeaklyLocallyCompactSpace X := by
      refine ⟨fun y ↦ ?_⟩
      obtain ⟨h, hh⟩ := HomogeneousSpace.out x y
      refine ⟨h '' K, hKcmp.image h.continuous, ?_⟩
      have hmem : h x ∈ interior (h '' K) := by
        rw [← h.image_interior]
        exact ⟨x, mem_interior_iff_mem_nhds.2 hKnhds, rfl⟩
      rw [hh] at hmem
      exact mem_interior_iff_mem_nhds.1 hmem
    exact inferInstance
  · have : IsEmpty X := not_nonempty_iff.1 hne
    infer_instance

/-- A non-locally-compact homogeneous Hausdorff space is nowhere locally compact. -/
theorem homogeneous_t2_not_locallyCompact_nowhereLocallyCompact [HomogeneousSpace X] [T2Space X]
    (hnlc : ¬LocallyCompactSpace X) : NowhereLocallyCompactSpace X := by
  rw [nowhereLocallyCompactSpace_iff_no_compact_nhds]
  rintro x ⟨K, hKnhds, hKcmp⟩
  apply hnlc
  have _ : WeaklyLocallyCompactSpace X := by
    refine ⟨fun y ↦ ?_⟩
    obtain ⟨h, hh⟩ := HomogeneousSpace.out x y
    refine ⟨h '' K, hKcmp.image h.continuous, ?_⟩
    have hmem : h x ∈ interior (h '' K) := by
      rw [← h.image_interior]
      exact ⟨x, mem_interior_iff_mem_nhds.2 hKnhds, rfl⟩
    rw [hh] at hmem
    exact mem_interior_iff_mem_nhds.1 hmem
  exact inferInstance

/-- Every homogeneous T₁ space with a dispersion point has at most one point. -/
theorem homogeneous_hasDispersionPoint_t1_subsingleton [HomogeneousSpace X] [HasDispersionPoint X]
    [T1Space X] : Subsingleton X := by
  refine ⟨fun p q ↦ ?_⟩
  by_contra hpq
  have _ : PreconnectedSpace X := HasDispersionPoint.toPreconnectedSpace
  obtain ⟨p₀, hp₀⟩ := HasDispersionPoint.exists_point (X := X)
  have hdisp : ∀ r : X, IsTotallyDisconnected ({r}ᶜ : Set X) := by
    intro r
    obtain ⟨h, hh⟩ := HomogeneousSpace.out p₀ r
    have himg : h '' ({p₀}ᶜ : Set X) = ({r}ᶜ : Set X) := by
      ext y
      simp only [mem_image, mem_compl_iff, mem_singleton_iff]
      constructor
      · rintro ⟨x, hxp, rfl⟩ hyr
        exact hxp (h.injective (hyr.trans hh.symm))
      · intro hyr
        exact ⟨h.symm y, fun h' ↦ hyr (by simpa [hh] using congrArg h h'), h.apply_symm_apply y⟩
    rw [← himg]
    intro s hs hsc y₁ hy₁ y₂ hy₂
    have hpre_sub : h.symm '' s ⊆ ({p₀}ᶜ : Set X) := by
      rintro x ⟨y, hy, rfl⟩
      rcases hs hy with ⟨z, hzp, rfl⟩
      simpa using hzp
    have hpre_conn : IsPreconnected (h.symm '' s) :=
      hsc.image h.symm h.symm.continuous.continuousOn
    exact h.symm.injective (hp₀ _ hpre_sub hpre_conn ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩)
  have hex : ∃ r : X, r ≠ p ∧ r ≠ q := by
    by_contra h
    push Not at h
    have hclopen : IsClopen ({p} : Set X) := by
      refine ⟨isClosed_singleton, ?_⟩
      have heq : ({p} : Set X) = ({q} : Set X)ᶜ := by
        ext x
        constructor
        · rintro rfl; exact hpq
        · intro hxq
          by_contra hxp
          exact hxq (h x hxp)
      rw [heq]
      exact isClosed_singleton.isOpen_compl
    rcases isClopen_iff.1 hclopen with h0 | h1
    · exact (singleton_nonempty p).ne_empty h0
    · have : q ∈ ({p} : Set X) := h1 ▸ trivial
      exact hpq this.symm
  obtain ⟨r, hrp, hrq⟩ := hex
  have hnotconn : ¬IsPreconnected ({p}ᶜ : Set X) := fun hconn ↦
    hrq (hdisp p {p}ᶜ Subset.rfl hconn (Ne.symm hpq) hrp).symm
  rw [isPreconnected_iff_subset_of_disjoint_closed] at hnotconn
  push Not at hnotconn
  obtain ⟨A, B, hAc, hBc, hcov, hdisj, hnotA, hnotB⟩ := hnotconn
  have hAne : (({p}ᶜ : Set X) ∩ A).Nonempty := by
    obtain ⟨z, hzp, hzB⟩ := not_subset.1 hnotB
    exact ⟨z, hzp, (hcov hzp).resolve_right hzB⟩
  have hBne : (({p}ᶜ : Set X) ∩ B).Nonempty := by
    obtain ⟨z, hzp, hzA⟩ := not_subset.1 hnotA
    exact ⟨z, hzp, (hcov hzp).resolve_left hzA⟩
  have helper : ∀ (C D : Set X),
      IsClosed C → IsClosed D → ({p}ᶜ : Set X) ⊆ C ∪ D →
      (({p}ᶜ : Set X) ∩ D).Nonempty → ({p}ᶜ : Set X) ∩ (C ∩ D) = ∅ → q ∈ C → False := by
    intro C D hCc hDc hCDcov hDne hCDdisj hqC
    let C₀ : Set X := {p}ᶜ ∩ C
    let D₀ : Set X := {p}ᶜ ∩ D
    have hCD₀_disj : Disjoint C₀ D₀ :=
      Set.disjoint_iff_inter_eq_empty.2 (by
        ext x
        simp only [C₀, D₀, mem_inter_iff, mem_empty_iff_false, iff_false]
        rintro ⟨⟨hxp, hxC⟩, ⟨_, hxD⟩⟩
        have : x ∈ ({p}ᶜ : Set X) ∩ (C ∩ D) := ⟨hxp, hxC, hxD⟩
        rw [hCDdisj] at this
        exact this)
    have hC₀o : IsOpen C₀ := by
      have heq : C₀ = {p}ᶜ \ D := by
        ext x
        constructor
        · rintro ⟨hxp, hxC⟩
          refine ⟨hxp, fun hxD ↦ ?_⟩
          have : x ∈ ({p}ᶜ : Set X) ∩ (C ∩ D) := ⟨hxp, hxC, hxD⟩
          rw [hCDdisj] at this
          exact this
        · rintro ⟨hxp, hxD⟩
          exact ⟨hxp, (hCDcov hxp).resolve_right hxD⟩
      rw [heq]
      exact isClosed_singleton.isOpen_compl.sdiff hDc
    have hD₀o : IsOpen D₀ := by
      have heq : D₀ = {p}ᶜ \ C := by
        ext x
        constructor
        · rintro ⟨hxp, hxD⟩
          refine ⟨hxp, fun hxC ↦ ?_⟩
          have : x ∈ ({p}ᶜ : Set X) ∩ (C ∩ D) := ⟨hxp, hxC, hxD⟩
          rw [hCDdisj] at this
          exact this
        · rintro ⟨hxp, hxC⟩
          exact ⟨hxp, (hCDcov hxp).resolve_left hxC⟩
      rw [heq]
      exact isClosed_singleton.isOpen_compl.sdiff hCc
    have hDp_conn : IsPreconnected (D₀ ∪ {p}) := by
      intro U V hUo hVo hDpUV hDU hDV
      rcases hDpUV (Or.inr rfl) with hpU | hpV
      · by_contra hempty
        rw [not_nonempty_iff_eq_empty] at hempty
        have hcovX : univ ⊆ (U ∪ C₀) ∪ (V ∩ D₀) := by
          intro x _
          by_cases hxp : x = p
          · subst hxp; exact Or.inl (Or.inl hpU)
          · rcases hCDcov hxp with hxC | hxD
            · exact Or.inl (Or.inr ⟨hxp, hxC⟩)
            · have hxD₀ : x ∈ D₀ := ⟨hxp, hxD⟩
              rcases hDpUV (Or.inl hxD₀) with hxU | hxV
              · exact Or.inl (Or.inl hxU)
              · exact Or.inr ⟨hxV, hxD₀⟩
        obtain ⟨d, hdDp, hdV⟩ := hDV
        have hdD₀ : d ∈ D₀ := by
          rcases hdDp with hdD₀ | hdp
          · exact hdD₀
          · exfalso
            have hdpeq : d = p := hdp
            have : p ∈ (D₀ ∪ {p}) ∩ (U ∩ V) := ⟨Or.inr rfl, hpU, hdpeq ▸ hdV⟩
            rw [hempty] at this
            exact this
        obtain ⟨z, _, hz1, hzV, hzD₀⟩ :=
          PreconnectedSpace.isPreconnected_univ (U ∪ C₀) (V ∩ D₀) (hUo.union hC₀o)
            (hVo.inter hD₀o) hcovX ⟨p, trivial, Or.inl hpU⟩ ⟨d, trivial, hdV, hdD₀⟩
        rcases hz1 with hzU | hzC₀
        · have : z ∈ (D₀ ∪ {p}) ∩ (U ∩ V) := ⟨Or.inl hzD₀, hzU, hzV⟩
          rw [hempty] at this
          exact this
        · exact Set.disjoint_left.1 hCD₀_disj hzC₀ hzD₀
      · by_contra hempty
        rw [not_nonempty_iff_eq_empty] at hempty
        have hcovX : univ ⊆ (V ∪ C₀) ∪ (U ∩ D₀) := by
          intro x _
          by_cases hxp : x = p
          · subst hxp; exact Or.inl (Or.inl hpV)
          · rcases hCDcov hxp with hxC | hxD
            · exact Or.inl (Or.inr ⟨hxp, hxC⟩)
            · have hxD₀ : x ∈ D₀ := ⟨hxp, hxD⟩
              rcases hDpUV (Or.inl hxD₀) with hxU | hxV
              · exact Or.inr ⟨hxU, hxD₀⟩
              · exact Or.inl (Or.inl hxV)
        obtain ⟨d, hdDp, hdU⟩ := hDU
        have hdD₀ : d ∈ D₀ := by
          rcases hdDp with hdD₀ | hdp
          · exact hdD₀
          · exfalso
            have hdpeq : d = p := hdp
            have : p ∈ (D₀ ∪ {p}) ∩ (U ∩ V) := ⟨Or.inr rfl, hdpeq ▸ hdU, hpV⟩
            rw [hempty] at this
            exact this
        obtain ⟨z, _, hz1, hzU, hzD₀⟩ :=
          PreconnectedSpace.isPreconnected_univ (V ∪ C₀) (U ∩ D₀) (hVo.union hC₀o)
            (hUo.inter hD₀o) hcovX ⟨p, trivial, Or.inl hpV⟩ ⟨d, trivial, hdU, hdD₀⟩
        rcases hz1 with hzV | hzC₀
        · have : z ∈ (D₀ ∪ {p}) ∩ (U ∩ V) := ⟨Or.inl hzD₀, hzU, hzV⟩
          rw [hempty] at this
          exact this
        · exact Set.disjoint_left.1 hCD₀_disj hzC₀ hzD₀
    have hsubq : D₀ ∪ {p} ⊆ ({q}ᶜ : Set X) := by
      rintro x (⟨hxp, hxD⟩ | rfl) hxq
      · subst hxq
        have : x ∈ ({p}ᶜ : Set X) ∩ (C ∩ D) := ⟨hxp, hqC, hxD⟩
        rw [hCDdisj] at this
        exact this
      · exact hpq hxq
    obtain ⟨d, hdp, hdD⟩ := hDne
    exact hdp (hdisp q _ hsubq hDp_conn (Or.inl ⟨hdp, hdD⟩) (Or.inr rfl))
  rcases hcov (Ne.symm hpq) with hqA | hqB
  · exact helper A B hAc hBc hcov hBne hdisj hqA
  · exact helper B A hBc hAc (by rw [union_comm]; exact hcov) hAne
      (by rwa [inter_comm B A]) hqB

/-- Every homogeneous rigid space has at most one point. -/
theorem homogeneous_rigid_subsingleton [HomogeneousSpace X] [RigidSpace X] : Subsingleton X := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨h, hh⟩ := HomogeneousSpace.out x y
  rw [RigidSpace.out h] at hh
  exact hh

/-- Every separable T₁ countable dense homogeneous rigid space has at most one point. -/
theorem countableDenseHomogeneous_rigid_t1_separable_subsingleton
    [CountableDenseHomogeneousSpace X] [RigidSpace X] [T1Space X] [SeparableSpace X] :
    Subsingleton X := by
  refine ⟨fun x y ↦ ?_⟩
  by_contra hxy
  have hnoniso : ∃ p : X, ¬IsOpen ({p} : Set X) := by
    by_contra hall
    push Not at hall
    exact not_rigid_of_two_open_singletons hxy (hall x) (hall y) inferInstance
  obtain ⟨p, hp⟩ := hnoniso
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense X
  let D₁ : Set X := insert p D
  let D₂ : Set X := D \ {p}
  have hD₁c : D₁.Countable := hDc.insert p
  have hD₁d : Dense D₁ := hDd.mono (subset_insert p D)
  have hD₂c : D₂.Countable := hDc.mono sdiff_subset
  have hD₂d : Dense D₂ := by
    rw [dense_iff_inter_open]
    intro U hUo hUne
    by_cases hUp : (U \ {p}).Nonempty
    · have hUo' : IsOpen (U \ {p}) := hUo.sdiff isClosed_singleton
      obtain ⟨z, hz, hzD⟩ := hDd.inter_open_nonempty _ hUo' hUp
      exact ⟨z, hz.1, hzD, hz.2⟩
    · exfalso
      rw [not_nonempty_iff_eq_empty] at hUp
      have hUeq : U = {p} := by
        ext z
        constructor
        · intro hzU
          by_contra hzp
          have : z ∈ U \ {p} := ⟨hzU, hzp⟩
          rw [hUp] at this
          exact this
        · intro hzp
          have hzp' : z = p := hzp
          subst hzp'
          obtain ⟨w, hwU⟩ := hUne
          by_contra hwp
          have hne_wp : w ≠ z := fun h ↦ hwp (h ▸ hwU)
          have : w ∈ U \ {z} := ⟨hwU, hne_wp⟩
          rw [hUp] at this
          exact this
      exact hp (hUeq ▸ hUo)
  obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out D₁ D₂ hD₁c hD₁d hD₂c hD₂d
  rw [RigidSpace.out h] at hh
  have hpD₁ : p ∈ (Homeomorph.refl X) '' D₁ := ⟨p, mem_insert p D, rfl⟩
  rw [hh] at hpD₁
  exact hpD₁.2 rfl

/-- Any space with both a topological group structure and the fixed-point property is a
subsingleton. -/
theorem admitsTopologicalGroupStructure_fixedPointProperty_subsingleton
    [AdmitsTopologicalGroupStructure X] [FixedPointProperty X] : Subsingleton X := by
  obtain ⟨g, hg⟩ := AdmitsTopologicalGroupStructure.out (X := X)
  let _ : Group X := g
  have _ : IsTopologicalGroup X := hg
  refine ⟨fun a b ↦ ?_⟩
  by_contra hab
  let c : X := a * b⁻¹
  have hc1 : c ≠ 1 := fun h ↦ hab (mul_inv_eq_one.1 h)
  obtain ⟨x, hx⟩ := FixedPointProperty.out (fun y ↦ c * y) (continuous_const.mul continuous_id)
  exact hc1 (mul_right_cancel (hx.trans (one_mul x).symm))

/-- Every scattered T₁ rigid space has at most one point. -/
theorem scattered_t1_rigid_subsingleton [ScatteredSpace X] [T1Space X] [RigidSpace X] :
    Subsingleton X := by
  refine ⟨fun x y ↦ ?_⟩
  by_contra hxy
  have _ : Nonempty X := ⟨x⟩
  obtain ⟨a, _, Ua, hUao, haUa, hUasub⟩ := exists_isolated_in_of_scattered (univ_nonempty (α := X))
  have ha_open : IsOpen ({a} : Set X) := by
    have heq : ({a} : Set X) = Ua :=
      Subset.antisymm (singleton_subset_iff.2 haUa) (fun z hz ↦ hUasub ⟨hz, trivial⟩)
    rwa [heq]
  have hne_compl : ({a}ᶜ : Set X).Nonempty := by
    by_cases hxa : x = a
    · exact ⟨y, fun hy ↦ hxy (hxa.trans hy.symm)⟩
    · exact ⟨x, hxa⟩
  obtain ⟨b, hba, Ub, hUbo, hbUb, hUbsub⟩ := exists_isolated_in_of_scattered hne_compl
  have hb_open : IsOpen ({b} : Set X) := by
    have heq : ({b} : Set X) = Ub \ {a} := by
      ext z
      constructor
      · rintro rfl; exact ⟨hbUb, hba⟩
      · intro ⟨hzU, hza⟩; exact hUbsub ⟨hzU, hza⟩
    rw [heq]
    exact hUbo.sdiff isClosed_singleton
  exact not_rigid_of_two_open_singletons (fun h ↦ hba h.symm) ha_open hb_open inferInstance

/-- Every second-countable scattered countable dense homogeneous space is discrete. -/
theorem scattered_secondCountable_cdh_discrete [SecondCountableTopology X] [ScatteredSpace X]
    [CountableDenseHomogeneousSpace X] : DiscreteTopology X := by
  have _ : Countable X := scattered_secondCountable_countable
  let I : Set X := {x : X | IsOpen ({x} : Set X)}
  have hId : Dense I := by
    rw [dense_iff_inter_open]
    intro U hUo hUne
    obtain ⟨x, hxU, W, hWo, hxW, hWsub⟩ := exists_isolated_in_of_scattered hUne
    refine ⟨x, hxU, ?_⟩
    have heq : ({x} : Set X) = W ∩ U :=
      Subset.antisymm (singleton_subset_iff.2 ⟨hxW, hxU⟩) hWsub
    change IsOpen ({x} : Set X)
    rw [heq]
    exact hWo.inter hUo
  obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out I univ (to_countable I) hId
    (to_countable univ) dense_univ
  rw [discreteTopology_iff_isOpen_singleton]
  intro y
  have hy : y ∈ h '' I := hh.symm ▸ trivial
  obtain ⟨x, hxI, rfl⟩ := hy
  have himg : h '' {x} = {h x} := image_singleton
  rw [← himg]
  exact h.isOpenMap _ hxI

/-! ### Order and dimension bridges -/

/-- Every space of dimension at most one is finite-dimensional. -/
theorem dimAtMostOne_finiteDimensional [DimAtMostOneSpace X] : FiniteDimensionalSpace X :=
  ⟨1, DimAtMostOneSpace.out⟩

/-- Every zero-dimensional space is countable-dimensional. -/
theorem zeroDimensional_countableDimensional [ZeroDimensionalSpace X] :
    CountableDimensionalSpace X :=
  ⟨fun _ ↦ univ, iUnion_const univ,
    fun _ ↦ (Homeomorph.zeroDimensionalSpace_iff (Homeomorph.Set.univ X)).2 inferInstance⟩

/-- Every Lindelöf zero-dimensional space has covering dimension `0`. -/
theorem zeroDimensional_lindelof_coveringDimLe_zero [LindelofSpace X] [ZeroDimensionalSpace X] :
    CoveringDimLe X 0 := by
  classical
  intro m U hUo hUcov
  have hbas := (zeroDimensionalSpace_iff_isTopologicalBasis_isClopen (X := X)).1 inferInstance
  have hpick : ∀ x : X, ∃ (i : Fin m) (C : Set X), IsClopen C ∧ x ∈ C ∧ C ⊆ U i := by
    intro x
    have hx : x ∈ ⋃ i, U i := hUcov ▸ trivial
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨C, hCcl, hxC, hCU⟩ := hbas.exists_subset_of_mem_open hi (hUo i)
    exact ⟨i, C, hCcl, hxC, hCU⟩
  choose idx C hCcl hxC hCU using hpick
  have hcovC : univ ⊆ ⋃ x : X, C x := fun x _ ↦ mem_iUnion.2 ⟨x, hxC x⟩
  obtain ⟨T, hTc, hTcov⟩ := LindelofSpace.isLindelof_univ.elim_countable_subcover C
    (fun x ↦ (hCcl x).isOpen) hcovC
  by_cases hTe : T = ∅
  · have _ : IsEmpty X := ⟨fun x ↦ by
      have : x ∈ ⋃ i ∈ T, C i := hTcov trivial
      simp [hTe] at this⟩
    exact coveringDimLe_of_isEmpty 0 m U hUo hUcov
  · obtain ⟨t₀, ht₀⟩ := (nonempty_iff_ne_empty.symm).1 hTe
    obtain ⟨g, hg⟩ := hTc.exists_eq_range ⟨t₀, ht₀⟩
    let D : ℕ → Set X := fun n ↦ C (g n) \ ⋃ k < n, C (g k)
    have hDcl : ∀ n, IsClopen (D n) := fun n ↦ by
      have hfin : IsClopen (⋃ k ∈ Finset.range n, C (g k)) :=
        ⟨isClosed_biUnion_finset fun k _ ↦ (hCcl (g k)).isClosed,
         isOpen_biUnion fun k _ ↦ (hCcl (g k)).isOpen⟩
      have heq : (⋃ k < n, C (g k)) = ⋃ k ∈ Finset.range n, C (g k) := by
        ext x; simp [Finset.mem_range]
      dsimp [D]
      rw [heq]
      exact (hCcl (g n)).diff hfin
    have hDdisj : Pairwise (Disjoint on D) := by
      intro n₁ n₂ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Set.disjoint_left.2 fun x hx₁ hx₂ ↦
          hx₂.2 (mem_iUnion.2 ⟨n₁, mem_iUnion.2 ⟨hlt, hx₁.1⟩⟩)
      · exact Set.disjoint_left.2 fun x hx₁ hx₂ ↦
          hx₁.2 (mem_iUnion.2 ⟨n₂, mem_iUnion.2 ⟨hgt, hx₂.1⟩⟩)
    have hDcov : ∀ x : X, ∃ n, x ∈ D n := by
      intro x
      have hxT : ∃ n, x ∈ C (g n) := by
        have hx := hTcov (mem_univ x)
        obtain ⟨t, htT, hxt⟩ := mem_iUnion₂.1 hx
        rw [hg] at htT
        obtain ⟨n, rfl⟩ := htT
        exact ⟨n, hxt⟩
      let n := Nat.find hxT
      refine ⟨n, Nat.find_spec hxT, ?_⟩
      intro hlt
      obtain ⟨k, hklt, hxk⟩ := mem_iUnion₂.1 hlt
      exact Nat.find_min hxT hklt hxk
    let V : Fin m → Set X := fun i ↦ ⋃ (n : ℕ) (_ : idx (g n) = i), D n
    refine ⟨V, fun i ↦ isOpen_iUnion fun n ↦ isOpen_iUnion fun _ ↦ (hDcl n).isOpen, ?_, ?_, ?_⟩
    · intro i x hx
      obtain ⟨n, rfl, hxn⟩ := mem_iUnion₂.1 hx
      exact hCU (g n) hxn.1
    · ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨n, hxn⟩ := hDcov x
      exact ⟨idx (g n), mem_iUnion₂.2 ⟨n, rfl, hxn⟩⟩
    · intro x
      obtain ⟨n₀, hn₀⟩ := hDcov x
      have hsub : {i : Fin m | x ∈ V i} ⊆ {idx (g n₀)} := by
        intro i hi
        obtain ⟨n, hni, hxn⟩ := mem_iUnion₂.1 hi
        have heq : n = n₀ := by
          by_contra hne
          exact Set.disjoint_left.1 (hDdisj hne) hxn hn₀
        subst heq
        exact hni.symm
      exact (ncard_le_ncard hsub (finite_singleton _)).trans (by simp)

/-- Every Lindelöf zero-dimensional space has dimension at most one. -/
theorem zeroDimensional_lindelof_dimAtMostOne [LindelofSpace X] [ZeroDimensionalSpace X] :
    DimAtMostOneSpace X :=
  ⟨(zeroDimensional_lindelof_coveringDimLe_zero).mono (Nat.zero_le 1)⟩

/-- Every Lindelöf zero-dimensional space is weakly infinite-dimensional. -/
theorem zeroDimensional_lindelof_weaklyInfiniteDimensional [LindelofSpace X]
    [ZeroDimensionalSpace X] : WeaklyInfiniteDimensionalSpace X := by
  refine ⟨fun A B hAB ↦ ⟨fun _ ↦ ∅, fun n ↦ ?_, iInter_const ∅⟩⟩
  have hcov : (⋃ i : Fin 2, if i = 0 then (B n)ᶜ else (A n)ᶜ) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hxB : x ∈ B n
    · exact ⟨1, by simp [Set.disjoint_right.1 (hAB n).2.2 hxB]⟩
    · exact ⟨0, by simp [hxB]⟩
  have hUo : ∀ i : Fin 2, IsOpen (if i = 0 then (B n)ᶜ else (A n)ᶜ) := fun i ↦ by
    fin_cases i
    · exact (hAB n).2.1.isOpen_compl
    · exact (hAB n).1.isOpen_compl
  obtain ⟨V, hVo, hVU, hVcov, hord⟩ := zeroDimensional_lindelof_coveringDimLe_zero 2 _ hUo hcov
  have hdisj : Disjoint (V 0) (V 1) := by
    refine Set.disjoint_left.2 fun x hx0 hx1 ↦ ?_
    have hsub : ({0, 1} : Set (Fin 2)) ⊆ {i : Fin 2 | x ∈ V i} := by
      rintro i (rfl | rfl) <;> assumption
    have h2 : ({0, 1} : Set (Fin 2)).ncard = 2 := ncard_pair (by decide : (0 : Fin 2) ≠ 1)
    have hle := hord x
    have hge := ncard_le_ncard hsub (toFinite _)
    omega
  have hAV0 : A n ⊆ V 0 := by
    intro x hxA
    have hx : x ∈ ⋃ i : Fin 2, V i := hVcov ▸ trivial
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    fin_cases i
    · exact hi
    · exfalso
      have h1 : x ∈ (A n)ᶜ := by simpa using hVU 1 hi
      exact h1 hxA
  have hBV1 : B n ⊆ V 1 := by
    intro x hxB
    have hx : x ∈ ⋃ i : Fin 2, V i := hVcov ▸ trivial
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    fin_cases i
    · exfalso
      have h0 : x ∈ (B n)ᶜ := by simpa using hVU 0 hi
      exact h0 hxB
    · exact hi
  have hUV : V 0 ∪ V 1 = (∅ : Set X)ᶜ := by
    ext x
    simp only [mem_union, compl_empty, mem_univ, iff_true]
    have hx : x ∈ ⋃ i : Fin 2, V i := hVcov ▸ trivial
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  exact ⟨isClosed_empty, V 0, V 1, hVo 0, hVo 1, hdisj, hAV0, hBV1, hUV⟩

/-- Every space embeddable in the real line has a countable dispersion set. -/
theorem embeddableInRealLine_hasCountableDispersionSet [EmbeddableInRealLine X] :
    HasCountableDispersionSet X := by
  obtain ⟨f, hf⟩ := EmbeddableInRealLine.out (X := X)
  let D : Set X := f ⁻¹' (range ((↑) : ℚ → ℝ))
  have hDc : D.Countable := (countable_range _).preimage hf.injective
  refine ⟨D, hDc, fun s hsD hs x hx y hy ↦ ?_⟩
  have himg_conn : IsPreconnected (f '' s) := hs.image f hf.continuous.continuousOn
  by_contra hxy
  have hne : f x ≠ f y := fun h ↦ hxy (hf.injective h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hmem : (q : ℝ) ∈ f '' s :=
      himg_conn.ordConnected.out ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨hq1.le, hq2.le⟩
    obtain ⟨z, hz, hzq⟩ := hmem
    exact hsD hz ⟨q, hzq.symm⟩
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt
    have hmem : (q : ℝ) ∈ f '' s :=
      himg_conn.ordConnected.out ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩ ⟨hq1.le, hq2.le⟩
    obtain ⟨z, hz, hzq⟩ := hmem
    exact hsD hz ⟨q, hzq.symm⟩

/-- Helper: if `(range f)ᶜ` is dense in `ℝ` for an embedding `f : X → ℝ`, then `X` is
zero-dimensional. -/
private theorem zeroDimensional_of_embedding_real_dense_compl {f : X → ℝ}
    (hf : Topology.IsEmbedding f) (hd : Dense (range f)ᶜ) : ZeroDimensionalSpace X := by
  rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
  refine isTopologicalBasis_of_isOpen_of_nhds (fun s (hs : IsClopen s) ↦ hs.isOpen)
    fun x U hxU hUo ↦ ?_
  obtain ⟨W, hWo, hWpre⟩ := hf.isInducing.isOpen_iff.1 hUo
  have hfxW : f x ∈ W := by
    have : x ∈ f ⁻¹' W := hWpre.symm ▸ hxU
    exact this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hWo (f x) hfxW
  obtain ⟨a, ha_ball, ha_compl⟩ := hd.inter_open_nonempty (Ioo (f x - ε) (f x)) isOpen_Ioo
    ⟨f x - ε / 2, by linarith, by linarith⟩
  obtain ⟨b, hb_ball, hb_compl⟩ := hd.inter_open_nonempty (Ioo (f x) (f x + ε)) isOpen_Ioo
    ⟨f x + ε / 2, by linarith, by linarith⟩
  refine ⟨f ⁻¹' Ioo a b, ⟨?_, isOpen_Ioo.preimage hf.continuous⟩, ⟨ha_ball.2, hb_ball.1⟩, ?_⟩
  · have heq : f ⁻¹' Ioo a b = f ⁻¹' Icc a b := by
      ext z
      simp only [mem_preimage, mem_Ioo, mem_Icc]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩,
        fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne h1 fun h ↦ ha_compl ⟨z, h.symm⟩,
          lt_of_le_of_ne h2 fun h ↦ hb_compl ⟨z, h⟩⟩⟩
    rw [heq]
    exact isClosed_Icc.preimage hf.continuous
  · intro z hz
    rw [← hWpre]
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ha_ball.1, hb_ball.2, hz.1, hz.2]

/-- Every punctiform space embeddable in the real line is zero-dimensional. -/
theorem embeddableInRealLine_punctiform_zeroDimensional [EmbeddableInRealLine X]
    [PunctiformSpace X] : ZeroDimensionalSpace X := by
  obtain ⟨f, hf⟩ := EmbeddableInRealLine.out (X := X)
  apply zeroDimensional_of_embedding_real_dense_compl hf
  rw [dense_iff_inter_open]
  intro U hUo hUne
  obtain ⟨a, ha⟩ := hUne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo a ha
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  have hsub : Icc a (a + ε / 2) ⊆ range f := by
    intro t ht
    have htU : t ∈ U := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2])
    by_contra hnot
    have : t ∈ U ∩ (range f)ᶜ := ⟨htU, hnot⟩
    rw [hempty] at this
    exact this
  let K : Set X := f ⁻¹' Icc a (a + ε / 2)
  have hKimg : f '' K = Icc a (a + ε / 2) := image_preimage_eq_iff.2 hsub
  have hKcmp : IsCompact K := by
    rw [hf.isInducing.isCompact_iff, hKimg]
    exact isCompact_Icc
  have hKconn : IsPreconnected K :=
    (hf.isInducing.isPreconnected_image (s := K)).1 (hKimg ▸ isPreconnected_Icc)
  have hsubK := PunctiformSpace.out K hKcmp hKconn
  obtain ⟨x₁, hx₁⟩ := hsub (left_mem_Icc.2 (by linarith))
  obtain ⟨x₂, hx₂⟩ := hsub (right_mem_Icc.2 (by linarith))
  have hx1K : x₁ ∈ K := by
    change f x₁ ∈ Icc a (a + ε / 2)
    rw [hx₁]
    exact left_mem_Icc.2 (by linarith)
  have hx2K : x₂ ∈ K := by
    change f x₂ ∈ Icc a (a + ε / 2)
    rw [hx₂]
    exact right_mem_Icc.2 (by linarith)
  have heq := congrArg f (hsubK hx1K hx2K)
  linarith [hx₁, hx₂, heq]

/-- No non-punctiform space embeddable in the real line is rigid. -/
theorem embeddableInRealLine_not_punctiform_not_rigid [EmbeddableInRealLine X]
    (hnp : ¬PunctiformSpace X) : ¬RigidSpace X := by
  intro _
  obtain ⟨f, hf⟩ := EmbeddableInRealLine.out (X := X)
  have hnot_dense : ¬Dense (range f)ᶜ := fun hd ↦ by
    have _ : ZeroDimensionalSpace X := zeroDimensional_of_embedding_real_dense_compl hf hd
    have _ : T0Space X := hf.t0Space
    have _ : TotallySeparatedSpace X := inferInstance
    exact hnp totallyDisconnected_punctiform
  rw [dense_iff_inter_open] at hnot_dense
  push Not at hnot_dense
  obtain ⟨U, hUo, ⟨a₀, ha₀⟩, hdisj⟩ := hnot_dense
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo a₀ ha₀
  set a : ℝ := a₀ - ε / 2 with ha_def
  set b : ℝ := a₀ + ε / 2 with hb_def
  have hab : a < b := by linarith
  have hsub : Icc a b ⊆ range f := by
    intro t ht
    have htU : t ∈ U := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2])
    by_contra hnot
    have : t ∈ U ∩ (range f)ᶜ := ⟨htU, hnot⟩
    rw [hdisj] at this
    exact this
  set m : ℝ := (a + b) / 2 with hm_def
  set m' : ℝ := (a + 3 * b) / 4 with hm'_def
  let φ : ℝ → ℝ := fun t ↦
    if t ≤ a then t
    else if t ≤ m then a + (3 / 2 : ℝ) * (t - a)
    else if t ≤ b then m' + (1 / 2 : ℝ) * (t - m)
    else t
  let ψ : ℝ → ℝ := fun t ↦
    if t ≤ a then t
    else if t ≤ m' then a + (2 / 3 : ℝ) * (t - a)
    else if t ≤ b then m + 2 * (t - m')
    else t
  have hφ_mem : ∀ t, t ∈ range f → φ t ∈ range f := by
    intro t ht
    by_cases h1 : t ≤ a
    · simpa [φ, h1] using ht
    · by_cases h2 : t ≤ b
      · apply hsub
        by_cases h3 : t ≤ m
        · simp only [φ, h1, h3, ↓reduceIte, mem_Icc]
          constructor <;> linarith
        · simp only [φ, h1, h3, h2, ↓reduceIte, mem_Icc]
          constructor <;> linarith
      · have h3 : ¬t ≤ m := by linarith
        simpa [φ, h1, h3, h2] using ht
  have hψ_mem : ∀ t, t ∈ range f → ψ t ∈ range f := by
    intro t ht
    by_cases h1 : t ≤ a
    · simpa [ψ, h1] using ht
    · by_cases h2 : t ≤ b
      · apply hsub
        by_cases h3 : t ≤ m'
        · simp only [ψ, h1, h3, ↓reduceIte, mem_Icc]
          constructor <;> linarith
        · simp only [ψ, h1, h3, h2, ↓reduceIte, mem_Icc]
          constructor <;> linarith
      · have h3 : ¬t ≤ m' := by linarith
        simpa [ψ, h1, h3, h2] using ht
  have hψφ : ∀ t, ψ (φ t) = t := by
    intro t
    by_cases h1 : t ≤ a
    · simp [φ, ψ, h1]
    · by_cases h2 : t ≤ m
      · have hφ1 : ¬(a + (3 / 2 : ℝ) * (t - a) ≤ a) := by linarith
        have hφ2 : a + (3 / 2 : ℝ) * (t - a) ≤ m' := by linarith
        simp only [φ, ψ, h1, h2, hφ1, hφ2, ↓reduceIte]
        ring
      · by_cases h3 : t ≤ b
        · have hφ1 : ¬(m' + (1 / 2 : ℝ) * (t - m) ≤ a) := by linarith
          have hφ2 : ¬(m' + (1 / 2 : ℝ) * (t - m) ≤ m') := by linarith
          have hφ3 : m' + (1 / 2 : ℝ) * (t - m) ≤ b := by linarith
          simp only [φ, ψ, h1, h2, h3, hφ1, hφ2, hφ3, ↓reduceIte]
          linarith
        · have h4 : ¬t ≤ m' := by linarith
          simp [φ, ψ, h1, h2, h3, h4]
  have hφψ : ∀ t, φ (ψ t) = t := by
    intro t
    by_cases h1 : t ≤ a
    · simp [φ, ψ, h1]
    · by_cases h2 : t ≤ m'
      · have hψ1 : ¬(a + (2 / 3 : ℝ) * (t - a) ≤ a) := by linarith
        have hψ2 : a + (2 / 3 : ℝ) * (t - a) ≤ m := by linarith
        simp only [φ, ψ, h1, h2, hψ1, hψ2, ↓reduceIte]
        ring
      · by_cases h3 : t ≤ b
        · have hψ1 : ¬(m + 2 * (t - m') ≤ a) := by linarith
          have hψ2 : ¬(m + 2 * (t - m') ≤ m) := by linarith
          have hψ3 : m + 2 * (t - m') ≤ b := by linarith
          simp only [φ, ψ, h1, h2, h3, hψ1, hψ2, hψ3, ↓reduceIte]
          linarith
        · have h4 : ¬t ≤ m := by linarith
          simp [φ, ψ, h1, h2, h3, h4]
  have hφ_cont : Continuous φ := by
    have hc1 : Continuous (fun t : ℝ ↦ if t ≤ b then m' + (1 / 2 : ℝ) * (t - m) else t) :=
      Continuous.if_le (by fun_prop) continuous_id continuous_id continuous_const
        (fun t ht ↦ by linarith)
    have hc2 : Continuous (fun t : ℝ ↦ if t ≤ m then a + (3 / 2 : ℝ) * (t - a)
        else if t ≤ b then m' + (1 / 2 : ℝ) * (t - m) else t) :=
      Continuous.if_le (by fun_prop) hc1 continuous_id continuous_const (fun t ht ↦ by
        have htb : t ≤ b := by linarith
        simp only [htb, ↓reduceIte]
        linarith)
    exact Continuous.if_le continuous_id hc2 continuous_id continuous_const (fun t ht ↦ by
      have htm : t ≤ m := by linarith
      simp only [htm, ↓reduceIte]; linarith)
  have hψ_cont : Continuous ψ := by
    have hc1 : Continuous (fun t : ℝ ↦ if t ≤ b then m + 2 * (t - m') else t) :=
      Continuous.if_le (by fun_prop) continuous_id continuous_id continuous_const
        (fun t ht ↦ by linarith)
    have hc2 : Continuous (fun t : ℝ ↦ if t ≤ m' then a + (2 / 3 : ℝ) * (t - a)
        else if t ≤ b then m + 2 * (t - m') else t) :=
      Continuous.if_le (by fun_prop) hc1 continuous_id continuous_const (fun t ht ↦ by
        have htb : t ≤ b := by linarith
        simp only [htb, ↓reduceIte]
        linarith)
    exact Continuous.if_le continuous_id hc2 continuous_id continuous_const (fun t ht ↦ by
      have htm' : t ≤ m' := by linarith
      simp only [htm', ↓reduceIte]; linarith)
  let eR : X ≃ₜ range f := hf.toHomeomorph
  let gR : range f ≃ₜ range f :=
    { toFun := fun y ↦ ⟨φ y.val, hφ_mem y.val y.property⟩
      invFun := fun y ↦ ⟨ψ y.val, hψ_mem y.val y.property⟩
      left_inv := fun y ↦ Subtype.ext (hψφ y.val)
      right_inv := fun y ↦ Subtype.ext (hφψ y.val)
      continuous_toFun := (hφ_cont.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hψ_cont.comp continuous_subtype_val).subtype_mk _ }
  let h : X ≃ₜ X := eR.trans (gR.trans eR.symm)
  obtain ⟨xm, hxm⟩ := hsub (show m ∈ Icc a b by constructor <;> linarith)
  have hrid := RigidSpace.out h
  have hfix : h xm = xm := by rw [hrid]; rfl
  have hf_fix : f (h xm) = f xm := congrArg f hfix
  have hf_h : f (h xm) = φ (f xm) := by
    change (eR (eR.symm (gR (eR xm)))).val = φ (f xm)
    simp [eR, gR]
  rw [hf_h, hxm] at hf_fix
  have h1 : ¬m ≤ a := by linarith
  have h2 : m ≤ m := le_refl m
  simp only [φ, h1, h2, ↓reduceIte] at hf_fix
  linarith

/-- In a Lindelöf zero-dimensional space, any two disjoint closed sets are separated by a clopen
partition. -/
theorem exists_clopen_sep_of_zeroDimensional_lindelof [LindelofSpace X] [ZeroDimensionalSpace X]
    {A B : Set X} (hAc : IsClosed A) (hBc : IsClosed B) (hAB : Disjoint A B) :
    ∃ P Q : Set X, IsOpen P ∧ IsOpen Q ∧ Disjoint P Q ∧ A ⊆ P ∧ B ⊆ Q ∧ P ∪ Q = univ := by
  have hcov : (⋃ i : Fin 2, if i = 0 then Bᶜ else Aᶜ) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hxB : x ∈ B
    · exact ⟨1, by simp [Set.disjoint_right.1 hAB hxB]⟩
    · exact ⟨0, by simp [hxB]⟩
  have hUo : ∀ i : Fin 2, IsOpen (if i = 0 then Bᶜ else Aᶜ) := fun i ↦ by
    fin_cases i
    · exact hBc.isOpen_compl
    · exact hAc.isOpen_compl
  obtain ⟨V, hVo, hVU, hVcov, hord⟩ := zeroDimensional_lindelof_coveringDimLe_zero 2 _ hUo hcov
  have hdisj : Disjoint (V 0) (V 1) := by
    refine Set.disjoint_left.2 fun x hx0 hx1 ↦ ?_
    have hsub : ({0, 1} : Set (Fin 2)) ⊆ {i : Fin 2 | x ∈ V i} := by
      rintro i (rfl | rfl) <;> assumption
    have h2 : ({0, 1} : Set (Fin 2)).ncard = 2 := ncard_pair (by decide : (0 : Fin 2) ≠ 1)
    have hle := hord x
    have hge := ncard_le_ncard hsub (toFinite _)
    omega
  have hAV0 : A ⊆ V 0 := by
    intro x hxA
    have hx : x ∈ ⋃ i : Fin 2, V i := hVcov ▸ trivial
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    fin_cases i
    · exact hi
    · exfalso
      have h1 : x ∈ Aᶜ := by simpa using hVU 1 hi
      exact h1 hxA
  have hBV1 : B ⊆ V 1 := by
    intro x hxB
    have hx : x ∈ ⋃ i : Fin 2, V i := hVcov ▸ trivial
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    fin_cases i
    · exfalso
      have h0 : x ∈ Bᶜ := by simpa using hVU 0 hi
      exact h0 hxB
    · exact hi
  have hUV : V 0 ∪ V 1 = univ := by
    ext x
    simp only [mem_union, mem_univ, iff_true]
    have hx : x ∈ ⋃ i : Fin 2, V i := hVcov ▸ trivial
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  exact ⟨V 0, V 1, hVo 0, hVo 1, hdisj, hAV0, hBV1, hUV⟩

/-- In a second-countable completely normal space, any two disjoint closed sets admit a closed
partition avoiding a given zero-dimensional subspace. -/
theorem exists_partitionBetween_disjoint_of_zeroDimensional
    [SecondCountableTopology X] [CompletelyNormalSpace X] {Z A B : Set X}
    (hZ : ZeroDimensionalSpace Z) (hAc : IsClosed A) (hBc : IsClosed B) (hAB : Disjoint A B) :
    ∃ L : Set X, IsPartitionBetween L A B ∧ Disjoint L Z := by
  obtain ⟨U₀, V₀, hU₀o, hV₀o, hAU₀, hBV₀, hU₀V₀⟩ := normal_separation hAc hBc hAB
  obtain ⟨U₁, hU₁o, hAU₁, hclU₁⟩ := normal_exists_closure_subset hAc hU₀o hAU₀
  obtain ⟨V₁, hV₁o, hBV₁, hclV₁⟩ := normal_exists_closure_subset hBc hV₀o hBV₀
  have hcl_disj : Disjoint (closure U₁) (closure V₁) := hU₀V₀.mono hclU₁ hclV₁
  have _ : ZeroDimensionalSpace Z := hZ
  have _ : LindelofSpace Z := inferInstance
  let SA : Set Z := Subtype.val ⁻¹' closure U₁
  let SB : Set Z := Subtype.val ⁻¹' closure V₁
  obtain ⟨P', Q', hP'o, hQ'o, hP'Q', hSAP', hSBQ', hPQ'⟩ :=
    exists_clopen_sep_of_zeroDimensional_lindelof (X := Z)
      (isClosed_closure.preimage continuous_subtype_val)
      (isClosed_closure.preimage continuous_subtype_val)
      (hcl_disj.preimage Subtype.val)
  let P : Set X := Subtype.val '' P'
  let Q : Set X := Subtype.val '' Q'
  have hPQ_disj : Disjoint P Q := Set.disjoint_image_of_injective Subtype.val_injective hP'Q'
  have hPZ : P ⊆ Z := by rintro _ ⟨z, _, rfl⟩; exact z.property
  have hQZ : Q ⊆ Z := by rintro _ ⟨z, _, rfl⟩; exact z.property
  have hZcov : Z ⊆ P ∪ Q := by
    intro x hxZ
    have : (⟨x, hxZ⟩ : Z) ∈ P' ∪ Q' := hPQ' ▸ trivial
    rcases this with hP | hQ
    · exact Or.inl ⟨⟨x, hxZ⟩, hP, rfl⟩
    · exact Or.inr ⟨⟨x, hxZ⟩, hQ, rfl⟩
  have hP_miss_V₁ : Disjoint P V₁ := by
    refine Set.disjoint_left.2 fun x hxP hxV₁ ↦ ?_
    obtain ⟨z, hzP', rfl⟩ := hxP
    have hzSB : z ∈ SB := subset_closure hxV₁
    exact Set.disjoint_left.1 hP'Q' hzP' (hSBQ' hzSB)
  have hQ_miss_U₁ : Disjoint Q U₁ := by
    refine Set.disjoint_left.2 fun x hxQ hxU₁ ↦ ?_
    obtain ⟨z, hzQ', rfl⟩ := hxQ
    have hzSA : z ∈ SA := subset_closure hxU₁
    exact Set.disjoint_left.1 hP'Q' (hSAP' hzSA) hzQ'
  have hclP_miss_Q : Disjoint (closure P) Q := by
    refine Set.disjoint_left.2 fun x hxclP hxQ ↦ ?_
    obtain ⟨z, hzQ', rfl⟩ := hxQ
    obtain ⟨W, hWo, hWpre⟩ := isOpen_induced_iff.1 hQ'o
    have hzW : z.val ∈ W := by
      have : z ∈ Subtype.val ⁻¹' W := hWpre.symm ▸ hzQ'
      exact this
    obtain ⟨y, hyW, hyP⟩ := mem_closure_iff.1 hxclP W hWo hzW
    obtain ⟨w, hwP', rfl⟩ := hyP
    have hwQ' : w ∈ Q' := hWpre ▸ hyW
    exact Set.disjoint_left.1 hP'Q' hwP' hwQ'
  have hclQ_miss_P : Disjoint (closure Q) P := by
    refine Set.disjoint_left.2 fun x hxclQ hxP ↦ ?_
    obtain ⟨z, hzP', rfl⟩ := hxP
    obtain ⟨W, hWo, hWpre⟩ := isOpen_induced_iff.1 hP'o
    have hzW : z.val ∈ W := by
      have : z ∈ Subtype.val ⁻¹' W := hWpre.symm ▸ hzP'
      exact this
    obtain ⟨y, hyW, hyQ⟩ := mem_closure_iff.1 hxclQ W hWo hzW
    obtain ⟨w, hwQ', rfl⟩ := hyQ
    have hwP' : w ∈ P' := hWpre ▸ hyW
    exact Set.disjoint_left.1 hP'Q' hwP' hwQ'
  have hsep1 : Disjoint (closure (A ∪ P)) (B ∪ Q) := by
    rw [closure_union, hAc.closure_eq]
    refine Disjoint.union_left ?_ ?_
    · refine Disjoint.union_right hAB ?_
      exact hQ_miss_U₁.symm.mono_left hAU₁
    · refine Disjoint.union_right ?_ hclP_miss_Q
      exact (hP_miss_V₁.closure_left hV₁o).mono_right hBV₁
  have hsep2 : Disjoint (A ∪ P) (closure (B ∪ Q)) := by
    rw [closure_union, hBc.closure_eq]
    refine Disjoint.union_right ?_ ?_
    · refine Disjoint.union_left hAB ?_
      exact hP_miss_V₁.mono_right hBV₁
    · refine Disjoint.union_left ?_ hclQ_miss_P.symm
      exact (hQ_miss_U₁.closure_left hU₁o).symm.mono_left hAU₁
  have hsn : SeparatedNhds (A ∪ P) (B ∪ Q) :=
    separatedNhds_iff_disjoint.2 (completely_normal hsep1 hsep2)
  obtain ⟨U, V, hUo, hVo, hAPU, hBQV, hUV⟩ := hsn
  refine ⟨(U ∪ V)ᶜ, ⟨(hUo.union hVo).isClosed_compl, U, V, hUo, hVo, hUV,
    subset_union_left.trans hAPU, subset_union_left.trans hBQV, (compl_compl (U ∪ V)).symm⟩, ?_⟩
  refine Set.disjoint_left.2 fun x hxL hxZ ↦ hxL ?_
  rcases hZcov hxZ with hxP | hxQ
  · exact Or.inl (hAPU (Or.inr hxP))
  · exact Or.inr (hBQV (Or.inr hxQ))

/-- Every second-countable completely normal countable-dimensional space is weakly
infinite-dimensional. -/
theorem countableDimensional_secondCountable_completelyNormal_weaklyInfiniteDimensional
    [SecondCountableTopology X] [CompletelyNormalSpace X] [CountableDimensionalSpace X] :
    WeaklyInfiniteDimensionalSpace X := by
  obtain ⟨Z, hZcov, hZzd⟩ := CountableDimensionalSpace.out (X := X)
  refine ⟨fun A B hAB ↦ ?_⟩
  have hstep : ∀ n : ℕ, ∃ L : Set X, IsPartitionBetween L (A n) (B n) ∧ Disjoint L (Z n) :=
    fun n ↦ exists_partitionBetween_disjoint_of_zeroDimensional (hZzd n) (hAB n).1 (hAB n).2.1
      (hAB n).2.2
  choose L hLpart hLdisj using hstep
  refine ⟨L, hLpart, eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_⟩
  have hxZ : x ∈ ⋃ n, Z n := hZcov ▸ trivial
  obtain ⟨n, hn⟩ := mem_iUnion.1 hxZ
  exact Set.disjoint_left.1 (hLdisj n) (mem_iInter.1 hx n) hn

/-- Every space embeddable in the real line is countable-dimensional (being the union of its
rational and irrational parts, each zero-dimensional). -/
theorem embeddableInRealLine_countableDimensional [EmbeddableInRealLine X] :
    CountableDimensionalSpace X := by
  obtain ⟨f, hf⟩ := EmbeddableInRealLine.out (X := X)
  let Q : Set ℝ := range ((↑) : ℚ → ℝ)
  let A : ℕ → Set X := fun n ↦ if n = 0 then f ⁻¹' Q else f ⁻¹' Qᶜ
  have hAcov : (⋃ n, A n) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hx : f x ∈ Q
    · exact ⟨0, by simp [A, hx]⟩
    · exact ⟨1, by simp [A, hx]⟩
  have hQ_dense : Dense Q := Rat.denseRange_cast
  have hQc_dense : Dense Qᶜ := by
    have : Qᶜ = {x : ℝ | Irrational x} := rfl
    rw [this]
    exact dense_irrational
  refine ⟨A, hAcov, fun n ↦ ?_⟩
  by_cases hn : n = 0
  · subst hn
    have hemb : Topology.IsEmbedding (fun x : A 0 ↦ f x.val) :=
      hf.comp Topology.IsEmbedding.subtypeVal
    apply zeroDimensional_of_embedding_real_dense_compl hemb
    refine hQc_dense.mono (show Qᶜ ⊆ (range fun x : A 0 ↦ f x.val)ᶜ from ?_)
    rintro t ht ⟨x, hxt⟩
    have hx : x.val ∈ A 0 := x.property
    simp only [A, ↓reduceIte, mem_preimage] at hx
    exact ht ((show f x.val = t from hxt) ▸ hx)
  · have hemb : Topology.IsEmbedding (fun x : A n ↦ f x.val) :=
      hf.comp Topology.IsEmbedding.subtypeVal
    apply zeroDimensional_of_embedding_real_dense_compl hemb
    refine hQ_dense.mono (show Q ⊆ (range fun x : A n ↦ f x.val)ᶜ from ?_)
    rintro t ht ⟨x, hxt⟩
    have hx : x.val ∈ A n := x.property
    simp only [A, hn, ↓reduceIte, mem_preimage, mem_compl_iff] at hx
    exact hx ((show f x.val = t from hxt).symm ▸ ht)

/-! ### Additional subsingleton, isolated-point, CDH, order, and real-line dimension theorems -/

/-- Every nonempty subsingleton space is contractible. -/
theorem nonempty_subsingleton_contractible [Nonempty X] [Subsingleton X] : ContractibleSpace X :=
  inferInstance

/-- Every nonempty subsingleton space has the fixed-point property. -/
theorem nonempty_subsingleton_fixedPointProperty [Nonempty X] [Subsingleton X] :
    FixedPointProperty X :=
  ⟨fun f _ ↦ let ⟨x⟩ := ‹Nonempty X›; ⟨x, Subsingleton.elim (f x) x⟩⟩

/-- Every nonempty subsingleton space has an isolated point. -/
theorem nonempty_subsingleton_hasIsolatedPoint [Nonempty X] [Subsingleton X] :
    HasIsolatedPoint X :=
  let ⟨x⟩ := ‹Nonempty X›; ⟨x, isOpen_discrete {x}⟩

/-- No nonempty subsingleton space is nowhere locally compact. -/
theorem nonempty_subsingleton_not_nowhereLocallyCompact [Nonempty X] [Subsingleton X] :
    ¬NowhereLocallyCompactSpace X := by
  have _ : HasIsolatedPoint X := nonempty_subsingleton_hasIsolatedPoint
  exact hasIsolatedPoint_not_nowhereLocallyCompact

/-- Every nonempty subsingleton space admits a topological group structure. -/
theorem nonempty_subsingleton_admitsTopologicalGroupStructure [Nonempty X] [Subsingleton X] :
    AdmitsTopologicalGroupStructure X := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let g : Group X :=
    { mul := fun _ _ ↦ x₀
      one := x₀
      inv := fun _ ↦ x₀
      mul_assoc := fun _ _ _ ↦ Subsingleton.elim _ _
      one_mul := fun _ ↦ Subsingleton.elim _ _
      mul_one := fun _ ↦ Subsingleton.elim _ _
      inv_mul_cancel := fun _ ↦ Subsingleton.elim _ _ }
  exact ⟨g, { continuous_mul := continuous_of_discreteTopology
              continuous_inv := continuous_of_discreteTopology }⟩

/-- Every connected `T₁` space with an isolated point has at most one point. -/
theorem connected_t1_hasIsolatedPoint_subsingleton [PreconnectedSpace X] [T1Space X]
    [HasIsolatedPoint X] : Subsingleton X := by
  obtain ⟨x, hx⟩ := HasIsolatedPoint.exists_isOpen_singleton (X := X)
  have hclopen : IsClopen ({x} : Set X) := ⟨isClosed_singleton, hx⟩
  have heq : ({x} : Set X) = univ :=
    hclopen.eq_univ (singleton_nonempty x)
  exact ⟨fun a b ↦ by
    have ha : a ∈ ({x} : Set X) := heq ▸ trivial
    have hb : b ∈ ({x} : Set X) := heq ▸ trivial
    exact (mem_singleton_iff.1 ha).trans (mem_singleton_iff.1 hb).symm⟩

/-- Every connected second-countable Baire countable-dense-homogeneous space is homogeneous. -/
theorem connected_secondCountable_baire_countableDenseHomogeneous_homogeneous
    [PreconnectedSpace X] [SecondCountableTopology X] [BaireSpace X]
    [CountableDenseHomogeneousSpace X] : HomogeneousSpace X := by
  refine ⟨fun x y ↦ ?_⟩
  have hne : Nonempty X := ⟨x⟩
  obtain ⟨D₀, hD₀c, hD₀d⟩ := exists_countable_dense X
  let orb : X → Set X := fun a ↦ {z : X | ∃ h : X ≃ₜ X, h a = z}
  have horb_cov : (⋃ d ∈ D₀, closure (orb d)) = univ := by
    ext z
    simp only [mem_iUnion, mem_univ, iff_true]
    have hDc : (insert z D₀).Countable := hD₀c.insert z
    have hDd : Dense (insert z D₀) := hD₀d.mono (subset_insert z D₀)
    obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out (insert z D₀) D₀ hDc hDd hD₀c hD₀d
    have hhz : h z ∈ D₀ := hh ▸ ⟨z, mem_insert z D₀, rfl⟩
    exact ⟨h z, hhz, subset_closure ⟨h.symm, h.symm_apply_apply z⟩⟩
  have hex_int : ∃ d ∈ D₀, (interior (closure (orb d))).Nonempty := by
    by_contra hnone
    push Not at hnone
    have _ : Countable D₀ := hD₀c.to_subtype
    have hdense : Dense (⋂ d : D₀, (closure (orb d.val))ᶜ) :=
      dense_iInter_of_isOpen (fun _ ↦ isClosed_closure.isOpen_compl) (fun d ↦ by
        rw [← interior_eq_empty_iff_dense_compl]
        exact hnone d.val d.property)
    obtain ⟨z, hz⟩ := hdense.nonempty_iff.2 hne
    have hzcov : z ∈ ⋃ d ∈ D₀, closure (orb d) := horb_cov ▸ trivial
    obtain ⟨d, hd, hzd⟩ := mem_iUnion₂.1 hzcov
    exact (mem_iInter.1 hz ⟨d, hd⟩) hzd
  obtain ⟨d, _, hVne⟩ := hex_int
  let O : Set X := orb d
  let V : Set X := interior (closure O)
  have hO_inv : ∀ h : X ≃ₜ X, h '' O = O := by
    intro h
    ext z
    simp only [mem_image, O, orb, mem_ofPred_eq]
    constructor
    · rintro ⟨w, ⟨g, rfl⟩, rfl⟩
      exact ⟨g.trans h, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨h.symm (g d), ⟨g.trans h.symm, rfl⟩, h.apply_symm_apply _⟩
  have hclO_inv : ∀ h : X ≃ₜ X, h '' closure O = closure O := fun h ↦ by
    rw [h.image_closure, hO_inv h]
  let U : Set X := ⋃ h : X ≃ₜ X, h '' V
  have hUo : IsOpen U := isOpen_iUnion fun h ↦ h.isOpenMap _ isOpen_interior
  have hOV : (O ∩ V).Nonempty := by
    obtain ⟨v, hv⟩ := hVne
    obtain ⟨w, hwV, hwO⟩ := mem_closure_iff.1 (interior_subset hv) V isOpen_interior hv
    exact ⟨w, hwO, hwV⟩
  have hOsubU : O ⊆ U := by
    obtain ⟨p, ⟨gp, rfl⟩, hpV⟩ := hOV
    rintro q ⟨gq, rfl⟩
    refine mem_iUnion.2 ⟨gp.symm.trans gq, gp d, hpV, ?_⟩
    simp
  have hUsubclO : U ⊆ closure O := by
    rintro z hz
    obtain ⟨h, w, hwV, rfl⟩ := mem_iUnion.1 hz
    rw [← hclO_inv h]
    exact ⟨w, interior_subset hwV, rfl⟩
  obtain ⟨D₁, hD₁c, hD₁d⟩ := exists_countable_dense O
  obtain ⟨D₂, hD₂c, hD₂d⟩ := exists_countable_dense ((closure O)ᶜ : Set X)
  let D : Set X := (Subtype.val '' D₁) ∪ (Subtype.val '' D₂)
  have hDc : D.Countable := (hD₁c.image _).union (hD₂c.image _)
  have hDd : Dense D := by
    rw [dense_iff_closure_eq]
    have h1 : closure O ⊆ closure (Subtype.val '' D₁) := by
      have hOsub : O ⊆ closure (Subtype.val '' D₁) := by
        intro z hz
        rw [mem_closure_iff]
        intro W hWo hzW
        obtain ⟨⟨w, hwO⟩, hwW, hwD₁⟩ :=
          hD₁d.inter_open_nonempty (Subtype.val ⁻¹' W) (hWo.preimage continuous_subtype_val)
            ⟨⟨z, hz⟩, hzW⟩
        exact ⟨w, hwW, ⟨w, hwO⟩, hwD₁, rfl⟩
      exact closure_minimal hOsub isClosed_closure
    have h2 : (closure O)ᶜ ⊆ closure (Subtype.val '' D₂) := by
      intro z hz
      rw [mem_closure_iff]
      intro W hWo hzW
      obtain ⟨⟨w, hwc⟩, hwW, hwD₂⟩ :=
        hD₂d.inter_open_nonempty (Subtype.val ⁻¹' W) (hWo.preimage continuous_subtype_val)
          ⟨⟨z, hz⟩, hzW⟩
      exact ⟨w, hwW, ⟨w, hwc⟩, hwD₂, rfl⟩
    rw [closure_union]
    exact eq_univ_of_univ_subset (fun z _ ↦ by
      by_cases hz : z ∈ closure O
      · exact Or.inl (h1 hz)
      · exact Or.inr (h2 hz))
  have hclO_sub_O : closure O ⊆ O := by
    intro z hz
    obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out (insert z D) D
      (hDc.insert z) (hDd.mono (subset_insert z D)) hDc hDd
    have hhzD : h z ∈ D := hh ▸ ⟨z, mem_insert z D, rfl⟩
    have hhzcl : h z ∈ closure O := hclO_inv h ▸ ⟨z, hz, rfl⟩
    rcases hhzD with ⟨⟨w, hwO⟩, _, hweq⟩ | ⟨⟨w, hwc⟩, _, hweq⟩
    · have hhzO : h z ∈ O := hweq ▸ hwO
      obtain ⟨g, hg⟩ := hhzO
      exact ⟨g.trans h.symm, by simp [hg]⟩
    · exact (hwc (by rw [show w = h z from hweq]; exact hhzcl)).elim
  have hOeqcl : O = closure O := Subset.antisymm subset_closure hclO_sub_O
  have hOeqU : O = U := Subset.antisymm hOsubU (hUsubclO.trans hclO_sub_O)
  have hOclopen : IsClopen O := ⟨hOeqcl ▸ isClosed_closure, hOeqU ▸ hUo⟩
  have hOuniv : O = univ := hOclopen.eq_univ ⟨d, Homeomorph.refl X, rfl⟩
  have hxO : x ∈ O := hOuniv ▸ trivial
  have hyO : y ∈ O := hOuniv ▸ trivial
  obtain ⟨gx, hgx⟩ := hxO
  obtain ⟨gy, hgy⟩ := hyO
  exact ⟨gx.symm.trans gy, by simp [← hgx, hgy]⟩

/-- Every countable discrete space is linearly orderable (using the order induced from `ℕ`). -/
theorem discrete_countable_linearlyOrderable [DiscreteTopology X] [Countable X] :
    ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder := by
  classical
  let f : X → ℕ := fun x ↦ (exists_injective_nat X).choose x
  have hf : Injective f := (exists_injective_nat X).choose_spec
  let o : LinearOrder X := LinearOrder.lift' f hf
  refine ⟨o, ?_⟩
  let _ : LinearOrder X := o
  refine ⟨?_⟩
  rw [DiscreteTopology.eq_bot (α := X)]
  refine le_antisymm bot_le ?_
  -- Every singleton `{x}` is open in `Preorder.topology X` because `f : X ↪ ℕ` makes every
  -- nonempty set have a minimum and every bounded-above set finite (hence have a maximum).
  let _ : TopologicalSpace X := Preorder.topology X
  have _ : OrderTopology X := ⟨rfl⟩
  have hsingle : ∀ x : X, IsOpen ({x} : Set X) := by
    intro x
    have hlt_open : IsOpen (Iic x) := by
      by_cases hgt : ∃ y : X, x < y
      · let P : ℕ → Prop := fun k ↦ ∃ y : X, x < y ∧ f y = k
        have hP : ∃ k, P k := let ⟨y, hy⟩ := hgt; ⟨f y, y, hy, rfl⟩
        let k₀ := Nat.find hP
        obtain ⟨s, hxs, hfs⟩ := Nat.find_spec hP
        have heq : Iic x = Iio s := by
          ext z
          simp only [mem_Iic, mem_Iio]
          constructor
          · intro hzx; exact lt_of_le_of_lt hzx hxs
          · intro hzs
            by_contra hlt
            push Not at hlt
            have hle : k₀ ≤ f z := Nat.find_min' hP ⟨z, hlt, rfl⟩
            have hlt' : f z < k₀ := by change f z < Nat.find hP; rw [← hfs]; exact hzs
            exact not_lt_of_ge hle hlt'
        rw [heq]
        exact isOpen_Iio
      · have heq : Iic x = univ := eq_univ_of_forall fun z ↦
          not_lt.1 fun hxz ↦ hgt ⟨z, hxz⟩
        rw [heq]
        exact isOpen_univ
    have hgt_open : IsOpen (Ici x) := by
      by_cases hlt : ∃ y : X, y < x
      · have hfin : ({y : X | y < x}).Finite := by
          refine Set.Finite.of_finite_image (f := f) ?_ hf.injOn
          exact (Set.finite_lt_nat (f x)).subset (by rintro _ ⟨y, hy, rfl⟩; exact hy)
        let S : Finset X := hfin.toFinset
        have hSne : S.Nonempty := hfin.toFinset_nonempty.2 hlt
        let p : X := S.max' hSne
        have hpx : p < x := hfin.mem_toFinset.1 (S.max'_mem hSne)
        have heq : Ici x = Ioi p := by
          ext z
          simp only [mem_Ici, mem_Ioi]
          constructor
          · intro hxz; exact lt_of_lt_of_le hpx hxz
          · intro hpz
            by_contra hzx
            push Not at hzx
            have hzS : z ∈ S := hfin.mem_toFinset.2 hzx
            exact not_le_of_gt hpz (S.le_max' z hzS)
        rw [heq]
        exact isOpen_Ioi
      · have heq : Ici x = univ := eq_univ_of_forall fun z ↦
          not_lt.1 fun hzx ↦ hlt ⟨z, hzx⟩
        rw [heq]
        exact isOpen_univ
    have heq : ({x} : Set X) = Iic x ∩ Ici x := by
      ext z
      simp only [mem_singleton_iff, mem_inter_iff, mem_Iic, mem_Ici]
      exact ⟨fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2⟩
    rw [heq]
    exact hlt_open.inter hgt_open
  intro s _
  have : s = ⋃ x ∈ s, ({x} : Set X) := by ext y; simp
  rw [this]
  exact isOpen_biUnion fun x _ ↦ hsingle x

/-- Helper for `real_open_cover_dimAtMostOne`: build a single integer block's uniform grid. -/
private theorem real_open_cover_block {m : ℕ} (U : Fin m → Set ℝ) (hUo : ∀ i, IsOpen (U i))
    (hUcov : (⋃ i, U i) = univ) (εZ : ℤ → ℝ) (hεZpos : ∀ n : ℤ, 0 < εZ n)
    (hεZlt : ∀ n : ℤ, εZ n < 1 / 4) (n : ℤ) :
    ∃ (N : ℕ) (step : ℝ) (J : Fin (N + 1) → Set ℝ) (c : Fin (N + 1) → Fin m),
      0 < step ∧ step < εZ n / 5 ∧ step < εZ (n + 1) / 5 ∧
      (∀ k, IsOpen (J k)) ∧ (∀ k, J k ⊆ U (c k)) ∧
      (∀ k, J k ⊆ Ioo ((n : ℝ) + εZ n / 2) ((n : ℝ) + 1 - εZ (n + 1) / 2)) ∧
      (Icc ((n : ℝ) + 3 * εZ n / 4) ((n : ℝ) + 1 - 3 * εZ (n + 1) / 4) ⊆ ⋃ k, J k) ∧
      (∀ x : ℝ, {k : Fin (N + 1) | x ∈ J k}.ncard ≤ 2) ∧
      (∀ k : Fin (N + 1), ∀ x ∈ J k, x < (n : ℝ) + 3 * εZ n / 4 + step / 8 → k.val = 0) ∧
      (∀ k : Fin (N + 1), ∀ x ∈ J k,
        (n : ℝ) + 1 - 3 * εZ (n + 1) / 4 - step / 8 < x → k.val = N) := by
  classical
  let a : ℝ := (n : ℝ) + 3 * εZ n / 4
  let b : ℝ := (n : ℝ) + 1 - 3 * εZ (n + 1) / 4
  have hab : a < b := by
    have h1 := hεZlt n
    have h2 := hεZlt (n + 1)
    dsimp [a, b]
    linarith
  have hcov_ab : Icc a b ⊆ ⋃ i, U i := by rw [hUcov]; exact subset_univ _
  obtain ⟨δ, hδpos, hLeb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hUo hcov_ab
  let η : ℝ := min (δ / 3) (min (εZ n / 5) (εZ (n + 1) / 5))
  have hηpos : 0 < η := lt_min (by linarith) (lt_min (by linarith [hεZpos n])
    (by linarith [hεZpos (n + 1)]))
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < η / (b - a) by positivity)
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let step : ℝ := (b - a) / ((N : ℝ) + 1)
  have hstep_pos : 0 < step := by positivity
  have hstep_lt : step < η := by
    have hmul : (1 / ((N : ℝ) + 1)) * (b - a) < (η / (b - a)) * (b - a) :=
      mul_lt_mul_of_pos_right hN (by linarith)
    have hba : (b - a) ≠ 0 := by linarith
    calc step = (1 / ((N : ℝ) + 1)) * (b - a) := by dsimp [step]; ring
      _ < (η / (b - a)) * (b - a) := hmul
      _ = η := div_mul_cancel₀ η hba
  have hstep_δ : step < δ / 3 := hstep_lt.trans_le (min_le_left _ _)
  have hstep_e1 : step < εZ n / 5 :=
    hstep_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hstep_e2 : step < εZ (n + 1) / 5 :=
    hstep_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let J : Fin (N + 1) → Set ℝ := fun k ↦
    Ioo (a + (k.val : ℝ) * step - step / 4) (a + ((k.val : ℝ) + 1) * step + step / 4)
  have hJsubU : ∀ k : Fin (N + 1), ∃ i : Fin m, J k ⊆ U i := by
    intro k
    let mid : ℝ := a + ((k.val : ℝ) + 1 / 2) * step
    have hk_le : (k.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 k.isLt
    have hmul : ((N : ℝ) + 1) * step = b - a := mul_div_cancel₀ _ hNpos.ne'
    have hmid_mem : mid ∈ Icc a b := by
      constructor
      · dsimp [mid]; nlinarith
      · dsimp [mid]; nlinarith
    obtain ⟨i, hi⟩ := hLeb mid hmid_mem
    refine ⟨i, fun x hx ↦ hi ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    simp only [J, mem_Ioo] at hx
    dsimp [mid]
    constructor <;> linarith [hx.1, hx.2, hstep_δ]
  choose c hc using hJsubU
  have hmul : ((N : ℝ) + 1) * step = b - a := mul_div_cancel₀ _ hNpos.ne'
  refine ⟨N, step, J, c, hstep_pos, hstep_e1, hstep_e2, fun _ ↦ isOpen_Ioo, hc,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro k x hx
    simp only [J, mem_Ioo] at hx
    have hk_le : (k.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 k.isLt
    have hk0 : (0 : ℝ) ≤ (k.val : ℝ) * step := by positivity
    have hk1 : ((k.val : ℝ) + 1) * step ≤ b - a := by
      calc ((k.val : ℝ) + 1) * step ≤ ((N : ℝ) + 1) * step :=
            mul_le_mul_of_nonneg_right (by linarith) hstep_pos.le
        _ = b - a := hmul
    constructor <;> dsimp [a, b] at * <;> linarith
  · intro x hx
    rw [mem_iUnion]
    let t : ℝ := (x - a) / (b - a)
    have hx' : a ≤ x ∧ x ≤ b := hx
    have ht0 : 0 ≤ t := div_nonneg (by linarith [hx'.1]) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).2 (by linarith [hx'.2])
    let k0 : ℕ := min N (Nat.floor (t * ((N : ℝ) + 1)))
    have hk0lt : k0 < N + 1 := Nat.lt_succ_of_le (min_le_left _ _)
    refine ⟨⟨k0, hk0lt⟩, ?_⟩
    simp only [J, mem_Ioo]
    have hba : b - a ≠ 0 := by linarith
    have htx : x - a = t * (b - a) := by dsimp [t]; rw [div_mul_cancel₀ _ hba]
    by_cases hle : Nat.floor (t * ((N : ℝ) + 1)) ≤ N
    · have hk0eq : k0 = Nat.floor (t * ((N : ℝ) + 1)) := min_eq_right hle
      have hfl1 : (k0 : ℝ) ≤ t * ((N : ℝ) + 1) := hk0eq ▸ Nat.floor_le (by positivity)
      have hfl2 : t * ((N : ℝ) + 1) < (k0 : ℝ) + 1 := hk0eq ▸ Nat.lt_floor_add_one _
      have h1 : (k0 : ℝ) * step ≤ x - a := by
        calc (k0 : ℝ) * step ≤ (t * ((N : ℝ) + 1)) * step :=
              mul_le_mul_of_nonneg_right hfl1 hstep_pos.le
          _ = t * (((N : ℝ) + 1) * step) := by ring
          _ = x - a := by rw [hmul, htx]
      have h2 : x - a < ((k0 : ℝ) + 1) * step := by
        calc x - a = t * (((N : ℝ) + 1) * step) := by rw [hmul, htx]
          _ = (t * ((N : ℝ) + 1)) * step := by ring
          _ < ((k0 : ℝ) + 1) * step := mul_lt_mul_of_pos_right hfl2 hstep_pos
      constructor <;> linarith
    · have hgt : N < Nat.floor (t * ((N : ℝ) + 1)) := not_le.1 hle
      have hk0eq : k0 = N := min_eq_left hgt.le
      have hfl1 : (N : ℝ) ≤ t * ((N : ℝ) + 1) :=
        le_trans (by exact_mod_cast hgt.le) (Nat.floor_le (by positivity))
      have h1 : (N : ℝ) * step ≤ x - a := by
        calc (N : ℝ) * step ≤ (t * ((N : ℝ) + 1)) * step :=
              mul_le_mul_of_nonneg_right hfl1 hstep_pos.le
          _ = t * (((N : ℝ) + 1) * step) := by ring
          _ = x - a := by rw [hmul, htx]
      rw [hk0eq]
      constructor <;> linarith [hx'.2, hmul]
  · intro x
    have hpair : ∀ k₁ k₂ : Fin (N + 1), x ∈ J k₁ → x ∈ J k₂ →
        (k₁.val : ℝ) < (k₂.val : ℝ) + 2 := by
      intro k₁ k₂ h1 h2
      simp only [J, mem_Ioo] at h1 h2
      have hdiff : ((k₁.val : ℝ) - (k₂.val : ℝ) - 3 / 2) * step < 0 := by linarith
      nlinarith
    by_cases hne : ({k : Fin (N + 1) | x ∈ J k}).Nonempty
    · have hfin : ({k : Fin (N + 1) | x ∈ J k}).Finite := toFinite _
      let S : Finset (Fin (N + 1)) := hfin.toFinset
      have hSne : S.Nonempty := hfin.toFinset_nonempty.2 hne
      let kmin := S.min' hSne
      have hkmin : x ∈ J kmin := hfin.mem_toFinset.1 (S.min'_mem hSne)
      have hsub : {k : Fin (N + 1) | x ∈ J k} ⊆
          {kmin, ⟨min N (kmin.val + 1), Nat.lt_succ_of_le (min_le_left _ _)⟩} := by
        intro k hk
        have hge : kmin.val ≤ k.val := S.min'_le k (hfin.mem_toFinset.2 hk)
        have hlt : (k.val : ℝ) < (kmin.val : ℝ) + 2 := hpair k kmin hk hkmin
        have hltN : k.val < kmin.val + 2 := by exact_mod_cast hlt
        rcases (show k.val = kmin.val ∨ k.val = kmin.val + 1 by omega) with heq | heq
        · exact Or.inl (Fin.ext heq)
        · refine Or.inr (Fin.ext ?_)
          change k.val = min N (kmin.val + 1)
          have hkN : k.val ≤ N := Nat.lt_succ_iff.1 k.isLt
          omega
      exact (ncard_le_ncard hsub (toFinite _)).trans
        ((ncard_insert_le _ _).trans (by simp))
    · rw [not_nonempty_iff_eq_empty.1 hne, ncard_empty]
      exact Nat.zero_le 2
  · intro k x hx hlt
    simp only [J, mem_Ioo] at hx
    by_contra hne0
    have hk1 : (1 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne0
    have : step ≤ (k.val : ℝ) * step := by nlinarith
    dsimp [a] at hx
    linarith
  · intro k x hx hgt
    simp only [J, mem_Ioo] at hx
    by_contra hneN
    have hklt : k.val < N := lt_of_le_of_ne (Nat.lt_succ_iff.1 k.isLt) hneN
    have hk1 : ((k.val : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hklt
    have : ((k.val : ℝ) + 1) * step ≤ (N : ℝ) * step := by nlinarith
    have hNstep : (N : ℝ) * step = b - a - step := by linarith
    dsimp [a, b] at hx hNstep
    linarith

/-- Every open interval cover of `ℝ` (with finitely many open sets) admits an open refinement of
order at most `2`. -/
private theorem real_open_cover_dimAtMostOne {m : ℕ} (U : Fin m → Set ℝ)
    (hUo : ∀ i, IsOpen (U i)) (hUcov : (⋃ i, U i) = univ) :
    ∃ V : Fin m → Set ℝ,
      (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ U i) ∧ (⋃ i, V i) = univ ∧
      (∀ x : ℝ, {i : Fin m | x ∈ V i}.ncard ≤ 2) := by
  classical
  have hchoose_int : ∀ n : ℤ, ∃ i : Fin m, ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 4 ∧
      Ioo ((n : ℝ) - ε) ((n : ℝ) + ε) ⊆ U i := by
    intro n
    have hn : (n : ℝ) ∈ ⋃ i, U i := hUcov ▸ trivial
    obtain ⟨i, hi⟩ := mem_iUnion.1 hn
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hUo i) (n : ℝ) hi
    refine ⟨i, min (δ / 2) (1 / 8), lt_min (by linarith) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun x hx ↦ hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hle : min (δ / 2) (1 / 8) ≤ δ / 2 := min_le_left _ _
    constructor <;> linarith [hx.1, hx.2]
  choose idxZ εZ hεZpos hεZlt hεZsub using hchoose_int
  choose N step J c hstep_pos hstep_e1 hstep_e2 hJo hJsubU hJbounds hJcov hJcard hJleft hJright
    using fun n ↦ real_open_cover_block U hUo hUcov εZ hεZpos hεZlt n
  let K : ℤ → Set ℝ := fun n ↦
    Ioo ((n : ℝ) - 3 * εZ n / 4 - step (n - 1) / 8) ((n : ℝ) + 3 * εZ n / 4 + step n / 8)
  have hKsubU : ∀ n : ℤ, K n ⊆ U (idxZ n) := fun n x hx ↦ by
    apply hεZsub n
    simp only [K, mem_Ioo] at hx
    have h1 := hstep_e2 (n - 1)
    rw [sub_add_cancel] at h1
    have h2 := hstep_e1 n
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hKbounds : ∀ n : ℤ, K n ⊆ Ioo ((n : ℝ) - εZ n) ((n : ℝ) + εZ n) := fun n x hx ↦ by
    simp only [K, mem_Ioo] at hx
    have h1 := hstep_e2 (n - 1)
    rw [sub_add_cancel] at h1
    have h2 := hstep_e1 n
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let V : Fin m → Set ℝ := fun i ↦
    (⋃ (n : ℤ) (_ : idxZ n = i), K n) ∪ (⋃ (n : ℤ) (k : Fin (N n + 1)) (_ : c n k = i), J n k)
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (isOpen_iUnion fun n ↦ isOpen_iUnion fun _ ↦ isOpen_Ioo).union
      (isOpen_iUnion fun n ↦ isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ hJo n k)
  · intro i x hx
    rcases hx with hxK | hxJ
    · obtain ⟨n, rfl, hxn⟩ := mem_iUnion₂.1 hxK
      exact hKsubU n hxn
    · obtain ⟨n, k, rfl, hxk⟩ := by simpa only [mem_iUnion, exists_prop] using hxJ
      exact hJsubU n k hxk
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    let n : ℤ := Int.floor x
    have hn1 : (n : ℝ) ≤ x := Int.floor_le x
    have hn2 : x < (n : ℝ) + 1 := Int.lt_floor_add_one x
    by_cases h1 : x < (n : ℝ) + 3 * εZ n / 4
    · refine ⟨idxZ n, Or.inl (mem_iUnion₂.2 ⟨n, rfl, ?_⟩)⟩
      have := hstep_pos n
      have := hstep_pos (n - 1)
      have := hεZpos n
      exact ⟨by linarith, by linarith⟩
    · by_cases h2 : (n : ℝ) + 1 - 3 * εZ (n + 1) / 4 < x
      · refine ⟨idxZ (n + 1), Or.inl (mem_iUnion₂.2 ⟨n + 1, rfl, ?_⟩)⟩
        have := hstep_pos (n + 1)
        have := hstep_pos n
        have := hεZpos (n + 1)
        have hcast : ((n + 1 : ℤ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        simp only [K, mem_Ioo, add_sub_cancel_right, hcast]
        exact ⟨by linarith, by linarith⟩
      · have hmem : x ∈ Icc ((n : ℝ) + 3 * εZ n / 4) ((n : ℝ) + 1 - 3 * εZ (n + 1) / 4) :=
          ⟨not_lt.1 h1, not_lt.1 h2⟩
        obtain ⟨k, hxk⟩ := mem_iUnion.1 (hJcov n hmem)
        refine ⟨c n k, Or.inr ?_⟩
        simp only [mem_iUnion, exists_prop]
        exact ⟨n, k, rfl, hxk⟩
  · intro x
    -- Every J n k lies inside (n, n + 1), so x belongs to at most one block n's J cells.
    have hJ_int : ∀ (n : ℤ) (k : Fin (N n + 1)), x ∈ J n k → (n : ℝ) < x ∧ x < (n : ℝ) + 1 := by
      intro n k hx
      have hb := hJbounds n k hx
      have := hεZpos n
      have := hεZpos (n + 1)
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hJ_uniq_n : ∀ (n₁ n₂ : ℤ) k₁ k₂, x ∈ J n₁ k₁ → x ∈ J n₂ k₂ → n₁ = n₂ := by
      intro n₁ n₂ k₁ k₂ h1 h2
      have hb1 := hJ_int n₁ k₁ h1
      have hb2 := hJ_int n₂ k₂ h2
      have hlt1 : n₁ < n₂ + 1 := by exact_mod_cast (by linarith : (n₁ : ℝ) < (n₂ : ℝ) + 1)
      have hlt2 : n₂ < n₁ + 1 := by exact_mod_cast (by linarith : (n₂ : ℝ) < (n₁ : ℝ) + 1)
      omega
    have hK_uniq : ∀ n₁ n₂ : ℤ, x ∈ K n₁ → x ∈ K n₂ → n₁ = n₂ := by
      intro n₁ n₂ h1 h2
      have hb1 := hKbounds n₁ h1
      have hb2 := hKbounds n₂ h2
      have he1 := hεZlt n₁
      have he2 := hεZlt n₂
      have hlt1 : n₁ < n₂ + 1 := by
        exact_mod_cast (by linarith [hb1.1, hb1.2, hb2.1, hb2.2] : (n₁ : ℝ) < (n₂ : ℝ) + 1)
      have hlt2 : n₂ < n₁ + 1 := by
        exact_mod_cast (by linarith [hb1.1, hb1.2, hb2.1, hb2.2] : (n₂ : ℝ) < (n₁ : ℝ) + 1)
      omega
    by_cases hxK : ∃ n : ℤ, x ∈ K n
    · obtain ⟨n₀, hn₀⟩ := hxK
      -- If x ∈ K n₀, then x lies in at most ONE J cell total (either J n₀ 0 or J (n₀-1) N)!
      have hJ_at_most_one : ∀ (n₁ n₂ : ℤ) k₁ k₂, x ∈ J n₁ k₁ → x ∈ J n₂ k₂ →
          c n₁ k₁ = c n₂ k₂ := by
        intro n₁ n₂ k₁ k₂ h1 h2
        have hneq : n₁ = n₂ := hJ_uniq_n n₁ n₂ k₁ k₂ h1 h2
        subst hneq
        have hbK := hKbounds n₀ hn₀
        have hbJ := hJbounds n₁ k₁ h1
        have he0 := hεZlt n₀
        have he1 := hεZlt n₁
        have he1' := hεZlt (n₁ + 1)
        have hpos1 := hεZpos n₁
        have hpos1' := hεZpos (n₁ + 1)
        have hrange : n₁ = n₀ ∨ n₁ = n₀ - 1 := by
          have hlt1 : n₁ < n₀ + 1 := by
            exact_mod_cast (by linarith [hbK.1, hbK.2, hbJ.1, hbJ.2] : (n₁ : ℝ) < (n₀ : ℝ) + 1)
          have hlt2 : n₀ - 1 < n₁ + 1 := by
            have : (n₀ : ℝ) - 1 < (n₁ : ℝ) + 1 := by linarith [hbK.1, hbK.2, hbJ.1, hbJ.2]
            exact_mod_cast this
          omega
        rcases hrange with h_eq | h_eq
        · subst h_eq
          have hk1 : k₁.val = 0 := hJleft n₁ k₁ x h1 hn₀.2
          have hk2 : k₂.val = 0 := hJleft n₁ k₂ x h2 hn₀.2
          rw [Fin.ext (hk1.trans hk2.symm)]
        · subst h_eq
          have hcast : ((n₀ - 1 : ℤ) : ℝ) + 1 = (n₀ : ℝ) := by push_cast; ring
          have hgt : ((n₀ - 1 : ℤ) : ℝ) + 1 - 3 * εZ ((n₀ - 1) + 1) / 4 -
              step (n₀ - 1) / 8 < x := by
            rw [hcast, sub_add_cancel]
            exact hn₀.1
          have hk1 : k₁.val = N (n₀ - 1) := hJright (n₀ - 1) k₁ x h1 hgt
          have hk2 : k₂.val = N (n₀ - 1) := hJright (n₀ - 1) k₂ x h2 hgt
          rw [Fin.ext (hk1.trans hk2.symm)]
      by_cases hxJ : ∃ (n : ℤ) (k : Fin (N n + 1)), x ∈ J n k
      · obtain ⟨n₁, k₁, hk₁⟩ := hxJ
        have hsub : {i : Fin m | x ∈ V i} ⊆ {idxZ n₀, c n₁ k₁} := by
          intro i hi
          rcases hi with hiK | hiJ
          · obtain ⟨n, rfl, hxn⟩ := mem_iUnion₂.1 hiK
            exact Or.inl (congrArg idxZ (hK_uniq n n₀ hxn hn₀))
          · obtain ⟨n, k, rfl, hxk⟩ := by simpa only [mem_iUnion, exists_prop] using hiJ
            exact Or.inr (hJ_at_most_one n n₁ k k₁ hxk hk₁)
        exact (ncard_le_ncard hsub (toFinite _)).trans ((ncard_insert_le _ _).trans (by simp))
      · have hsub : {i : Fin m | x ∈ V i} ⊆ {idxZ n₀} := by
          intro i hi
          rcases hi with hiK | hiJ
          · obtain ⟨n, rfl, hxn⟩ := mem_iUnion₂.1 hiK
            exact congrArg idxZ (hK_uniq n n₀ hxn hn₀)
          · obtain ⟨n, k, _, hxk⟩ := by simpa only [mem_iUnion, exists_prop] using hiJ
            exact absurd ⟨n, k, hxk⟩ hxJ
        exact (ncard_le_ncard hsub (toFinite _)).trans (by simp)
    · by_cases hxJ : ∃ (n : ℤ) (k : Fin (N n + 1)), x ∈ J n k
      · obtain ⟨n₁, k₁, hk₁⟩ := hxJ
        have hsub : {i : Fin m | x ∈ V i} ⊆ c n₁ '' {k : Fin (N n₁ + 1) | x ∈ J n₁ k} := by
          intro i hi
          rcases hi with hiK | hiJ
          · obtain ⟨n, _, hxn⟩ := mem_iUnion₂.1 hiK
            exact absurd ⟨n, hxn⟩ hxK
          · obtain ⟨n, k, rfl, hxk⟩ := by simpa only [mem_iUnion, exists_prop] using hiJ
            have hneq : n = n₁ := hJ_uniq_n n n₁ k k₁ hxk hk₁
            subst hneq
            exact ⟨k, hxk, rfl⟩
        exact (ncard_le_ncard hsub (toFinite _)).trans
          ((ncard_image_le (toFinite _)).trans (hJcard n₁ x))
      · have hemp : {i : Fin m | x ∈ V i} = ∅ := by
          ext i
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro (hiK | hiJ)
          · obtain ⟨n, _, hxn⟩ := mem_iUnion₂.1 hiK
            exact hxK ⟨n, hxn⟩
          · obtain ⟨n, k, _, hxk⟩ := by simpa only [mem_iUnion, exists_prop] using hiJ
            exact hxJ ⟨n, k, hxk⟩
        rw [hemp, ncard_empty]
        exact Nat.zero_le 2

/-- Every nonempty open connected subset of `ℝ` is homeomorphic to `ℝ`. -/
private theorem nonempty_homeomorph_real_of_isOpen_isPreconnected {W : Set ℝ} (hWo : IsOpen W)
    (hWc : IsPreconnected W) (hWne : W.Nonempty) : Nonempty (W ≃ₜ ℝ) := by
  have hord : W.OrdConnected := hWc.ordConnected
  by_cases hbl : BddBelow W <;> by_cases hbu : BddAbove W
  · let a := sInf W
    let b := sSup W
    have hW_eq : W = Ioo a b := by
      ext x
      constructor
      · intro hx
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hWo x hx
        have h1 : x - ε / 2 ∈ W := hball (by
          rw [Metric.mem_ball, Real.dist_eq, show x - ε / 2 - x = -(ε / 2) by ring, abs_neg,
            abs_of_pos (by linarith)]
          linarith)
        have h2 : x + ε / 2 ∈ W := hball (by
          rw [Metric.mem_ball, Real.dist_eq, show x + ε / 2 - x = ε / 2 by ring,
            abs_of_pos (by linarith)]
          linarith)
        exact ⟨lt_of_le_of_lt (csInf_le hbl h1) (by linarith),
          lt_of_lt_of_le (by linarith) (le_csSup hbu h2)⟩
      · rintro ⟨hx1, hx2⟩
        obtain ⟨u, huW, hux⟩ := exists_lt_of_csInf_lt hWne hx1
        obtain ⟨v, hvW, hxv⟩ := exists_lt_of_lt_csSup hWne hx2
        exact hord.out huW hvW ⟨hux.le, hxv.le⟩
    have hab : a < b := by
      obtain ⟨x, hx⟩ := hWne
      rw [hW_eq] at hx
      exact hx.1.trans hx.2
    let e1 : W ≃ₜ Ioo a b := Homeomorph.setCongr hW_eq
    let e2 : Ioo a b ≃ₜ Ioo (0 : ℝ) 1 :=
      { toFun := fun x ↦ ⟨(x.val - a) / (b - a),
          div_pos (sub_pos.2 x.property.1) (sub_pos.2 hab),
          (div_lt_one (sub_pos.2 hab)).2 (sub_lt_sub_right x.property.2 a)⟩
        invFun := fun y ↦ ⟨a + (b - a) * y.val,
          by nlinarith [y.property.1], by nlinarith [y.property.2]⟩
        left_inv := fun x ↦ Subtype.ext (by
          have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
          field_simp [hba]; ring)
        right_inv := fun y ↦ Subtype.ext (by
          have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
          field_simp [hba]; ring)
        continuous_toFun := ((continuous_subtype_val.sub continuous_const).div_const _).subtype_mk _
        continuous_invFun :=
          (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _ }
    let e3 : Ioo (0 : ℝ) 1 ≃ₜ ℝ :=
      { toFun := fun y ↦ Real.log (y.val / (1 - y.val))
        invFun := fun t ↦ ⟨Real.exp t / (1 + Real.exp t),
          div_pos (Real.exp_pos t) (by linarith [Real.exp_pos t]),
          (div_lt_one (by linarith [Real.exp_pos t])).2 (by linarith)⟩
        left_inv := fun y ↦ Subtype.ext (by
          dsimp only
          have hy0 : 0 < y.val := y.property.1
          have hy1 : 0 < 1 - y.val := sub_pos.2 y.property.2
          have hpos : 0 < y.val / (1 - y.val) := div_pos hy0 hy1
          rw [Real.exp_log hpos]
          field_simp [hy1.ne']
          ring)
        right_inv := fun t ↦ by
          dsimp only
          have hexp : 0 < Real.exp t := Real.exp_pos t
          have h1 : 1 - Real.exp t / (1 + Real.exp t) = 1 / (1 + Real.exp t) := by
            field_simp [show 1 + Real.exp t ≠ 0 by linarith]; ring
          rw [h1]
          have h2 : (Real.exp t / (1 + Real.exp t)) / (1 / (1 + Real.exp t)) = Real.exp t := by
            field_simp [show 1 + Real.exp t ≠ 0 by linarith]
          rw [h2, Real.log_exp]
        continuous_toFun := (continuous_subtype_val.div
          (continuous_const.sub continuous_subtype_val)
          (fun z : Ioo (0 : ℝ) 1 ↦ (sub_pos.2 z.property.2).ne')).log
          (fun z : Ioo (0 : ℝ) 1 ↦ (div_pos z.property.1 (sub_pos.2 z.property.2)).ne')
        continuous_invFun := (Real.continuous_exp.div (continuous_const.add Real.continuous_exp)
          (fun t ↦ by change 1 + Real.exp t ≠ 0; linarith [Real.exp_pos t])).subtype_mk _ }
    exact ⟨(e1.trans e2).trans e3⟩
  · let a := sInf W
    have hW_eq : W = Ioi a := by
      ext x
      constructor
      · intro hx
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hWo x hx
        have h1 : x - ε / 2 ∈ W := hball (by
          rw [Metric.mem_ball, Real.dist_eq, show x - ε / 2 - x = -(ε / 2) by ring, abs_neg,
            abs_of_pos (by linarith)]
          linarith)
        exact lt_of_le_of_lt (csInf_le hbl h1) (by linarith)
      · intro hx
        obtain ⟨u, huW, hux⟩ := exists_lt_of_csInf_lt hWne hx
        have hnotub : ¬x ∈ upperBounds W := fun h ↦ hbu ⟨x, h⟩
        rw [mem_upperBounds] at hnotub
        push Not at hnotub
        obtain ⟨v, hvW, hxv⟩ := hnotub
        exact hord.out huW hvW ⟨hux.le, hxv.le⟩
    let e1 : W ≃ₜ Ioi a := Homeomorph.setCongr hW_eq
    let e2 : Ioi a ≃ₜ ℝ :=
      { toFun := fun x ↦ Real.log (x.val - a)
        invFun := fun t ↦ ⟨a + Real.exp t, by change a < a + Real.exp t; linarith [Real.exp_pos t]⟩
        left_inv := fun x ↦ Subtype.ext (by
          dsimp only; rw [Real.exp_log (sub_pos.2 x.property)]; ring)
        right_inv := fun t ↦ by simp [Real.log_exp]
        continuous_toFun := (continuous_subtype_val.sub continuous_const).log
          (fun x : Ioi a ↦ (sub_pos.2 x.property).ne')
        continuous_invFun := (continuous_const.add Real.continuous_exp).subtype_mk
          (fun t ↦ by change a < a + Real.exp t; linarith [Real.exp_pos t]) }
    exact ⟨e1.trans e2⟩
  · let b := sSup W
    have hW_eq : W = Iio b := by
      ext x
      constructor
      · intro hx
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hWo x hx
        have h2 : x + ε / 2 ∈ W := hball (by
          rw [Metric.mem_ball, Real.dist_eq, show x + ε / 2 - x = ε / 2 by ring,
            abs_of_pos (by linarith)]
          linarith)
        exact lt_of_lt_of_le (by linarith) (le_csSup hbu h2)
      · intro hx
        obtain ⟨v, hvW, hxv⟩ := exists_lt_of_lt_csSup hWne hx
        have hnotlb : ¬x ∈ lowerBounds W := fun h ↦ hbl ⟨x, h⟩
        rw [mem_lowerBounds] at hnotlb
        push Not at hnotlb
        obtain ⟨u, huW, hux⟩ := hnotlb
        exact hord.out huW hvW ⟨hux.le, hxv.le⟩
    let e1 : W ≃ₜ Iio b := Homeomorph.setCongr hW_eq
    let e2 : Iio b ≃ₜ ℝ :=
      { toFun := fun x ↦ Real.log (b - x.val)
        invFun := fun t ↦ ⟨b - Real.exp t, by change b - Real.exp t < b; linarith [Real.exp_pos t]⟩
        left_inv := fun x ↦ Subtype.ext (by
          dsimp only; rw [Real.exp_log (sub_pos.2 x.property)]; ring)
        right_inv := fun t ↦ by simp [Real.log_exp]
        continuous_toFun := (continuous_const.sub continuous_subtype_val).log
          (fun x : Iio b ↦ (sub_pos.2 x.property).ne')
        continuous_invFun := (continuous_const.sub Real.continuous_exp).subtype_mk
          (fun t ↦ by change b - Real.exp t < b; linarith [Real.exp_pos t]) }
    exact ⟨e1.trans e2⟩
  · have hW_eq : W = univ := hWc.eq_univ_of_unbounded hbl hbu
    exact ⟨(Homeomorph.setCongr hW_eq).trans (Homeomorph.Set.univ ℝ)⟩

/-- Every space embeddable in the real line has covering dimension at most `1`. -/
theorem embeddableInRealLine_dimAtMostOne [EmbeddableInRealLine X] : DimAtMostOneSpace X := by
  classical
  obtain ⟨f, hf⟩ := EmbeddableInRealLine.out (X := X)
  refine ⟨fun m U hUo hUcov ↦ ?_⟩
  have hpre : ∀ i : Fin m, ∃ W : Set ℝ, IsOpen W ∧ f ⁻¹' W = U i := fun i ↦
    hf.isInducing.isOpen_iff.1 (hUo i)
  choose W hWo hWpre using hpre
  let Ω : Set ℝ := ⋃ i, W i
  have hΩo : IsOpen Ω := isOpen_iUnion hWo
  have hfsubΩ : ∀ x : X, f x ∈ Ω := fun x ↦ by
    have hx : x ∈ ⋃ i, U i := hUcov ▸ trivial
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    have hxi : x ∈ f ⁻¹' W i := hWpre i ▸ hi
    exact mem_iUnion.2 ⟨i, hxi⟩
  -- Refine W on each connected component C of Ω (every component of Ω is open and ≃ₜ ℝ).
  let compSet : Set (Set ℝ) := {C | ∃ t ∈ Ω, C = connectedComponentIn Ω t}
  have hcomp_ref : ∀ C ∈ compSet, ∃ V : Fin m → Set ℝ,
      (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ W i ∩ C) ∧ (⋃ i, V i) = C ∧
      (∀ t : ℝ, {i : Fin m | t ∈ V i}.ncard ≤ 2) := by
    rintro C ⟨t₀, ht₀, rfl⟩
    have hCo : IsOpen (connectedComponentIn Ω t₀) := hΩo.connectedComponentIn
    have hCc : IsPreconnected (connectedComponentIn Ω t₀) := isPreconnected_connectedComponentIn
    have hCne : (connectedComponentIn Ω t₀).Nonempty := ⟨t₀, mem_connectedComponentIn ht₀⟩
    obtain ⟨e⟩ := nonempty_homeomorph_real_of_isOpen_isPreconnected hCo hCc hCne
    let U' : Fin m → Set ℝ := fun i ↦ e.symm ⁻¹' (Subtype.val ⁻¹' W i)
    have hU'o : ∀ i, IsOpen (U' i) := fun i ↦
      ((hWo i).preimage continuous_subtype_val).preimage e.symm.continuous
    have hU'cov : (⋃ i, U' i) = univ := by
      ext r
      simp only [mem_iUnion, mem_univ, iff_true, U', mem_preimage]
      have hmem : (e.symm r).val ∈ Ω := connectedComponentIn_subset Ω t₀ (e.symm r).property
      exact mem_iUnion.1 hmem
    obtain ⟨V', hV'o, hV'sub, hV'cov, hV'card⟩ := real_open_cover_dimAtMostOne U' hU'o hU'cov
    let V : Fin m → Set ℝ := fun i ↦ Subtype.val '' (e ⁻¹' V' i)
    refine ⟨V, ?_, ?_, ?_, ?_⟩
    · intro i
      exact hCo.isOpenMap_subtype_val _ ((hV'o i).preimage e.continuous)
    · intro i x hx
      obtain ⟨y, hy, rfl⟩ := hx
      have hy' : y.val ∈ W i := by
        have hmem : e y ∈ U' i := hV'sub i hy
        simpa [U'] using hmem
      exact ⟨hy', y.property⟩
    · ext x
      simp only [mem_iUnion, V, mem_image, mem_preimage]
      constructor
      · rintro ⟨i, y, _, rfl⟩
        exact y.property
      · intro hx
        have hmem : e ⟨x, hx⟩ ∈ ⋃ i, V' i := hV'cov ▸ trivial
        obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
        exact ⟨i, ⟨x, hx⟩, hi, rfl⟩
    · intro t
      by_cases ht : t ∈ connectedComponentIn Ω t₀
      · have hsub : {i : Fin m | t ∈ V i} ⊆ {i : Fin m | e ⟨t, ht⟩ ∈ V' i} := by
          intro i hi
          obtain ⟨y, hy, hyval⟩ := hi
          have hyeq : y = ⟨t, ht⟩ := Subtype.ext hyval
          exact hyeq ▸ hy
        exact (ncard_le_ncard hsub (toFinite _)).trans (hV'card (e ⟨t, ht⟩))
      · have hemp : {i : Fin m | t ∈ V i} = ∅ := by
          ext i
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨y, _, rfl⟩
          exact ht y.property
        rw [hemp, ncard_empty]
        exact Nat.zero_le 2
  let Vcomp : (C : compSet) → Fin m → Set ℝ := fun C ↦ (hcomp_ref C.val C.property).choose
  have hVcomp_spec : ∀ C : compSet,
      (∀ i, IsOpen (Vcomp C i)) ∧ (∀ i, Vcomp C i ⊆ W i ∩ C.val) ∧
      (⋃ i, Vcomp C i) = C.val ∧ (∀ t : ℝ, {i : Fin m | t ∈ Vcomp C i}.ncard ≤ 2) :=
    fun C ↦ (hcomp_ref C.val C.property).choose_spec
  let Vℝ : Fin m → Set ℝ := fun i ↦ ⋃ C : compSet, Vcomp C i
  let V : Fin m → Set X := fun i ↦ f ⁻¹' Vℝ i
  refine ⟨V, fun i ↦ (isOpen_iUnion fun C ↦ (hVcomp_spec C).1 i).preimage hf.continuous, ?_, ?_, ?_⟩
  · intro i x hx
    rw [← hWpre i]
    obtain ⟨C, hC⟩ := mem_iUnion.1 hx
    exact ((hVcomp_spec C).2.1 i hC).1
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true, V, Vℝ, mem_preimage]
    let C₀ : compSet := ⟨connectedComponentIn Ω (f x), f x, hfsubΩ x, rfl⟩
    have hmem : f x ∈ ⋃ i, Vcomp C₀ i :=
      (hVcomp_spec C₀).2.2.1.symm ▸ mem_connectedComponentIn (hfsubΩ x)
    obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
    exact ⟨i, C₀, hi⟩
  · intro x
    let C₀ : compSet := ⟨connectedComponentIn Ω (f x), f x, hfsubΩ x, rfl⟩
    have hsub : {i : Fin m | x ∈ V i} ⊆ {i : Fin m | f x ∈ Vcomp C₀ i} := by
      intro i hi
      obtain ⟨C, hC⟩ := mem_iUnion.1 hi
      have hfxC : f x ∈ C.val := ((hVcomp_spec C).2.1 i hC).2
      obtain ⟨t, htΩ, hCeq⟩ := C.property
      have hCeq0 : C = C₀ := Subtype.ext (by
        rw [hCeq] at hfxC ⊢
        exact connectedComponentIn_eq hfxC)
      exact hCeq0 ▸ hC
    exact (ncard_le_ncard hsub (toFinite _)).trans ((hVcomp_spec C₀).2.2.2 (f x))

/-- Helper: a connected linearly ordered topological space is Dedekind complete. -/
private theorem exists_isLUB_of_preconnected_orderTopology [LinearOrder X] [OrderTopology X]
    [PreconnectedSpace X] {s : Set X} (hsne : s.Nonempty) (hsbdd : BddAbove s) :
    ∃ m : X, IsLUB s m := by
  by_contra hno
  push Not at hno
  let L : Set X := {x : X | ∃ y ∈ s, x < y}
  let R : Set X := {x : X | ∀ y ∈ s, y < x}
  have hLo : IsOpen L := by
    have heq : L = ⋃ y ∈ s, Iio y := by ext x; simp [L]
    rw [heq]
    exact isOpen_biUnion fun _ _ ↦ isOpen_Iio
  have hRo : IsOpen R := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hnotlub : ¬IsLUB s x := hno x
    have hub : x ∈ upperBounds s := fun y hy ↦ (hx y hy).le
    rw [IsLUB, IsLeast, mem_lowerBounds] at hnotlub
    push Not at hnotlub
    obtain ⟨z, hzub, hzx⟩ := hnotlub hub
    have hz_lt : z < x := hzx
    have hIoi : Ioi z ⊆ R := fun w hw y hy ↦ lt_of_le_of_lt (hzub hy) hw
    exact Filter.mem_of_superset (isOpen_Ioi.mem_nhds hz_lt) hIoi
  have hLne : L.Nonempty := by
    obtain ⟨y, hy⟩ := hsne
    by_cases hmax : ∀ z ∈ s, z ≤ y
    · exact absurd ⟨hmax, fun b hb ↦ hb hy⟩ (hno y)
    · push Not at hmax
      obtain ⟨z, hz, hyz⟩ := hmax
      exact ⟨y, z, hz, hyz⟩
  have hRne : R.Nonempty := by
    obtain ⟨u, hu⟩ := hsbdd
    by_cases hmem : u ∈ s
    · exact absurd ⟨hu, fun b hb ↦ hb hmem⟩ (hno u)
    · exact ⟨u, fun y hy ↦ lt_of_le_of_ne (hu hy) (fun heq ↦ hmem (heq ▸ hy))⟩
  have hdisj : Disjoint L R := Set.disjoint_left.2 fun x ⟨y, hy, hxy⟩ hR ↦
    lt_asymm hxy (hR y hy)
  have hcov : L ∪ R = univ := by
    ext x
    simp only [mem_union, mem_univ, iff_true]
    by_cases hx : x ∈ R
    · exact Or.inr hx
    · left
      simp only [R, mem_ofPred_eq, not_forall, not_lt] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      rcases lt_or_eq_of_le hyx with hlt | rfl
      · exact ⟨y, hy, hlt⟩
      · by_cases hmax : ∀ z ∈ s, z ≤ x
        · exact absurd ⟨hmax, fun b hb ↦ hb hy⟩ (hno x)
        · push Not at hmax
          obtain ⟨z, hz, hxz⟩ := hmax
          exact ⟨z, hz, hxz⟩
  have hclopen : IsClopen L :=
    ⟨by
      have : L = Rᶜ := by
        ext x
        exact ⟨fun hx hxR ↦ Set.disjoint_left.1 hdisj hx hxR, fun hxR ↦ by
          have hx := (hcov ▸ mem_univ x : x ∈ L ∪ R)
          exact hx.resolve_right hxR⟩
      rw [this]
      exact hRo.isClosed_compl, hLo⟩
  have hLuniv : L = univ := hclopen.eq_univ hLne
  obtain ⟨r, hr⟩ := hRne
  exact Set.disjoint_left.1 hdisj (hLuniv ▸ mem_univ r) hr

/-- Helper: `t ↦ t / (1 + |t|)` maps `ℝ` strictly monotonically into `(-1, 1)` with `ℚ` dense. -/
private noncomputable def realSquash (t : ℝ) : ℝ := t / (1 + |t|)

private theorem realSquash_bounds (t : ℝ) : -1 < realSquash t ∧ realSquash t < 1 := by
  have hpos : 0 < 1 + |t| := by positivity
  dsimp [realSquash]
  constructor
  · rw [lt_div_iff₀ hpos]
    have := neg_abs_le t
    linarith
  · rw [div_lt_iff₀ hpos]
    have := le_abs_self t
    linarith

private theorem realSquash_strictMono : StrictMono realSquash := by
  intro a b hab
  have ha : 0 < 1 + |a| := by positivity
  have hb : 0 < 1 + |b| := by positivity
  dsimp [realSquash]
  rw [div_lt_div_iff₀ ha hb]
  rcases le_or_gt 0 a with ha0 | ha0
  · have hb0 : 0 ≤ b := ha0.trans hab.le
    rw [abs_of_nonneg ha0, abs_of_nonneg hb0]
    nlinarith
  · rcases le_or_gt 0 b with hb0 | hb0
    · rw [abs_of_neg ha0, abs_of_nonneg hb0]
      nlinarith
    · rw [abs_of_neg ha0, abs_of_neg hb0]
      nlinarith

private theorem realSquash_rat_dense {u v : ℝ} (hu : -1 < u) (huv : u < v) (hv : v < 1) :
    ∃ q : ℚ, u < realSquash (q : ℝ) ∧ realSquash (q : ℝ) < v := by
  let inv : ℝ → ℝ := fun y ↦ y / (1 - |y|)
  have hinv_eq : ∀ y : ℝ, -1 < y → y < 1 → realSquash (inv y) = y := fun y hy1 hy2 ↦ by
    have h1 : 0 < 1 - |y| := by rw [sub_pos, abs_lt]; exact ⟨hy1, hy2⟩
    dsimp [realSquash, inv]
    rw [abs_div, abs_of_pos h1]
    have hsum : 1 + |y| / (1 - |y|) = 1 / (1 - |y|) := by field_simp [h1.ne']; ring
    rw [hsum]
    field_simp [h1.ne']
  have hinv_lt : inv u < inv v := by
    by_contra hle
    push Not at hle
    have := realSquash_strictMono.monotone hle
    rw [hinv_eq u hu (huv.trans hv), hinv_eq v (hu.trans huv) hv] at this
    linarith
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hinv_lt
  refine ⟨q, ?_, ?_⟩
  · have := realSquash_strictMono hq1
    rwa [hinv_eq u hu (huv.trans hv)] at this
  · have := realSquash_strictMono hq2
    rwa [hinv_eq v (hu.trans huv) hv] at this

/-- Helper: every connected separable linearly ordered topological space is order-isomorphic to a
convex (order-connected) subset of `ℝ`. -/
private theorem connected_linearlyOrderable_separable_exists_ordConnected_homeo
    [PreconnectedSpace X] [SeparableSpace X]
    (hlo : ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder) :
    ∃ S : Set ℝ, S.OrdConnected ∧ Nonempty (X ≃ₜ S) := by
  classical
  obtain ⟨o, ho⟩ := hlo
  let _ : LinearOrder X := o
  have _ : OrderTopology X := ho
  by_cases hsub : Subsingleton X
  · by_cases hne : Nonempty X
    · obtain ⟨x₀⟩ := hne
      refine ⟨{(0 : ℝ)}, ordConnected_singleton, ⟨{
        toFun := fun _ ↦ ⟨0, rfl⟩
        invFun := fun _ ↦ x₀
        left_inv := fun x ↦ Subsingleton.elim _ _
        right_inv := fun y ↦ Subtype.ext y.property.symm
        continuous_toFun := continuous_const
        continuous_invFun := continuous_const }⟩⟩
    · have : IsEmpty X := not_nonempty_iff.1 hne
      refine ⟨∅, ordConnected_empty, ⟨{
        toFun := isEmptyElim
        invFun := fun y ↦ y.property.elim
        left_inv := isEmptyElim
        right_inv := fun y ↦ y.property.elim
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }⟩⟩
  · have _ : Nontrivial X := not_subsingleton_iff_nontrivial.1 hsub
    have _ : DenselyOrdered X := ⟨fun a b hab ↦ by
      by_contra hno
      push Not at hno
      have hdisj : Disjoint (Iic a) (Ici b) := Set.disjoint_left.2 fun z hza hzb ↦
        not_le_of_gt hab (hzb.trans hza)
      have hcov : Iic a ∪ Ici b = univ := by
        ext z
        simp only [mem_union, mem_Iic, mem_Ici, mem_univ, iff_true]
        rcases le_or_gt z a with hza | haz
        · exact Or.inl hza
        · exact Or.inr (hno z haz)
      have hclopen : IsClopen (Iic a) :=
        ⟨isClosed_Iic, by
          have heq : Iic a = (Ici b)ᶜ := by
            ext z
            exact ⟨fun hz hzb ↦ Set.disjoint_left.1 hdisj hz hzb, fun hzb ↦
              (hcov ▸ mem_univ z : z ∈ Iic a ∪ Ici b).resolve_right hzb⟩
          rw [heq]
          exact isClosed_Ici.isOpen_compl⟩
      have huniv : Iic a = univ := hclopen.eq_univ ⟨a, le_rfl⟩
      have hba : b ∈ Iic a := huniv ▸ mem_univ b
      exact not_le_of_gt hab hba⟩
    obtain ⟨D, hDc, hDd⟩ := exists_countable_dense X
    let D' : Set X := {d ∈ D | (∃ a : X, a < d) ∧ (∃ b : X, d < b)}
    have hD'c : Countable D' := (hDc.mono (show D' ⊆ D from fun _ h ↦ h.1)).to_subtype
    have hD'dense_btwn : ∀ {x y : X}, x < y → ∃ d : D', x < d.val ∧ d.val < y := by
      intro x y hxy
      obtain ⟨z, hxz, hzy⟩ := exists_between hxy
      obtain ⟨d, ⟨hdx, hdy⟩, hdD⟩ := hDd.inter_open_nonempty (Ioo x y) isOpen_Ioo ⟨z, hxz, hzy⟩
      exact ⟨⟨d, hdD, ⟨x, hdx⟩, ⟨y, hdy⟩⟩, hdx, hdy⟩
    have _ : DenselyOrdered D' := ⟨fun a b hab ↦ by
      obtain ⟨d, h1, h2⟩ := hD'dense_btwn (show a.val < b.val from hab)
      exact ⟨d, h1, h2⟩⟩
    have _ : NoMinOrder D' := ⟨fun a ↦ by
      obtain ⟨x, hx⟩ := a.property.2.1
      obtain ⟨d, _, h2⟩ := hD'dense_btwn hx
      exact ⟨d, h2⟩⟩
    have _ : NoMaxOrder D' := ⟨fun a ↦ by
      obtain ⟨y, hy⟩ := a.property.2.2
      obtain ⟨d, h1, _⟩ := hD'dense_btwn hy
      exact ⟨d, h1⟩⟩
    have _ : Nonempty D' := by
      obtain ⟨x, y, hxy⟩ := exists_pair_lt X
      obtain ⟨d, _, _⟩ := hD'dense_btwn hxy
      exact ⟨d⟩
    obtain ⟨eQ⟩ := Order.iso_of_countable_dense (α := D') (β := ℚ)
    let g : D' → ℝ := fun d ↦ realSquash (eQ d : ℝ)
    have hg_mono : StrictMono g := fun a b hab ↦
      realSquash_strictMono (Rat.cast_strictMono (eQ.strictMono hab))
    have hg_range : ∀ d : D', -1 < g d ∧ g d < 1 := fun d ↦ realSquash_bounds _
    let φ : X → ℝ := fun x ↦
      if h : (∃ d : D', d.val < x) then sSup (g '' {d : D' | d.val < x}) else -1
    have hφ_eq_g : ∀ d : D', φ d.val = g d := fun d ↦ by
      obtain ⟨d₀, hd₀⟩ := exists_lt d
      have hex : ∃ a : D', a.val < d.val := ⟨d₀, hd₀⟩
      simp only [φ, hex, ↓reduceDIte]
      apply le_antisymm
      · refine csSup_le ⟨g d₀, d₀, hd₀, rfl⟩ ?_
        rintro _ ⟨a, ha, rfl⟩
        exact (hg_mono ha).le
      · by_contra hlt
        push Not at hlt
        have hb : BddAbove (g '' {a : D' | a.val < d.val}) :=
          ⟨1, by rintro _ ⟨a, _, rfl⟩; exact (hg_range a).2.le⟩
        have hlo : -1 < sSup (g '' {a : D' | a.val < d.val}) :=
          lt_of_lt_of_le (hg_range d₀).1 (le_csSup hb ⟨d₀, hd₀, rfl⟩)
        obtain ⟨q, hq1, hq2⟩ := realSquash_rat_dense hlo hlt (hg_range d).2
        let a : D' := eQ.symm q
        have hga : g a = realSquash (q : ℝ) := by simp [g, a]
        have had : a < d := hg_mono.lt_iff_lt.1 (hga.symm ▸ hq2)
        have hle : g a ≤ sSup (g '' {a : D' | a.val < d.val}) := le_csSup hb ⟨a, had, rfl⟩
        linarith
    have hφ_mono : StrictMono φ := by
      intro x y hxy
      obtain ⟨d₁, hx1, h1y⟩ := hD'dense_btwn hxy
      obtain ⟨d₂, h12, h2y⟩ := hD'dense_btwn h1y
      have hφx : φ x ≤ g d₁ := by
        by_cases hx : ∃ d : D', d.val < x
        · simp only [φ, hx, ↓reduceDIte]
          obtain ⟨d₀, hd₀⟩ := hx
          refine csSup_le ⟨g d₀, d₀, hd₀, rfl⟩ ?_
          rintro _ ⟨a, ha, rfl⟩
          exact (hg_mono (show a < d₁ from ha.trans hx1)).le
        · simp only [φ, hx, ↓reduceDIte]
          exact (hg_range d₁).1.le
      have hφy : g d₂ ≤ φ y := by
        have hy : ∃ d : D', d.val < y := ⟨d₂, h2y⟩
        simp only [φ, hy, ↓reduceDIte]
        have hb : BddAbove (g '' {a : D' | a.val < y}) :=
          ⟨1, by rintro _ ⟨a, _, rfl⟩; exact (hg_range a).2.le⟩
        exact le_csSup hb ⟨d₂, h2y, rfl⟩
      exact lt_of_le_of_lt hφx (lt_of_lt_of_le (hg_mono (show d₁ < d₂ from h12)) hφy)
    let S : Set ℝ := range φ
    have hSord : S.OrdConnected := by
      refine ⟨?_⟩
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ t ⟨hxt, hty⟩
      rcases eq_or_lt_of_le hxt with rfl | hxt'
      · exact ⟨x, rfl⟩
      rcases eq_or_lt_of_le hty with rfl | hty'
      · exact ⟨y, rfl⟩
      have hφx_ge : -1 ≤ φ x := by
        by_cases hx : ∃ d : D', d.val < x
        · simp only [φ, hx, ↓reduceDIte]
          obtain ⟨d₀, hd₀⟩ := hx
          exact le_trans (hg_range d₀).1.le (le_csSup
            ⟨1, by rintro _ ⟨a, _, rfl⟩; exact (hg_range a).2.le⟩ ⟨d₀, hd₀, rfl⟩)
        · simp only [φ, hx, ↓reduceDIte]; rfl
      have hφy_le : φ y ≤ 1 := by
        by_cases hy : ∃ d : D', d.val < y
        · simp only [φ, hy, ↓reduceDIte]
          obtain ⟨d₀, hd₀⟩ := hy
          exact csSup_le ⟨g d₀, d₀, hd₀, rfl⟩ (by rintro _ ⟨a, _, rfl⟩; exact (hg_range a).2.le)
        · simp only [φ, hy, ↓reduceDIte]; norm_num
      have ht_lo : -1 < t := by linarith
      have ht_hi : t < 1 := by linarith
      let A : Set X := {z : X | φ z ≤ t}
      have hAne : A.Nonempty := ⟨x, hxt⟩
      have hAbdd : BddAbove A := ⟨y, fun z hz ↦ hφ_mono.le_iff_le.1 (hz.trans hty)⟩
      obtain ⟨m, hm⟩ := exists_isLUB_of_preconnected_orderTopology hAne hAbdd
      refine ⟨m, le_antisymm ?_ ?_⟩
      · by_contra hgt
        push Not at hgt
        let u : ℝ := min (φ m) ((t + 1) / 2)
        have htu : t < u := lt_min hgt (by linarith)
        have hu1 : u < 1 := (min_le_right _ _).trans_lt (by linarith)
        obtain ⟨q, hq1, hq2⟩ := realSquash_rat_dense ht_lo htu hu1
        let d : D' := eQ.symm q
        have hgd : φ d.val = realSquash (q : ℝ) := (hφ_eq_g d).trans (by simp [g, d])
        have hdm : d.val < m :=
          hφ_mono.lt_iff_lt.1 (hgd.symm ▸ (hq2.trans_le (min_le_left _ _)))
        have hnotub : ¬d.val ∈ upperBounds A := fun hub ↦ not_le_of_gt hdm (hm.2 hub)
        rw [mem_upperBounds] at hnotub
        push Not at hnotub
        obtain ⟨z, hzA, hdz⟩ := hnotub
        have : φ d.val < φ z := hφ_mono hdz
        linarith [show φ z ≤ t from hzA]
      · by_contra hlt
        push Not at hlt
        let v : ℝ := max (φ m) ((t - 1) / 2)
        have hvt : v < t := max_lt hlt (by linarith)
        have hv1 : -1 < v := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        obtain ⟨q, hq1, hq2⟩ := realSquash_rat_dense hv1 hvt ht_hi
        let d : D' := eQ.symm q
        have hgd : φ d.val = realSquash (q : ℝ) := (hφ_eq_g d).trans (by simp [g, d])
        have hdA : d.val ∈ A := (hgd.symm ▸ hq2).le
        have hmd : d.val ≤ m := hm.1 hdA
        have : φ d.val ≤ φ m := hφ_mono.monotone hmd
        have hmv : φ m ≤ v := le_max_left _ _
        linarith
    let e : X ≃o S :=
      { toFun := fun x ↦ ⟨φ x, x, rfl⟩
        invFun := fun y ↦ y.property.choose
        left_inv := fun x ↦ hφ_mono.injective (⟨φ x, x, rfl⟩ : S).property.choose_spec
        right_inv := fun y ↦ Subtype.ext y.property.choose_spec
        map_rel_iff' := fun {a b} ↦ hφ_mono.le_iff_le }
    have _ : OrderTopology S := orderTopology_of_ordConnected (t := S)
    exact ⟨S, hSord, ⟨e.toHomeomorph⟩⟩

/-- Every connected separable linearly orderable space embeds into the real line. -/
theorem connected_linearlyOrderable_separable_embeddableInRealLine
    [PreconnectedSpace X] [SeparableSpace X]
    (hlo : ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder) :
    EmbeddableInRealLine X := by
  obtain ⟨S, _, ⟨e⟩⟩ := connected_linearlyOrderable_separable_exists_ordConnected_homeo hlo
  exact ⟨Subtype.val ∘ e, Topology.IsEmbedding.subtypeVal.comp e.isEmbedding⟩

/-- Every nonempty connected separable linearly orderable space is contractible. -/
theorem connected_nonempty_linearlyOrderable_separable_contractible
    [Nonempty X] [PreconnectedSpace X] [SeparableSpace X]
    (hlo : ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder) :
    ContractibleSpace X := by
  obtain ⟨S, hSord, ⟨e⟩⟩ := connected_linearlyOrderable_separable_exists_ordConnected_homeo hlo
  have hSconv : Convex ℝ S := hSord.convex
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hSne : S.Nonempty := ⟨(e x₀).val, (e x₀).property⟩
  have hScontr : ContractibleSpace S := hSconv.contractibleSpace hSne
  exact (Homeomorph.contractibleSpace_iff e).2 hScontr

end TopologyByExample.PolishSpaces
