/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CompactnessVariants
public import Mathlib.Topology.Bases
public import LeanPool.TopologyByExample.Theorems.PerfectMetacompact

/-!
# Spaces associated to almost disjoint families

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology TopologicalSpace Filter

namespace TopologyByExample

/-- The naturals together with one additional point for each member of a family of subsets. -/
inductive PsiSpace (𝒜 : Set (Set ℕ))
  /-- An isolated natural-number point. -/
  | nat (n : ℕ)
  /-- The point attached to a member of the family. -/
  | point (A : 𝒜)

namespace PsiSpace

variable {𝒜 : Set (Set ℕ)}

/-- Every family space contains the natural point zero. -/
instance nonempty : Nonempty (PsiSpace 𝒜) := ⟨nat 0⟩

/-- Open sets contain a cofinite tail of every family member whose added point they contain. -/
instance : TopologicalSpace (PsiSpace 𝒜) where
  IsOpen U := ∀ A : 𝒜, point A ∈ U → (A.val \ nat ⁻¹' U).Finite
  isOpen_univ := by simp
  isOpen_inter U V hU hV := by
    intro A hA
    simpa only [preimage_inter, sdiff_inter] using (hU A hA.1).union (hV A hA.2)
  isOpen_sUnion S hS := by
    intro A hA
    obtain ⟨U, hUS, hAU⟩ := hA
    apply (hS U hUS A hAU).subset
    intro n hn
    exact ⟨hn.1, fun h => hn.2 ⟨U, hUS, h⟩⟩

/-- The defining criterion for openness. -/
theorem isOpen_iff {U : Set (PsiSpace 𝒜)} :
    IsOpen U ↔ ∀ A : 𝒜, point A ∈ U → (A.val \ nat ⁻¹' U).Finite := Iff.rfl

/-- Natural-number points are isolated. -/
theorem isOpen_singleton_nat (n : ℕ) : IsOpen ({nat n} : Set (PsiSpace 𝒜)) := by
  intro A hA
  simp at hA

/-- A basic neighbourhood of an added point, after omitting finitely many natural points. -/
def basic (A : 𝒜) (F : Finset ℕ) : Set (PsiSpace 𝒜) :=
  {point A} ∪ nat '' (A.val \ (F : Set ℕ))

/-- The added point belongs to each of its basic neighbourhoods. -/
theorem mem_basic (A : 𝒜) (F : Finset ℕ) : point A ∈ basic A F :=
  Or.inl rfl

/-- No other added point belongs to a basic neighbourhood. -/
theorem inr_mem_basic_iff {A B : 𝒜} {F : Finset ℕ} :
    point B ∈ basic A F ↔ B = A := by
  simp [basic]

/-- The natural points in a basic neighbourhood are precisely the specified tail. -/
theorem inl_mem_basic_iff {A : 𝒜} {F : Finset ℕ} {n : ℕ} :
    nat n ∈ basic A F ↔ n ∈ A.val ∧ n ∉ F := by
  simp [basic]

/-- Basic neighbourhoods are open, without any almost-disjointness assumption. -/
theorem isOpen_basic (A : 𝒜) (F : Finset ℕ) : IsOpen (basic A F) := by
  intro B hB
  have hBA := inr_mem_basic_iff.mp hB
  subst B
  apply F.finite_toSet.subset
  intro n hn
  by_contra hnF
  exact hn.2 (inl_mem_basic_iff.mpr ⟨hn.1, hnF⟩)

/-- Every open neighbourhood of an added point contains a basic neighbourhood. -/
theorem exists_basic_subset {A : 𝒜} {U : Set (PsiSpace 𝒜)}
    (hU : IsOpen U) (hA : point A ∈ U) : ∃ F : Finset ℕ, basic A F ⊆ U := by
  classical
  let F := (hU A hA).toFinset
  refine ⟨F, ?_⟩
  intro x hx
  rcases hx with hx | ⟨n, hn, rfl⟩
  · simpa only [mem_singleton_iff.mp hx] using hA
  · by_contra hnu
    exact hn.2 (by simpa [F] using (show n ∈ A.val \ nat ⁻¹' U from ⟨hn.1, hnu⟩))

/-- Every singleton is closed in the family space. -/
instance t1Space : T1Space (PsiSpace 𝒜) := by
  constructor
  intro x
  apply isOpen_compl_iff.mp
  cases x with
  | nat n =>
    intro A hA
    apply (finite_singleton n).subset
    intro m hm
    simpa using not_not.mp hm.2
  | point B =>
    intro A hA
    convert finite_empty (α := ℕ) using 1
    ext n
    simp

/-- If every family member is infinite, the natural-number points are dense. -/
theorem denseRange_nat (h𝒜 : ∀ A ∈ 𝒜, A.Infinite) :
    DenseRange (nat : ℕ → PsiSpace 𝒜) := by
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨x, hx⟩ := hne
  cases x with
  | nat n => exact ⟨nat n, hx, ⟨n, rfl⟩⟩
  | point A =>
    obtain ⟨n, hnA, hn⟩ := (h𝒜 A.val A.property).exists_notMem_finite (hU A hx)
    have hnu : nat n ∈ U := by
      by_contra h
      exact hn ⟨hnA, h⟩
    exact ⟨nat n, hnu, ⟨n, rfl⟩⟩

/-- An infinite-member family space is separable. -/
theorem separableSpace (h𝒜 : ∀ A ∈ 𝒜, A.Infinite) : SeparableSpace (PsiSpace 𝒜) :=
  SeparableSpace.of_denseRange nat (denseRange_nat h𝒜)

/-- Almost-disjoint family members have disjoint basic neighbourhoods. -/
theorem disjoint_basic_of_finite_inter {A B : 𝒜} (hAB : A ≠ B)
    (hfin : (A.val ∩ B.val).Finite) :
    Disjoint (basic A hfin.toFinset) (basic B ∅) := by
  classical
  apply Set.disjoint_left.mpr
  intro x hx hy
  cases x with
  | nat n =>
    have hnA := inl_mem_basic_iff.mp hx
    have hnB := inl_mem_basic_iff.mp hy
    exact hnA.2 (by simpa using (show n ∈ A.val ∩ B.val from ⟨hnA.1, hnB.1⟩))
  | point C =>
    exact hAB ((inr_mem_basic_iff.mp hx).symm.trans (inr_mem_basic_iff.mp hy))

/-- An almost-disjoint family produces a Hausdorff space. -/
theorem t2Space (h𝒜 : 𝒜.Pairwise fun A B => (A ∩ B).Finite) : T2Space (PsiSpace 𝒜) := by
  classical
  constructor
  intro x y hxy
  cases x with
  | nat n =>
    cases y with
    | nat m =>
      exact ⟨{nat n}, {nat m}, isOpen_singleton_nat n, isOpen_singleton_nat m,
        rfl, rfl, disjoint_singleton.mpr hxy⟩
    | point A =>
      refine ⟨{nat n}, basic A {n}, isOpen_singleton_nat n, isOpen_basic A {n},
        rfl, mem_basic A {n}, ?_⟩
      exact disjoint_singleton_left.mpr (by simp [inl_mem_basic_iff])
  | point A =>
    cases y with
    | nat n =>
      refine ⟨basic A {n}, {nat n}, isOpen_basic A {n}, isOpen_singleton_nat n,
        mem_basic A {n}, rfl, ?_⟩
      exact disjoint_singleton_right.mpr (by simp [inl_mem_basic_iff])
    | point B =>
      have hAB : A ≠ B := fun h => hxy (congrArg point h)
      have hfin := h𝒜 A.property B.property (fun h => hAB (Subtype.ext h))
      exact ⟨basic A hfin.toFinset, basic B ∅, isOpen_basic A _, isOpen_basic B _,
        mem_basic A _, mem_basic B _, disjoint_basic_of_finite_inter hAB hfin⟩

/-- A neighbourhood of an added point contains one of its finite-tail basic sets. -/
theorem mem_nhds_point_iff {A : 𝒜} {U : Set (PsiSpace 𝒜)} :
    U ∈ 𝓝 (point A) ↔ ∃ F : Finset ℕ, basic A F ⊆ U := by
  constructor
  · intro hU
    obtain ⟨V, hVU, hV, hAV⟩ := mem_nhds_iff.mp hU
    obtain ⟨F, hF⟩ := exists_basic_subset hV hAV
    exact ⟨F, hF.trans hVU⟩
  · rintro ⟨F, hF⟩
    exact mem_of_superset ((isOpen_basic A F).mem_nhds (mem_basic A F)) hF

/-- The finite-tail sets are a countable neighbourhood basis at an added point. -/
theorem nhds_point_hasBasis (A : 𝒜) :
    (𝓝 (point A)).HasBasis (fun _ : Finset ℕ => True) (basic A) := by
  constructor
  intro U
  simp only [mem_nhds_point_iff, true_and]

/-- Every family space is first countable. -/
instance firstCountableTopology : FirstCountableTopology (PsiSpace 𝒜) where
  nhds_generated_countable x := by
    cases x with
    | nat n =>
      rw [(isOpen_singleton_iff_nhds_eq_pure _).mp (isOpen_singleton_nat n)]
      infer_instance
    | point A => exact (nhds_point_hasBasis A).isCountablyGenerated

/-- The cofinite filter on a tail converges to its attached point. -/
theorem tendsto_nat_cofinite (A : 𝒜) (F : Finset ℕ) :
    Tendsto (fun n : (A.val \ (F : Set ℕ) : Set ℕ) => nat n.val) cofinite (𝓝 (point A)) := by
  classical
  apply tendsto_def.mpr
  intro U hU
  obtain ⟨G, hG⟩ := mem_nhds_point_iff.mp hU
  apply mem_cofinite.mpr
  apply (G.finite_toSet.preimage Subtype.val_injective.injOn).subset
  intro n hn
  by_contra hnG
  exact hn (hG (inl_mem_basic_iff.mpr ⟨n.property.1, hnG⟩))

/-- Every basic neighbourhood of an added point is compact. -/
theorem isCompact_basic (A : 𝒜) (F : Finset ℕ) : IsCompact (basic A F) := by
  have h := (tendsto_nat_cofinite A F).isCompact_insert_range_of_cofinite
  convert h using 1
  ext x
  simp [basic, Set.mem_range, Set.mem_image]

/-- Every family space has a compact neighbourhood at each point. -/
instance weaklyLocallyCompactSpace : WeaklyLocallyCompactSpace (PsiSpace 𝒜) where
  exists_compact_mem_nhds x := by
    cases x with
    | nat n => exact ⟨{nat n}, isCompact_singleton,
        (isOpen_singleton_nat n).mem_nhds rfl⟩
    | point A => exact ⟨basic A ∅, isCompact_basic A ∅,
        (isOpen_basic A ∅).mem_nhds (mem_basic A ∅)⟩

/-- Under almost-disjointness, the compact basic neighbourhoods are clopen. -/
theorem isClopen_basic (h𝒜 : 𝒜.Pairwise fun A B => (A ∩ B).Finite)
    (A : 𝒜) (F : Finset ℕ) : IsClopen (basic A F) := by
  let := t2Space h𝒜
  exact ⟨(isCompact_basic A F).isClosed, isOpen_basic A F⟩

/-- Almost-disjoint family spaces are zero-dimensional. -/
theorem zeroDimensionalSpace (h𝒜 : 𝒜.Pairwise fun A B => (A ∩ B).Finite) :
    ZeroDimensionalSpace (PsiSpace 𝒜) := by
  rw [zeroDimensionalSpace_iff_nhds_hasBasis_isClopen]
  intro x
  refine ⟨fun U => ⟨fun hU => ?_, ?_⟩⟩
  · cases x with
    | nat n =>
      exact ⟨{nat n}, ⟨⟨isClosed_singleton, isOpen_singleton_nat n⟩, rfl⟩,
        singleton_subset_iff.mpr (mem_of_mem_nhds hU)⟩
    | point A =>
      obtain ⟨F, hF⟩ := mem_nhds_point_iff.mp hU
      exact ⟨basic A F, ⟨isClopen_basic h𝒜 A F, mem_basic A F⟩, hF⟩
  · rintro ⟨V, ⟨hV, hxV⟩, hVU⟩
    exact mem_of_superset (hV.isOpen.mem_nhds hxV) hVU

/-- Every subset of the added-point set is closed. -/
theorem isClosed_image_point (S : Set 𝒜) : IsClosed (point '' S) := by
  apply isOpen_compl_iff.mp
  intro A hA
  convert finite_empty (α := ℕ) using 1
  ext n
  simp

/-- The added points form a closed discrete subspace. -/
theorem isClosedEmbedding_point [TopologicalSpace 𝒜] [DiscreteTopology 𝒜] :
    IsClosedEmbedding (point : 𝒜 → PsiSpace 𝒜) :=
  .of_continuous_injective_isClosedMap continuous_of_discreteTopology
    (fun _ _ h => point.inj h) (fun S _ => isClosed_image_point S)

/-- The subset consisting of all the added points. -/
def addedPoints : Set (PsiSpace 𝒜) := range point

/-- The added-point set is closed. -/
theorem isClosed_addedPoints : IsClosed (addedPoints (𝒜 := 𝒜)) := by
  simpa only [image_univ, addedPoints] using isClosed_image_point (𝒜 := 𝒜) univ

/-- The subspace of added points has the discrete topology. -/
instance discreteTopology_addedPoints : DiscreteTopology (addedPoints (𝒜 := 𝒜)) := by
  let : TopologicalSpace 𝒜 := ⊥
  let : DiscreteTopology 𝒜 := ⟨rfl⟩
  exact isDiscrete_iff_discreteTopology.mp isClosedEmbedding_point.isInducing.isDiscrete_range

/-- Only the natural points lie outside the added-point set. -/
theorem countable_compl_addedPoints : (addedPoints (𝒜 := 𝒜))ᶜ.Countable := by
  have he : (addedPoints (𝒜 := 𝒜))ᶜ = range nat := by
    ext x
    cases x <;> simp [addedPoints]
  rw [he]
  exact countable_range _

/-- Every family space is countably metacompact. -/
instance countablyMetacompactSpace : CountablyMetacompactSpace (PsiSpace 𝒜) :=
  countablyMetacompactSpace_of_closed_discrete_countable_compl isClosed_addedPoints
    (isDiscrete_iff_discreteTopology.mpr inferInstance) countable_compl_addedPoints

/-- Every nonempty subset of a family space has an isolated point. -/
instance scatteredSpace : ScatteredSpace (PsiSpace 𝒜) := by
  refine ⟨fun s hs => eq_empty_iff_forall_notMem.mpr fun z hz => ?_⟩
  have hnat (n : ℕ) (hn : nat n ∈ s) : False := by
    obtain ⟨y, ⟨hy, _⟩, hne⟩ := accPt_iff_nhds.mp (hs _ hn) _
      ((isOpen_singleton_nat n).mem_nhds rfl)
    exact hne hy
  cases z with
  | nat n => exact hnat n hz
  | point A =>
    obtain ⟨y, ⟨hy, hys⟩, hne⟩ := accPt_iff_nhds.mp (hs _ hz) _
      ((isOpen_basic A ∅).mem_nhds (mem_basic A ∅))
    cases y with
    | nat n => exact hnat n hys
    | point B => exact hne (congrArg point (inr_mem_basic_iff.mp hy))

end PsiSpace
end TopologyByExample
