/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.DisjointCubes
public import LeanPool.TopologyByExample.Spaces.RigidDendrite
public import LeanPool.TopologyByExample.Theorems.PolishSpacesBrouwerDim
public import LeanPool.TopologyByExample.Theorems.PolishSpacesClassic1
public import LeanPool.TopologyByExample.Theorems.PolishSpacesClassic2
public import LeanPool.TopologyByExample.Theorems.PolishSpacesClassic3
public import LeanPool.TopologyByExample.Theorems.PolishSpacesCompactDim
public import LeanPool.TopologyByExample.Theorems.PolishSpacesOperators
public import LeanPool.TopologyByExample.Theorems.PolishSpacesOrderDim
public import LeanPool.TopologyByExample.Theorems.PolishSpacesZeroDimChar

/-!
# Glue theorems and cross-module corollaries for the Polish spaces study

This file supplies small cross-module corollaries combining the exclusion, dimension, and
example modules of the Polish spaces study:

* Unconditional discrete-conclusion wrappers for rigidity and subsingleton theorems so
  canonical implication records require no extra nonemptiness conditions.
* Every scattered `T₁` rigid space is discrete (`scattered_t1_rigid_discrete`).
* Non-finite-dimensionality, non-`dim ≤ 1`, and non-CDH of `DisjointCubes` and `CompactCubes`.
* Finite-dimensionality and non-`dim ≤ 1` for `ClosedHalfPlane`, `HyperbolicRegion`, and
  `RationalTangentDisc`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Function

namespace TopologyByExample.PolishSpaces

universe u

/-! ### Unconditional discrete-conclusion wrappers -/

/-- A connected Hausdorff punctiform space that is not nowhere locally compact is discrete
(in fact a subsingleton). -/
theorem connected_t2_punctiform_not_nowhereLocallyCompact_discrete
    {X : Type u} [TopologicalSpace X] [PreconnectedSpace X] [T2Space X] [PunctiformSpace X]
    (hnlc : ¬NowhereLocallyCompactSpace X) : DiscreteTopology X := by
  have _ : Subsingleton X :=
    connected_t2_punctiform_not_nowhereLocallyCompact_subsingleton hnlc
  infer_instance

/-- A connected compact homogeneous subspace of `ℝ` is discrete (in fact a subsingleton). -/
theorem connected_compact_homogeneous_embeddableInRealLine_discrete
    {X : Type u} [TopologicalSpace X] [PreconnectedSpace X] [CompactSpace X]
    [HomogeneousSpace X] [EmbeddableInRealLine X] : DiscreteTopology X := by
  have _ : Subsingleton X := connected_compact_homogeneous_embeddableInRealLine_subsingleton
  infer_instance

/-- A compact zero-dimensional second-countable `T₁` rigid space with no isolated points is
empty (hence discrete). -/
theorem compact_zeroDimensional_secondCountable_t1_noIsolatedPoint_rigid_discrete
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [ZeroDimensionalSpace X]
    [SecondCountableTopology X] [T1Space X] [RigidSpace X]
    (hnoiso : ¬HasIsolatedPoint X) : DiscreteTopology X := by
  by_cases hne : Nonempty X
  · exact absurd ‹RigidSpace X›
      (compact_zeroDimensional_secondCountable_t1_noIsolatedPoint_not_rigid hnoiso)
  · have _ : IsEmpty X := not_nonempty_iff.1 hne
    infer_instance

/-- A nowhere locally compact zero-dimensional Polish rigid space is empty (hence discrete). -/
theorem nowhereLocallyCompact_zeroDimensional_polish_rigid_discrete
    {X : Type u} [TopologicalSpace X] [IsCompletelyMetrizableSpace X] [SeparableSpace X]
    [ZeroDimensionalSpace X] [NowhereLocallyCompactSpace X] [RigidSpace X] :
    DiscreteTopology X := by
  by_cases hne : Nonempty X
  · exact absurd ‹RigidSpace X› nowhereLocallyCompact_zeroDimensional_polish_not_rigid
  · have _ : IsEmpty X := not_nonempty_iff.1 hne
    infer_instance

private theorem exists_isolated_in_of_scattered {X : Type u} [TopologicalSpace X]
    [ScatteredSpace X] {s : Set X} (hs : s.Nonempty) :
    ∃ x ∈ s, ∃ U : Set X, IsOpen U ∧ U ∩ s = {x} := by
  by_contra hnone
  push Not at hnone
  have hpp : Preperfect s := by
    intro x hx
    rw [accPt_iff_nhds]
    intro V hV
    obtain ⟨U, hUs, hUo, hxU⟩ := mem_nhds_iff.1 hV
    have hne : U ∩ s ≠ {x} := hnone x hx U hUo
    have hsub : {x} ⊆ U ∩ s := singleton_subset_iff.2 ⟨hxU, hx⟩
    have hssub : ({x} : Set X) ⊂ U ∩ s := ssubset_iff_subset_ne.2 ⟨hsub, hne.symm⟩
    obtain ⟨y, ⟨hyU, hys⟩, hyne⟩ := exists_of_ssubset hssub
    exact ⟨y, ⟨hUs hyU, hys⟩, hyne⟩
  exact hs.ne_empty (ScatteredSpace.eq_empty_of_preperfect s hpp)

/-- Every scattered `T₁` rigid space has at most one point, hence is discrete. -/
theorem scattered_t1_rigid_discrete
    {X : Type u} [TopologicalSpace X] [ScatteredSpace X] [T1Space X] [RigidSpace X] :
    DiscreteTopology X := by
  have hsub : Subsingleton X := by
    by_contra hnot
    have _ : Nontrivial X := not_subsingleton_iff_nontrivial.1 hnot
    obtain ⟨x₀, _, U₀, hU₀o, hU₀eq⟩ := exists_isolated_in_of_scattered (s := (univ : Set X))
      univ_nonempty
    have hx₀open : IsOpen ({x₀} : Set X) := by
      rw [← hU₀eq, inter_univ]
      exact hU₀o
    have hne1 : (({x₀}ᶜ : Set X)).Nonempty := by
      obtain ⟨y, hy⟩ := exists_ne x₀
      exact ⟨y, hy⟩
    obtain ⟨x₁, hx₁ne, U₁, hU₁o, hU₁eq⟩ := exists_isolated_in_of_scattered hne1
    rw [mem_compl_iff, mem_singleton_iff] at hx₁ne
    have hx₁open : IsOpen ({x₁} : Set X) := by
      have hEq : U₁ \ {x₀} = {x₁} := by simpa [sdiff_eq] using hU₁eq
      rw [← hEq]
      exact hU₁o.sdiff isClosed_singleton
    classical
    let e : X ≃ X := Equiv.swap x₀ x₁
    have hcont : Continuous e := by
      rw [continuous_def]
      intro U hUo
      have heq : e ⁻¹' U = (U \ ({x₀, x₁} : Set X)) ∪
          (if x₁ ∈ U then {x₀} else ∅) ∪ (if x₀ ∈ U then {x₁} else ∅) := by
        ext z
        by_cases hz0 : z = x₀
        · subst hz0
          simp [e, Equiv.swap_apply_left, Ne.symm hx₁ne]
        · by_cases hz1 : z = x₁
          · subst hz1
            simp [e, Equiv.swap_apply_right, hx₁ne]
          · simp [e, Equiv.swap_apply_of_ne_of_ne hz0 hz1, hz0, hz1]
      rw [heq]
      refine ((hUo.sdiff (isClosed_singleton.union isClosed_singleton)).union ?_).union ?_
      · split_ifs <;> [exact hx₀open; exact isOpen_empty]
      · split_ifs <;> [exact hx₁open; exact isOpen_empty]
    let h : X ≃ₜ X :=
      { toEquiv := e
        continuous_toFun := hcont
        continuous_invFun := by
          have : e.symm = e := Equiv.symm_swap x₀ x₁
          simpa [this] using hcont }
    have hid : h = Homeomorph.refl X := RigidSpace.out h
    have hx : h x₀ = x₀ := by rw [hid]; rfl
    have hx' : h x₀ = x₁ := Equiv.swap_apply_left x₀ x₁
    exact hx₁ne (hx'.symm.trans hx)
  infer_instance

/-! ### Non-finite-dimensionality and non-CDH of `DisjointCubes` and `CompactCubes` -/

/-- `DisjointCubes` is not finite-dimensional. -/
theorem disjointCubes_not_finiteDimensional : ¬FiniteDimensionalSpace DisjointCubes := by
  rintro ⟨n, hn⟩
  exact not_coveringDimLe_fin_unitInterval n
    (coveringDimLe_of_isClosedEmbedding (DisjointCubes.isClosedEmbedding_cube n) hn)

/-- `DisjointCubes` does not have covering dimension at most `1`. -/
theorem disjointCubes_not_dimAtMostOne : ¬DimAtMostOneSpace DisjointCubes :=
  fun h ↦ disjointCubes_not_finiteDimensional ⟨1, h.out⟩

/-- `CompactCubes` is not finite-dimensional. -/
theorem compactCubes_not_finiteDimensional : ¬FiniteDimensionalSpace CompactCubes := by
  rintro ⟨n, hn⟩
  exact not_coveringDimLe_fin_unitInterval n
    (coveringDimLe_of_isClosedEmbedding (CompactCubes.isClosedEmbedding_cube n) hn)

/-- `CompactCubes` does not have covering dimension at most `1`. -/
theorem compactCubes_not_dimAtMostOne : ¬DimAtMostOneSpace CompactCubes :=
  fun h ↦ compactCubes_not_finiteDimensional ⟨1, h.out⟩

private theorem cube_puncture_isPreconnected {n : ℕ} (hn : 2 ≤ n) (p : Fin n → unitInterval) :
    IsPreconnected ({p}ᶜ : Set (Fin n → unitInterval)) := by
  let c : Fin n → unitInterval := fun i ↦ if (p i : ℝ) < (1 / 2 : ℝ) then 1 else 0
  have hc_ne : ∀ i, c i ≠ p i := by
    intro i hEq
    dsimp [c] at hEq
    split_ifs at hEq with hlt
    · have : (1 : ℝ) = (p i : ℝ) := congrArg Subtype.val hEq
      linarith
    · have : (0 : ℝ) = (p i : ℝ) := congrArg Subtype.val hEq
      linarith
  have hc_mem : c ∈ ({p}ᶜ : Set (Fin n → unitInterval)) := by
    intro hEq
    have i0 : Fin n := ⟨0, by omega⟩
    exact hc_ne i0 (congrFun hEq i0)
  have hjoin : ∀ a ∈ ({p}ᶜ : Set (Fin n → unitInterval)),
      JoinedIn ({p}ᶜ : Set (Fin n → unitInterval)) a c := by
    intro a ha
    have hne : ∃ i : Fin n, a i ≠ p i := by
      by_contra hall
      push Not at hall
      exact ha (funext hall)
    obtain ⟨i₀, hi₀⟩ := hne
    obtain ⟨j₀, hj₀⟩ : ∃ j : Fin n, j ≠ i₀ := by
      by_cases h0 : i₀.val = 0
      · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
    let m : Fin n → unitInterval := Function.update c i₀ (a i₀)
    have hseg1 : JoinedIn ({p}ᶜ : Set (Fin n → unitInterval)) a m := by
      let γ : unitInterval → (Fin n → unitInterval) := fun t k ↦
        ⟨(1 - (t : ℝ)) * (a k : ℝ) + (t : ℝ) * (m k : ℝ), by
          constructor <;>
            nlinarith [t.property.1, t.property.2, (a k).property.1, (a k).property.2,
              (m k).property.1, (m k).property.2]⟩
      refine ⟨⟨⟨γ, continuous_pi fun k ↦ Continuous.subtype_mk (by fun_prop) _⟩, ?_, ?_⟩, ?_⟩
      · ext k; simp [γ]
      · ext k; simp [γ]
      · intro t hEq
        have hk : (γ t i₀ : ℝ) = (p i₀ : ℝ) := congrArg (fun f ↦ (f i₀ : ℝ)) hEq
        have hmi : m i₀ = a i₀ := Function.update_self i₀ (a i₀) c
        simp only [γ, hmi] at hk
        apply hi₀
        ext
        linarith
    have hseg2 : JoinedIn ({p}ᶜ : Set (Fin n → unitInterval)) m c := by
      let γ : unitInterval → (Fin n → unitInterval) := fun t k ↦
        ⟨(1 - (t : ℝ)) * (m k : ℝ) + (t : ℝ) * (c k : ℝ), by
          constructor <;>
            nlinarith [t.property.1, t.property.2, (m k).property.1, (m k).property.2,
              (c k).property.1, (c k).property.2]⟩
      refine ⟨⟨⟨γ, continuous_pi fun k ↦ Continuous.subtype_mk (by fun_prop) _⟩, ?_, ?_⟩, ?_⟩
      · ext k; simp [γ]
      · ext k; simp [γ]
      · intro t hEq
        have hk : (γ t j₀ : ℝ) = (p j₀ : ℝ) := congrArg (fun f ↦ (f j₀ : ℝ)) hEq
        have hmj : m j₀ = c j₀ := Function.update_of_ne hj₀ (a i₀) c
        simp only [γ, hmj] at hk
        apply hc_ne j₀
        ext
        linarith
    exact hseg1.trans hseg2
  have hpc : IsPathConnected ({p}ᶜ : Set (Fin n → unitInterval)) :=
    ⟨c, hc_mem, fun _ ha ↦ (hjoin _ ha).symm⟩
  exact (IsPathConnected.isConnected hpc).isPreconnected

private theorem unitInterval_cutPoint_iff (t : unitInterval) :
    ¬IsPreconnected ({t}ᶜ : Set unitInterval) ↔ t ≠ 0 ∧ t ≠ 1 := by
  constructor
  · intro hnot
    refine ⟨?_, ?_⟩
    · rintro rfl
      apply hnot
      have heq : ({(0 : unitInterval)}ᶜ : Set unitInterval) = Set.Ioi (0 : unitInterval) := by
        ext x
        simp only [mem_compl_iff, mem_singleton_iff, mem_Ioi]
        exact ⟨fun h ↦ lt_of_le_of_ne x.property.1 (fun h' ↦ h h'.symm),
          fun h ↦ ne_of_gt h⟩
      rw [heq]
      exact isPreconnected_Ioi
    · rintro rfl
      apply hnot
      have heq : ({(1 : unitInterval)}ᶜ : Set unitInterval) = Set.Iio (1 : unitInterval) := by
        ext x
        simp only [mem_compl_iff, mem_singleton_iff, mem_Iio]
        exact ⟨fun h ↦ lt_of_le_of_ne x.property.2 (fun h' ↦ h h'),
          fun h ↦ ne_of_lt h⟩
      rw [heq]
      exact isPreconnected_Iio
  · rintro ⟨h0, h1⟩ hpc
    have hlt0 : (0 : unitInterval) < t := lt_of_le_of_ne t.property.1 (Ne.symm h0)
    have hlt1 : t < (1 : unitInterval) := lt_of_le_of_ne t.property.2 h1
    have hsub := hpc (Set.Iio t) (Set.Ioi t) isOpen_Iio isOpen_Ioi
      (fun x hx ↦ lt_or_gt_of_ne (Subtype.coe_ne_coe.2 hx))
      ⟨0, h0.symm, hlt0⟩ ⟨1, h1.symm, hlt1⟩
    obtain ⟨x, _, hxlt, hxgt⟩ := hsub
    exact lt_asymm hxlt hxgt

private theorem homeomorph_image_connectedComponent {X : Type*} [TopologicalSpace X]
    (h : X ≃ₜ X) (x : X) :
    h '' connectedComponent x = connectedComponent (h x) := by
  apply Subset.antisymm
  · exact (isConnected_connectedComponent.isPreconnected.image h
      h.continuous.continuousOn).subset_connectedComponent ⟨x, mem_connectedComponent, rfl⟩
  · intro y hy
    have hpre : h.symm y ∈ connectedComponent x := by
      have := (isConnected_connectedComponent.isPreconnected.image h.symm
        h.symm.continuous.continuousOn).subset_connectedComponent
        (x := x) ⟨h x, mem_connectedComponent, h.symm_apply_apply x⟩
      exact this ⟨y, hy, rfl⟩
    exact ⟨h.symm y, hpre, h.apply_symm_apply y⟩

private theorem not_cdh_of_unique_cut_component
    {X : Type*} [TopologicalSpace X] [SeparableSpace X] [T1Space X]
    (e : unitInterval → X) (he : Topology.IsEmbedding e)
    (hcomp : ∀ x ∈ range e, connectedComponent x = range e)
    (huniq : ∀ y : X, y ∉ range e → ∀ z ∈ connectedComponent y,
      IsPreconnected (connectedComponent y \ {z})) :
    ¬CountableDenseHomogeneousSpace X := by
  intro _
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense X
  let p0 : X := e 0
  let p1 : X := e 1
  let D₁ : Set X := D ∪ {p0, p1}
  let D₂ : Set X := D \ {p0, p1}
  have hD₁c : D₁.Countable := hDc.union ((countable_singleton p0).union (countable_singleton p1))
  have hD₁d : Dense D₁ := hDd.mono subset_union_left
  have hD₂c : D₂.Countable := hDc.mono sdiff_subset
  have hnoiso : ∀ q ∈ ({p0, p1} : Set X), ¬IsOpen ({q} : Set X) := by
    intro q hq hqo
    have hq' : ∃ t : unitInterval, e t = q := by
      rcases hq with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    obtain ⟨t, rfl⟩ := hq'
    have hto : IsOpen ({t} : Set unitInterval) := by
      have : e ⁻¹' {e t} = {t} := by ext s; simp [he.injective.eq_iff]
      rw [← this]
      exact hqo.preimage he.continuous
    have hnhd : ({t} : Set unitInterval) ∈ 𝓝 t := hto.mem_nhds rfl
    rw [Metric.mem_nhds_iff] at hnhd
    obtain ⟨ε, hε, hball⟩ := hnhd
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδlt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    by_cases ht0 : (t : ℝ) = 0
    · let s : unitInterval := ⟨δ, hδ0.le, le_trans (min_le_right _ _) (by norm_num)⟩
      have hs : s ∈ Metric.ball t ε := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, ht0, sub_zero, abs_of_pos hδ0]
        exact hδlt
      have : s = t := hball hs
      linarith [congrArg Subtype.val this]
    · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht0)
      let δ' : ℝ := min (ε / 2) ((t : ℝ) / 2)
      have hδ'0 : 0 < δ' := lt_min (half_pos hε) (half_pos htpos)
      let s : unitInterval := ⟨(t : ℝ) - δ', by
        have := min_le_right (ε / 2) ((t : ℝ) / 2); linarith, by linarith [t.property.2]⟩
      have hs : s ∈ Metric.ball t ε := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have : |(t : ℝ) - δ' - (t : ℝ)| = δ' := by
          rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ'0]
        rw [this]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      have : s = t := hball hs
      linarith [congrArg Subtype.val this]
  have hD₂d : Dense D₂ := by
    rw [dense_iff_inter_open]
    intro U hUo hUne
    have hnot : ¬(U ⊆ ({p0, p1} : Set X)) := by
      intro hsub
      obtain ⟨x, hxU⟩ := hUne
      rcases hsub hxU with rfl | rfl
      · have hopen0 : IsOpen ({p0} : Set X) := by
          by_cases hp1 : p1 ∈ U
          · have hEq : U \ {p1} = {p0} := by
              ext z
              constructor
              · rintro ⟨hzU, hz1⟩
                rcases hsub hzU with rfl | rfl
                · rfl
                · exact absurd rfl hz1
              · rintro rfl
                refine ⟨hxU, fun h ↦ ?_⟩
                have h01 := he.injective h
                norm_num [Subtype.ext_iff] at h01
            rw [← hEq]
            exact hUo.sdiff isClosed_singleton
          · have hEq : U = {p0} := by
              ext z
              constructor
              · intro hzU
                rcases hsub hzU with rfl | rfl
                · rfl
                · exact absurd hzU hp1
              · rintro rfl; exact hxU
            rw [← hEq]; exact hUo
        exact hnoiso p0 (Or.inl rfl) hopen0
      · have hopen1 : IsOpen ({p1} : Set X) := by
          by_cases hp0 : p0 ∈ U
          · have hEq : U \ {p0} = {p1} := by
              ext z
              constructor
              · rintro ⟨hzU, hz0⟩
                rcases hsub hzU with rfl | rfl
                · exact absurd rfl hz0
                · rfl
              · rintro rfl
                refine ⟨hxU, fun h ↦ ?_⟩
                have h10 := he.injective h
                norm_num [Subtype.ext_iff] at h10
            rw [← hEq]
            exact hUo.sdiff isClosed_singleton
          · have hEq : U = {p1} := by
              ext z
              constructor
              · intro hzU
                rcases hsub hzU with rfl | rfl
                · exact absurd hzU hp0
                · rfl
              · rintro rfl; exact hxU
            rw [← hEq]; exact hUo
        exact hnoiso p1 (Or.inr rfl) hopen1
    obtain ⟨y, hyU, hy⟩ := not_subset.1 hnot
    have hVopen : IsOpen (U \ ({p0, p1} : Set X)) :=
      hUo.sdiff (isClosed_singleton.union isClosed_singleton)
    obtain ⟨d, hdU, hdD⟩ := (dense_iff_inter_open.1 hDd) _ hVopen ⟨y, hyU, hy⟩
    exact ⟨d, hdU.1, hdD, hdU.2⟩
  obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out D₁ D₂ hD₁c hD₁d hD₂c hD₂d
  let mid : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hinv : h '' range e = range e := by
    have hmid : ¬IsPreconnected (range e \ {e mid}) := by
      intro hpc
      have hcomp_eq : range e \ {e mid} = e '' ({mid}ᶜ) := by
        ext x
        constructor
        · rintro ⟨⟨t, rfl⟩, hne⟩
          exact ⟨t, fun ht ↦ hne (congrArg e ht), rfl⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨⟨t, rfl⟩, fun hEq ↦ ht (he.injective hEq)⟩
      rw [hcomp_eq] at hpc
      have hpc' : IsPreconnected ({mid}ᶜ : Set unitInterval) :=
        (he.isInducing.isPreconnected_image (s := {mid}ᶜ)).1 hpc
      exact ((unitInterval_cutPoint_iff mid).2
        ⟨by simp [mid, Subtype.ext_iff], by simp [mid, Subtype.ext_iff]⟩) hpc'
    have hmem : h (e mid) ∈ range e := by
      by_contra hnot
      have hcomp_img : connectedComponent (h (e mid)) = h '' range e := by
        rw [← hcomp (e mid) ⟨mid, rfl⟩]
        exact (homeomorph_image_connectedComponent h (e mid)).symm
      have hpc := huniq (h (e mid)) hnot (h (e mid)) mem_connectedComponent
      rw [hcomp_img] at hpc
      have hEq : h '' range e \ {h (e mid)} = h '' (range e \ {e mid}) := by
        ext z
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hne⟩
          exact ⟨x, ⟨hx, fun hEq ↦ hne (congrArg h hEq)⟩, rfl⟩
        · rintro ⟨x, ⟨hx, hne⟩, rfl⟩
          exact ⟨⟨x, hx, rfl⟩, fun hEq ↦ hne (h.injective hEq)⟩
      rw [hEq] at hpc
      exact hmid ((h.isEmbedding.isInducing.isPreconnected_image (s := range e \ {e mid})).1 hpc)
    calc h '' range e = h '' connectedComponent (e mid) := by rw [hcomp (e mid) ⟨mid, rfl⟩]
      _ = connectedComponent (h (e mid)) := homeomorph_image_connectedComponent h (e mid)
      _ = range e := hcomp (h (e mid)) hmem
  have hp0_mem : h p0 ∈ ({p0, p1} : Set X) := by
    have hmem : h p0 ∈ range e := by
      rw [← hinv]; exact ⟨p0, ⟨0, rfl⟩, rfl⟩
    obtain ⟨t, ht⟩ := hmem
    by_contra hnot
    have ht0 : t ≠ 0 := fun h0 ↦ hnot (Or.inl (ht.symm.trans (congrArg e h0)))
    have ht1 : t ≠ 1 := fun h1 ↦ hnot (Or.inr (ht.symm.trans (congrArg e h1)))
    have hcut : ¬IsPreconnected ({t}ᶜ : Set unitInterval) :=
      (unitInterval_cutPoint_iff t).2 ⟨ht0, ht1⟩
    have hpc0 : IsPreconnected ({(0 : unitInterval)}ᶜ : Set unitInterval) := by
      by_contra hnot0
      exact ((unitInterval_cutPoint_iff 0).1 hnot0).1 rfl
    have hpc_img : IsPreconnected (range e \ {e t}) := by
      rw [ht]
      have hEq : range e \ {h p0} = h '' (e '' ({(0 : unitInterval)}ᶜ)) := by
        rw [← hinv]
        ext z
        constructor
        · rintro ⟨⟨x, ⟨s, rfl⟩, rfl⟩, hne⟩
          refine ⟨e s, ⟨s, fun hs ↦ hne ?_, rfl⟩, rfl⟩
          rw [mem_singleton_iff] at hs
          subst hs
          rfl
        · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
          exact ⟨⟨e s, ⟨s, rfl⟩, rfl⟩, fun hEq ↦ hs (he.injective (h.injective hEq))⟩
      rw [hEq]
      exact (hpc0.image e he.continuous.continuousOn).image h h.continuous.continuousOn
    have hEq' : range e \ {e t} = e '' ({t}ᶜ) := by
      ext z
      constructor
      · rintro ⟨⟨s, rfl⟩, hne⟩
        exact ⟨s, fun hs ↦ hne (congrArg e hs), rfl⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨⟨s, rfl⟩, fun hEq ↦ hs (he.injective hEq)⟩
    rw [hEq'] at hpc_img
    exact hcut ((he.isInducing.isPreconnected_image (s := {t}ᶜ)).1 hpc_img)
  have hp0_D2 : h p0 ∈ D₂ := by
    rw [← hh]
    exact ⟨p0, Or.inr (Or.inl rfl), rfl⟩
  exact hp0_D2.2 hp0_mem

/-- `DisjointCubes` is not countable dense homogeneous. -/
theorem disjointCubes_not_countableDenseHomogeneous :
    ¬CountableDenseHomogeneousSpace DisjointCubes := by
  let e : unitInterval → DisjointCubes := fun t ↦ ⟨0, fun _ ↦ t⟩
  have he : Topology.IsEmbedding e := by
    let e0 : unitInterval ≃ₜ (Fin 1 → unitInterval) :=
      (Homeomorph.funUnique (Fin 1) unitInterval).symm
    exact (DisjointCubes.isClosedEmbedding_cube 0).isEmbedding.comp e0.isEmbedding
  have hrange : range e = range (DisjointCubesConstruction.cubeMk 0) := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨fun _ ↦ t, rfl⟩
    · rintro ⟨f, rfl⟩
      refine ⟨f 0, ?_⟩
      change (⟨0, fun _ ↦ f 0⟩ : DisjointCubes) = ⟨0, f⟩
      congr 1
      ext i
      rw [Fin.eq_zero i]
  have hcomp_n : ∀ (n : ℕ) (f : Fin (n + 1) → unitInterval),
      connectedComponent (⟨n, f⟩ : DisjointCubes) =
        range (DisjointCubesConstruction.cubeMk n) := by
    intro n f
    apply Subset.antisymm
    · have hcl : IsClopen (range (DisjointCubesConstruction.cubeMk n)) :=
        ⟨(DisjointCubes.isClosedEmbedding_cube n).isClosed_range, isOpen_range_sigmaMk⟩
      exact hcl.connectedComponent_subset ⟨f, rfl⟩
    · have hpc : IsPreconnected (range (DisjointCubesConstruction.cubeMk n)) :=
        isPreconnected_range (DisjointCubes.isClosedEmbedding_cube n).continuous
      exact hpc.subset_connectedComponent ⟨f, rfl⟩
  exact not_cdh_of_unique_cut_component e he
    (by
      rintro _ ⟨t, rfl⟩
      rw [hrange]
      exact hcomp_n 0 (fun _ ↦ t))
    (by
      rintro ⟨n, f⟩ hy z hz
      have hn : n ≠ 0 := by
        rintro rfl
        exact hy (hrange ▸ ⟨f, rfl⟩)
      rw [hcomp_n n f] at hz ⊢
      obtain ⟨g, rfl⟩ := hz
      have hEq : range (DisjointCubesConstruction.cubeMk n) \
          {DisjointCubesConstruction.cubeMk n g} =
          DisjointCubesConstruction.cubeMk n '' ({g}ᶜ) := by
        ext x
        constructor
        · rintro ⟨⟨a, rfl⟩, hne⟩
          exact ⟨a, fun ha ↦ hne (congrArg _ ha), rfl⟩
        · rintro ⟨a, ha, rfl⟩
          exact ⟨⟨a, rfl⟩, fun hEq ↦ ha ((DisjointCubes.isClosedEmbedding_cube n).injective hEq)⟩
      rw [hEq]
      exact (cube_puncture_isPreconnected (by omega) g).image _
        (DisjointCubes.isClosedEmbedding_cube n).continuous.continuousOn)

/-- `CompactCubes` is not countable dense homogeneous. -/
theorem compactCubes_not_countableDenseHomogeneous :
    ¬CountableDenseHomogeneousSpace CompactCubes := by
  let e : unitInterval → CompactCubes := fun t ↦ (⟨0, fun _ ↦ t⟩ : DisjointCubes)
  have he : Topology.IsEmbedding e := by
    let e0 : unitInterval ≃ₜ (Fin 1 → unitInterval) :=
      (Homeomorph.funUnique (Fin 1) unitInterval).symm
    exact (CompactCubes.isClosedEmbedding_cube 0).isEmbedding.comp e0.isEmbedding
  have hrange : range e = range (DisjointCubesConstruction.compactCubeMk 0) := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨fun _ ↦ t, rfl⟩
    · rintro ⟨f, rfl⟩
      refine ⟨f 0, ?_⟩
      change (((⟨0, fun _ ↦ f 0⟩ : DisjointCubes) : CompactCubes)) =
        (((⟨0, f⟩ : DisjointCubes) : CompactCubes))
      congr 2
      ext i
      rw [Fin.eq_zero i]
  have hclopen_n : ∀ n : ℕ, IsClopen (range (DisjointCubesConstruction.compactCubeMk n)) := by
    intro n
    refine ⟨(CompactCubes.isClosedEmbedding_cube n).isClosed_range, ?_⟩
    have hEq : range (DisjointCubesConstruction.compactCubeMk n) =
        ((↑) : DisjointCubes → CompactCubes) '' range (DisjointCubesConstruction.cubeMk n) := by
      ext x
      constructor
      · rintro ⟨f, rfl⟩; exact ⟨⟨n, f⟩, ⟨f, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨f, rfl⟩, rfl⟩; exact ⟨f, rfl⟩
    rw [hEq]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_range_sigmaMk
  have hcomp_n : ∀ (n : ℕ) (f : Fin (n + 1) → unitInterval),
      connectedComponent ((⟨n, f⟩ : DisjointCubes) : CompactCubes) =
        range (DisjointCubesConstruction.compactCubeMk n) := by
    intro n f
    apply Subset.antisymm
    · exact (hclopen_n n).connectedComponent_subset ⟨f, rfl⟩
    · have hpc : IsPreconnected (range (DisjointCubesConstruction.compactCubeMk n)) :=
        isPreconnected_range (CompactCubes.isClosedEmbedding_cube n).continuous
      exact hpc.subset_connectedComponent ⟨f, rfl⟩
  have hcomp_infty : connectedComponent (OnePoint.infty : CompactCubes) = {OnePoint.infty} := by
    apply Subset.antisymm
    · intro x hx
      induction x using OnePoint.rec with
      | infty => rfl
      | coe y =>
        rcases y with ⟨n, f⟩
        have hmem : (OnePoint.infty : CompactCubes) ∈
            connectedComponent ((⟨n, f⟩ : DisjointCubes) : CompactCubes) :=
          (connectedComponent_eq hx).symm ▸ mem_connectedComponent
        rw [hcomp_n n f] at hmem
        obtain ⟨g, hg⟩ := hmem
        exact absurd hg.symm (OnePoint.infty_ne_coe _)
    · exact singleton_subset_iff.2 mem_connectedComponent
  exact not_cdh_of_unique_cut_component e he
    (by
      rintro _ ⟨t, rfl⟩
      rw [hrange]
      exact hcomp_n 0 (fun _ ↦ t))
    (by
      intro y hy z hz
      induction y using OnePoint.rec with
      | infty =>
        rw [hcomp_infty] at hz ⊢
        rw [mem_singleton_iff] at hz
        subst hz
        simp [isPreconnected_empty]
      | coe u =>
        rcases u with ⟨n, f⟩
        have hn : n ≠ 0 := by
          rintro rfl
          exact hy (hrange ▸ ⟨f, rfl⟩)
        rw [hcomp_n n f] at hz ⊢
        obtain ⟨g, rfl⟩ := hz
        have hEq : range (DisjointCubesConstruction.compactCubeMk n) \
            {DisjointCubesConstruction.compactCubeMk n g} =
            DisjointCubesConstruction.compactCubeMk n '' ({g}ᶜ) := by
          ext x
          constructor
          · rintro ⟨⟨a, rfl⟩, hne⟩
            exact ⟨a, fun ha ↦ hne (congrArg _ ha), rfl⟩
          · rintro ⟨a, ha, rfl⟩
            exact ⟨⟨a, rfl⟩, fun hEq ↦ ha ((CompactCubes.isClosedEmbedding_cube n).injective hEq)⟩
        rw [hEq]
        exact (cube_puncture_isPreconnected (by omega) g).image _
          (CompactCubes.isClosedEmbedding_cube n).continuous.continuousOn)

/-! ### Additional dimension facts for planar subspaces -/

/-- `ClosedHalfPlane` (`ℝ × Set.Ico 0 1`) is finite-dimensional. -/
theorem closedHalfPlane_finiteDimensional :
    FiniteDimensionalSpace (ℝ × Set.Ico (0 : ℝ) 1) := by
  let φ : Set.Ico (0 : ℝ) 1 → Set.Ici (0 : ℝ) :=
    fun t ↦ ⟨(t : ℝ) / (1 - (t : ℝ)), div_nonneg t.property.1 (sub_pos.2 t.property.2).le⟩
  let ψ : Set.Ici (0 : ℝ) → Set.Ico (0 : ℝ) 1 :=
    fun s ↦ ⟨(s : ℝ) / (1 + (s : ℝ)),
      div_nonneg s.property (by linarith [show (0 : ℝ) ≤ (s : ℝ) from s.property]),
      (div_lt_one (by linarith [show (0 : ℝ) ≤ (s : ℝ) from s.property])).2 (by linarith)⟩
  let eHalf : Set.Ico (0 : ℝ) 1 ≃ₜ Set.Ici (0 : ℝ) :=
    { toFun := φ
      invFun := ψ
      left_inv := fun t ↦ by
        ext
        have h1 : (1 : ℝ) - (t : ℝ) ≠ 0 := ne_of_gt (sub_pos.2 t.property.2)
        have h2 : (1 : ℝ) + (t : ℝ) / (1 - (t : ℝ)) = 1 / (1 - (t : ℝ)) := by
          field_simp [h1]; ring
        dsimp [φ, ψ]
        rw [h2]
        field_simp [h1]
      right_inv := fun s ↦ by
        ext
        have hs : (0 : ℝ) ≤ (s : ℝ) := s.property
        have h1 : (1 : ℝ) + (s : ℝ) ≠ 0 := by linarith
        have h2 : (1 : ℝ) - (s : ℝ) / (1 + (s : ℝ)) = 1 / (1 + (s : ℝ)) := by
          field_simp [h1]; ring
        dsimp [φ, ψ]
        rw [h2]
        field_simp [h1]
      continuous_toFun := Continuous.subtype_mk
        (continuous_subtype_val.div (continuous_const.sub continuous_subtype_val)
          fun t ↦ ne_of_gt (sub_pos.2 t.property.2)) _
      continuous_invFun := Continuous.subtype_mk
        (continuous_subtype_val.div (continuous_const.add continuous_subtype_val)
          fun s ↦ by
            have hs : (0 : ℝ) ≤ (s : ℝ) := s.property
            change (1 : ℝ) + (s : ℝ) ≠ 0
            linarith) _ }
  let emb : (ℝ × Set.Ico (0 : ℝ) 1) → (ℝ × ℝ) := fun p ↦ (p.1, (eHalf p.2 : ℝ))
  have hemb : Topology.IsClosedEmbedding emb := by
    have h1 : Topology.IsClosedEmbedding (fun p : ℝ × Set.Ici (0 : ℝ) ↦ (p.1, (p.2 : ℝ))) := by
      refine Topology.IsClosedEmbedding.prodMap Topology.IsClosedEmbedding.id ?_
      exact IsClosed.isClosedEmbedding_subtypeVal isClosed_Ici
    exact h1.comp ((Homeomorph.refl ℝ).prodCongr eHalf).isClosedEmbedding
  have _ : FiniteDimensionalSpace (ℝ × ℝ) := plane_finiteDimensional
  exact finiteDimensionalSpace_of_isClosedEmbedding hemb

/-- `HyperbolicRegion` is finite-dimensional (closed subspace of `ℝ × ℝ`). -/
theorem hyperbolicRegion_finiteDimensional : FiniteDimensionalSpace HyperbolicRegion := by
  have _ : FiniteDimensionalSpace (ℝ × ℝ) := plane_finiteDimensional
  exact finiteDimensionalSpace_of_isClosedEmbedding
    (IsClosed.isClosedEmbedding_subtypeVal HyperbolicRegion.isClosed_set)

/-- `HyperbolicRegion` does not have covering dimension at most `1`. -/
theorem hyperbolicRegion_not_dimAtMostOne : ¬DimAtMostOneSpace HyperbolicRegion := by
  intro _
  let f : unitInterval × unitInterval → HyperbolicRegion := fun p ↦
    ⟨((p.1 : ℝ) + 1, (p.2 : ℝ) + 1), by
      change (1 : ℝ) ≤ ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)
      nlinarith [p.1.property.1, p.2.property.1]⟩
  have hf : Topology.IsClosedEmbedding f := by
    refine Continuous.isClosedEmbedding ?_ ?_
    · exact Continuous.subtype_mk
        (((continuous_subtype_val.comp continuous_fst).add continuous_const).prodMk
          ((continuous_subtype_val.comp continuous_snd).add continuous_const)) _
    · intro a b h
      have h1 : (a.1 : ℝ) + 1 = (b.1 : ℝ) + 1 := congrArg (fun x ↦ x.val.1) h
      have h2 : (a.2 : ℝ) + 1 = (b.2 : ℝ) + 1 := congrArg (fun x ↦ x.val.2) h
      exact Prod.ext (Subtype.ext (by linarith)) (Subtype.ext (by linarith))
  exact not_dimAtMostOneSpace_unitInterval_sq (dimAtMostOneSpace_of_isClosedEmbedding hf)

/-- `RationalTangentDisc` does not have covering dimension at most `1`. -/
theorem rationalTangentDisc_not_dimAtMostOne : ¬DimAtMostOneSpace RationalTangentDisc := by
  intro _
  let f : unitInterval × unitInterval → RationalTangentDisc := fun p ↦
    RationalTangentDisc.ofHalfPlane ⟨((p.1 : ℝ), (p.2 : ℝ) + 1), by linarith [p.2.property.1]⟩
  have hf : Topology.IsClosedEmbedding f := by
    refine Continuous.isClosedEmbedding ?_ ?_
    · exact RationalTangentDisc.continuous_ofHalfPlane.comp
        (((continuous_subtype_val.comp continuous_fst).prodMk
          ((continuous_subtype_val.comp continuous_snd).add continuous_const)).subtype_mk _)
    · intro a b h
      have h1 : (a.1 : ℝ) = (b.1 : ℝ) := by
        simpa [f, RationalTangentDisc.ofHalfPlane, RationalTangentDisc.val] using
          congrArg (fun x : RationalTangentDisc ↦ x.val.toPlane.1) h
      have h2 : (a.2 : ℝ) + 1 = (b.2 : ℝ) + 1 := by
        simpa [f, RationalTangentDisc.ofHalfPlane, RationalTangentDisc.val] using
          congrArg (fun x : RationalTangentDisc ↦ x.val.toPlane.2) h
      exact Prod.ext (Subtype.ext h1) (Subtype.ext (by linarith))
  exact not_dimAtMostOneSpace_unitInterval_sq (dimAtMostOneSpace_of_isClosedEmbedding hf)

end TopologyByExample.PolishSpaces
