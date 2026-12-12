/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.OpenRefinementMetacompact
public import LeanPool.TopologyByExample.Theorems.Category
public import Mathlib.Topology.Order
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Separation.Regular

/-!
# Adjoining a dense open set preserves clopen sets

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

public section
open Set Filter Topology TopologicalSpace
namespace TopologyByExample
variable {X : Type*} [t : TopologicalSpace X] {D U : Set X}

/-- A neighbourhood in the refined topology contains the trace on the dense set of
an original open neighbourhood. -/
theorem exists_open_trace_of_open_refinement
    (hU : @IsOpen X (t ⊓ generateFrom {D}) U) {x : X} (hx : x ∈ U) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ∩ D ⊆ U := by
  have hn : U ∈ @nhds X (t ⊓ generateFrom {D}) x :=
    @IsOpen.mem_nhds X (t ⊓ generateFrom {D}) x U hU hx
  have hle : 𝓝 x ⊓ 𝓟 D ≤ @nhds X (t ⊓ generateFrom {D}) x := by
    rw [nhds_inf, nhds_generateFrom]
    simp only [mem_ofPred_eq, mem_singleton_iff, and_comm (a := x ∈ _), iInf_and,
      iInf_iInf_eq_left]
    by_cases hxD : x ∈ D
    · rw [iInf_pos hxD]
    · rw [iInf_neg hxD, inf_top_eq]
      exact inf_le_left
  have hh := Filter.mem_inf_principal.mp (hle hn)
  obtain ⟨V, hVsub, hVo, hxV⟩ := mem_nhds_iff.mp hh
  exact ⟨V, hVo, hxV, fun z hz => hVsub hz.1 hz.2⟩

/-- Outside the adjoined open set, neighbourhoods are unchanged. -/
theorem nhds_open_refinement_of_notMem {x : X} (hx : x ∉ D) :
    @nhds X (t ⊓ generateFrom {D}) x = 𝓝 x := by
  rw [nhds_inf, nhds_generateFrom]
  simp only [mem_ofPred_eq, mem_singleton_iff, and_comm (a := x ∈ _), iInf_and,
    iInf_iInf_eq_left, iInf_neg hx, inf_top_eq]

/-- Inside the adjoined open set, neighbourhoods are restricted to that set. -/
theorem nhds_open_refinement_of_mem {x : X} (hx : x ∈ D) :
    @nhds X (t ⊓ generateFrom {D}) x = 𝓝 x ⊓ 𝓟 D := by
  rw [nhds_inf, nhds_generateFrom]
  simp only [mem_ofPred_eq, mem_singleton_iff, and_comm (a := x ∈ _), iInf_and, iInf_iInf_eq_left]
  exact congrArg _ (iInf_pos hx)

/-- The refinement does not change neighbourhoods where the set was already a neighbourhood. -/
theorem nhds_open_refinement_of_mem_nhds {x : X} (hx : D ∈ 𝓝 x) :
    @nhds X (t ⊓ generateFrom {D}) x = 𝓝 x := by
  rw [nhds_open_refinement_of_mem (mem_of_mem_nhds hx)]
  exact inf_eq_left.mpr (Filter.le_principal_iff.mpr hx)

/-- The added set is open in the refinement. -/
theorem isOpen_open_refinement : @IsOpen X (t ⊓ generateFrom {D}) D :=
  TopologicalSpace.le_def.mp inf_le_right D (isOpen_generateFrom_of_mem rfl)

/-- The refined closure of the dense trace of an original open set contains that open set. -/
theorem subset_closure_trace_open_refinement (hD : Dense D) {V : Set X} (hV : IsOpen V) :
    V ⊆ @closure X (t ⊓ generateFrom {D}) (V ∩ D) := by
  have hmeet := hD.inter_open_nonempty
  intro x hx
  let : TopologicalSpace X := t ⊓ generateFrom {D}
  apply mem_closure_iff.mpr
  intro U hU hxU
  obtain ⟨W, hWo, hxW, hWU⟩ := exists_open_trace_of_open_refinement (t := t) hU hxU
  obtain ⟨z, ⟨hzW, hzV⟩, hzD⟩ := hmeet (W ∩ V)
    (@IsOpen.inter X t W V hWo hV) ⟨x, hxW, hx⟩
  exact ⟨z, hWU ⟨hzW, hzD⟩, hzV, hzD⟩

/-- Making a dense subset open creates no new clopen sets. -/
theorem isOpen_of_isClopen_dense_refinement (hD : Dense D)
    (hU : @IsClopen X (t ⊓ generateFrom {D}) U) : IsOpen U := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨V, hVo, hxV, hVU⟩ := exists_open_trace_of_open_refinement hU.2 hx
  refine ⟨V, ?_, hVo, hxV⟩
  intro y hy
  by_contra hyU
  obtain ⟨W, hWo, hyW, hWU⟩ :=
    exists_open_trace_of_open_refinement
      (@IsClosed.isOpen_compl X (t ⊓ generateFrom {D}) U hU.1) hyU
  obtain ⟨z, ⟨hzV, hzW⟩, hzD⟩ := hD.inter_open_nonempty (V ∩ W)
    (hVo.inter hWo) ⟨y, hy, hyW⟩
  exact hWU ⟨hzW, hzD⟩ (hVU ⟨hzV, hzD⟩)

/-- The clopen subsets are unchanged when a dense set is declared open. -/
theorem isClopen_dense_refinement_iff (hD : Dense D) :
    @IsClopen X (t ⊓ generateFrom {D}) U ↔ IsClopen U := by
  constructor
  · intro hU
    exact ⟨isOpen_compl_iff.mp (isOpen_of_isClopen_dense_refinement hD
      (@IsClopen.compl X (t ⊓ generateFrom {D}) U hU)),
      isOpen_of_isClopen_dense_refinement hD hU⟩
  · intro hU
    have ho : @IsOpen X (t ⊓ generateFrom {D}) U :=
      TopologicalSpace.le_def.mp inf_le_left U hU.isOpen
    have hc : @IsOpen X (t ⊓ generateFrom {D}) Uᶜ :=
      TopologicalSpace.le_def.mp inf_le_left Uᶜ hU.isClosed.isOpen_compl
    let : TopologicalSpace X := t ⊓ generateFrom {D}
    exact ⟨⟨hc⟩, ho⟩

/-- Every regular open set of the dense-open refinement was already open. -/
theorem isOpen_of_isRegularOpen_dense_refinement (hD : Dense D)
    (hU : @IsRegularOpen X (t ⊓ generateFrom {D}) U) : IsOpen U := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨V, hVo, hxV, hVU⟩ := exists_open_trace_of_open_refinement
    (@IsRegularOpen.isOpen X (t ⊓ generateFrom {D}) U hU) hx
  refine ⟨V, ?_, hVo, hxV⟩
  have hVc : V ⊆ @closure X (t ⊓ generateFrom {D}) U :=
    (subset_closure_trace_open_refinement hD hVo).trans
      (@closure_mono X (t ⊓ generateFrom {D}) _ _ hVU)
  rw [← hU]
  exact @interior_maximal X (t ⊓ generateFrom {D}) _ _ hVc
    (TopologicalSpace.le_def.mp inf_le_left V hVo)

/-- A dense-open refinement is not semiregular at an old boundary point of its added set. -/
theorem not_semiregularSpace_open_refinement (hD : Dense D) {p : X}
    (hpD : p ∈ D) (hp : p ∈ closure Dᶜ) :
    ¬ @SemiregularSpace X (t ⊓ generateFrom {D}) := by
  have hpmeet := mem_closure_iff.mp hp
  intro hsem
  let : TopologicalSpace X := t ⊓ generateFrom {D}
  obtain ⟨U, hU, hpU, hUD⟩ :=
    (semiregularSpace_iff_isRegularOpen.mp hsem).exists_subset_of_mem_open hpD
      (isOpen_open_refinement (t := t))
  obtain ⟨x, hxU, hxD⟩ := hpmeet U
    (isOpen_of_isRegularOpen_dense_refinement (t := t) hD hU) hpU
  exact hxD (hUD hxU)

/-- Declaring a dense subset open preserves connectedness. -/
theorem preconnectedSpace_dense_refinement [PreconnectedSpace X] (hD : Dense D) :
    @PreconnectedSpace X (t ⊓ generateFrom {D}) := by
  apply (@preconnectedSpace_iff_clopen X (t ⊓ generateFrom {D})).mpr
  intro U hU
  exact (preconnectedSpace_iff_clopen.mp inferInstance) U
    ((isClopen_dense_refinement_iff hD).mp hU)

/-- Declaring a dense set open destroys regularity at each of its old boundary points. -/
theorem not_regularSpace_open_refinement (hD : Dense D) {p : X}
    (hpD : p ∈ D) (hp : p ∈ closure Dᶜ) :
    ¬ @RegularSpace X (t ⊓ generateFrom {D}) := by
  have hpmeet := mem_closure_iff.mp hp
  intro hreg
  let : TopologicalSpace X := t ⊓ generateFrom {D}
  let : RegularSpace X := hreg
  have hDo : IsOpen D := isOpen_open_refinement (t := t)
  obtain ⟨F, hpF, hFc, hFD⟩ := exists_mem_nhds_isClosed_subset (hDo.mem_nhds hpD)
  obtain ⟨U, hUF, hUo, hpU⟩ := mem_nhds_iff.mp hpF
  obtain ⟨V, hVo, hpV, hVU⟩ := exists_open_trace_of_open_refinement (t := t) hUo hpU
  have hVF : V ⊆ F :=
    (subset_closure_trace_open_refinement (t := t) hD hVo).trans
      (closure_minimal (hVU.trans hUF) hFc)
  obtain ⟨x, hxV, hxD⟩ := hpmeet V hVo hpV
  exact hxD (hFD (hVF hxV))

/-- The induced topology on the newly open set is unchanged. -/
theorem induced_open_refinement_self :
    induced (Subtype.val : D → X) (t ⊓ generateFrom {D}) =
      induced (Subtype.val : D → X) t := by
  rw [induced_inf]
  apply inf_eq_left.mpr
  apply le_induced_generateFrom
  rintro S (rfl : S = D)
  simp

/-- A dense set remains dense when it is declared open. -/
theorem dense_open_refinement (hD : Dense D) : @Dense X (t ⊓ generateFrom {D}) D := by
  intro x
  simpa only [univ_inter] using
    subset_closure_trace_open_refinement hD isOpen_univ (mem_univ x)

/-- Declaring a dense Baire subspace open preserves the Baire property. -/
theorem baireSpace_dense_refinement (hD : Dense D) [BaireSpace D] :
    @BaireSpace X (t ⊓ generateFrom {D}) := by
  have hB : @BaireSpace D (induced (Subtype.val : D → X) (t ⊓ generateFrom {D})) := by
    rw [induced_open_refinement_self]
    infer_instance
  exact @baireSpace_of_dense X (t ⊓ generateFrom {D}) D (dense_open_refinement hD) hB

/-- Making a set open preserves metacompactness when all original subspaces are metacompact. -/
theorem metacompactSpace_open_refinement (h : ∀ S : Set X, MetacompactSpace S) :
    @MetacompactSpace X (t ⊓ generateFrom {D}) := by
  apply metacompactSpace_of_refinement_on_open_part h _ inf_le_left D
    isOpen_open_refinement
  · rw [induced_open_refinement_self]
    exact h D
  · exact fun x hx => nhds_open_refinement_of_notMem hx

end TopologyByExample
