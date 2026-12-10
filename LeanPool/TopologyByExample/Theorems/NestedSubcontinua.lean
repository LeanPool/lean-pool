/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.BiconnectedObstructions
public import LeanPool.TopologyByExample.Theorems.SierpinskiContinuum
public import Mathlib.Topology.Connected.LocallyConnected

/-!
# Consequences of hereditary indecomposability

A compact locally connected continuum with nested intersecting subcontinua has
at most one point. Applying this to continuous images of the unit interval
rules out nonconstant paths in a hereditarily indecomposable continuum.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample

/-- Any intersecting compact preconnected subsets are nested. -/
def HasNestedSubcontinua (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A B : Set X, IsCompact A → IsPreconnected A → IsCompact B → IsPreconnected B →
    (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A

/-- Continuous injections inherit the nesting property for subcontinua. -/
theorem HasNestedSubcontinua.of_injective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : HasNestedSubcontinua X) {f : Y → X} (hf : Continuous f) (hi : Function.Injective f) :
    HasNestedSubcontinua Y := by
  intro A B hAc hA hBc hB hAB
  obtain ⟨x, hxA, hxB⟩ := hAB
  have himages := h (f '' A) (f '' B) (hAc.image hf) (hA.image f hf.continuousOn)
    (hBc.image hf) (hB.image f hf.continuousOn)
    ⟨f x, mem_image_of_mem f hxA, mem_image_of_mem f hxB⟩
  exact himages.imp ((Set.image_subset_image_iff hi).mp) ((Set.image_subset_image_iff hi).mp)

/-- A locally connected compact Hausdorff space with nested subcontinua is degenerate. -/
theorem HasNestedSubcontinua.subsingleton_of_locallyConnected {X : Type*}
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [PreconnectedSpace X]
    [LocallyConnectedSpace X] (h : HasNestedSubcontinua X) : Subsingleton X := by
  refine ⟨fun x y ↦ ?_⟩
  by_contra hxy
  obtain ⟨U, hUx, hUc, hUy⟩ := exists_mem_nhds_isClosed_subset
    (isClosed_singleton.isOpen_compl.mem_nhds (show x ∈ ({y} : Set X)ᶜ from hxy))
  obtain ⟨V, hVU, hVo, hxV, hVc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp ‹LocallyConnectedSpace X› x U hUx
  let C := closure V
  have hCcompact : IsCompact C := isClosed_closure.isCompact
  have hCconn : IsPreconnected C := hVc.isPreconnected.closure
  have hxC : x ∈ C := subset_closure hxV
  have hyC : y ∉ C := fun hy ↦ (hUy (closure_minimal hVU hUc hy)) rfl
  have hCproper : C ≠ univ := fun he ↦ hyC (he ▸ mem_univ y)
  obtain ⟨z, hz⟩ := nonempty_frontier_iff.mpr ⟨⟨x, hxC⟩, hCproper⟩
  have hzC : z ∈ C := by simpa [C] using hz.1
  have hzint : z ∉ interior C := hz.2
  have hzx : z ≠ x := by
    intro he
    exact hzint (he ▸ hVo.subset_interior_closure hxV)
  obtain ⟨U', hU'z, hU'c, hU'x⟩ := exists_mem_nhds_isClosed_subset
    (isClosed_singleton.isOpen_compl.mem_nhds (show z ∈ ({x} : Set X)ᶜ from hzx))
  obtain ⟨W, hWU, hWo, hzW, hWc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp ‹LocallyConnectedSpace X› z U' hU'z
  have hxW : x ∉ closure W := fun hx ↦ hU'x (closure_minimal hWU hU'c hx) rfl
  rcases h C (closure W) hCcompact hCconn isClosed_closure.isCompact
      hWc.isPreconnected.closure ⟨z, hzC, subset_closure hzW⟩ with hCW | hWC
  · exact hxW (hCW hxC)
  · exact hzint ((hWo.subset_interior_iff.mpr (subset_closure.trans hWC)) hzW)

/-- A continuous map from a compact locally connected connected space has constant image. -/
theorem HasNestedSubcontinua.eq_of_continuous {X D : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace D] [CompactSpace D]
    [ConnectedSpace D] [LocallyConnectedSpace D] (h : HasNestedSubcontinua X)
    {f : D → X} (hf : Continuous f) (x y : D) : f x = f y := by
  let R := Set.range f
  have hRc : IsCompact R := isCompact_range hf
  have hRconn : IsConnected R := isConnected_range hf
  let : CompactSpace R := isCompact_iff_compactSpace.mp hRc
  let : ConnectedSpace R := isConnected_iff_connectedSpace.mp hRconn
  let g : D → R := fun t ↦ ⟨f t, mem_range_self t⟩
  have hg : Continuous g := hf.subtype_mk _
  have hgs : Function.Surjective g := by rintro ⟨_, t, rfl⟩; exact ⟨t, rfl⟩
  let : LocallyConnectedSpace R :=
    (Topology.IsQuotientMap.of_surjective_continuous hgs hg).isCoinducing.locallyConnectedSpace
  have hR : HasNestedSubcontinua R := h.of_injective continuous_subtype_val Subtype.val_injective
  have hs := hR.subsingleton_of_locallyConnected
  exact congrArg Subtype.val (hs.elim (g x) (g y))

/-- A Hausdorff space with nested subcontinua has no nonconstant paths. -/
theorem HasNestedSubcontinua.totallyPathDisconnectedSpace {X : Type*}
    [TopologicalSpace X] [T2Space X] (h : HasNestedSubcontinua X) :
    TotallyPathDisconnectedSpace X := by
  refine ⟨fun x y ⟨p⟩ ↦ ?_⟩
  let : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  simpa using h.eq_of_continuous p.continuous 0 1

/-- Boundary bumping gives a nondegenerate connected subset in a small closed ball. -/
theorem exists_nontrivial_preconnected_closedBall {X : Type*} [MetricSpace X]
    [CompactSpace X] [ConnectedSpace X] (x y : X) {r : ℝ} (hr : 0 < r)
    (hxy : r < dist x y) :
    ∃ C ⊆ Metric.closedBall x r, IsPreconnected C ∧ ¬C.Subsingleton := by
  let U := (Metric.closedBall x r)ᶜ
  have hU : IsOpen U := Metric.isClosed_closedBall.isOpen_compl
  have hyU : y ∈ U := by simpa [U, Metric.mem_closedBall, dist_comm] using hxy
  have hx : x ∈ (univ : Set X) \ U := by simp [U, hr.le]
  obtain ⟨z, hzC, hzU⟩ := connectedComponentIn_diff_inter_closure_nonempty
    isPreconnected_univ isCompact_univ hU ⟨y, trivial, hyU⟩ hx
  let C := connectedComponentIn ((univ : Set X) \ U) x
  have hC : C ⊆ Metric.closedBall x r := by
    have h := connectedComponentIn_subset ((univ : Set X) \ U) x
    simpa [C, U] using h
  have hznot : z ∉ Metric.ball x r := by
    apply closure_minimal (s := U) (t := (Metric.ball x r)ᶜ) _ Metric.isOpen_ball.isClosed_compl hzU
    exact compl_subset_compl.mpr Metric.ball_subset_closedBall
  refine ⟨C, hC, isPreconnected_connectedComponentIn, ?_⟩
  intro hs
  have he : z = x := hs hzC (mem_connectedComponentIn hx)
  exact hznot (he ▸ Metric.mem_ball_self hr)

/-- A nondegenerate compact metric continuum is not biconnected. -/
theorem not_biconnected_of_compact_metric {X : Type*} [MetricSpace X] [CompactSpace X]
    [ConnectedSpace X] [Nontrivial X] : ¬BiconnectedSpace X := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  let r := dist x y / 4
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨A, hA, hAc, hAn⟩ := exists_nontrivial_preconnected_closedBall x y hr
    (by dsimp [r]; linarith)
  obtain ⟨B, hB, hBc, hBn⟩ := exists_nontrivial_preconnected_closedBall y x hr
    (by rw [dist_comm y x]; dsimp [r]; linarith)
  have hdis : Disjoint A B := by
    apply disjoint_left.mpr
    intro z hzA hzB
    have hz₁ := hA hzA
    have hz₂ := hB hzB
    simp only [Metric.mem_closedBall] at hz₁ hz₂
    have htri := dist_triangle x z y
    rw [dist_comm x z] at htri
    dsimp [r] at hz₁ hz₂
    linarith
  exact (BiconnectedSpace.subsingleton_or_subsingleton hAc hBc hdis).elim hAn hBn

end TopologyByExample
