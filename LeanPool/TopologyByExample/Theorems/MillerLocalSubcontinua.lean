/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.Composants
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Local subcontinua of closed connected sets

Boundary bumping only needs compactness of the part outside the chosen open
set. In a proper metric space this gives a compact nondegenerate connected
piece through any point of a nondegenerate closed connected set, inside any
prescribed neighborhood.

The boundary-bumping argument is adapted from the canonical Sierpiński module,
written by Claude (Anthropic's AI model). This file was written by Codex
(OpenAI's AI model) working under the direction of David R. MacIver, who reviews
it and is responsible for it.
-/

@[expose] public section
noncomputable section
open Set Topology

namespace TopologyByExample.MillerTheory

variable {X : Type*} [TopologicalSpace X]

/-- Boundary bumping with compactness required only for the complementary part. -/
theorem connectedComponentIn_diff_inter_closure_nonempty_of_compact_diff [T2Space X]
    {D U : Set X} (hDc : IsPreconnected D) (hD : IsCompact (D \ U))
    (hDU : (D ∩ U).Nonempty) {x : X} (hx : x ∈ D \ U) :
    (connectedComponentIn (D \ U) x ∩ closure U).Nonempty := by
  by_contra hK
  rw [not_nonempty_iff_eq_empty] at hK
  have : CompactSpace (D \ U : Set X) := isCompact_iff_compactSpace.1 hD
  set T : Set (D \ U : Set X) := (↑) ⁻¹' closure U
  have hT : IsClosed T := isClosed_closure.preimage continuous_subtype_val
  -- The component of `x` in `D \ U` is the intersection of the clopen sets containing it, so
  -- finitely many of them already miss the compact set `T`.
  let ι := {s : Set (D \ U : Set X) // IsClopen s ∧ ⟨x, hx⟩ ∈ s}
  have h : Disjoint T (⋂ s : ι, s.val) := by
    rw [← connectedComponent_eq_iInter_isClopen, Set.disjoint_left]
    intro z hzT hzK
    have hz : (z : X) ∈ connectedComponentIn (D \ U) x := by
      rw [connectedComponentIn_eq_image hx]
      exact mem_image_of_mem _ hzK
    exact (eq_empty_iff_forall_notMem.1 hK) z ⟨hz, hzT⟩
  obtain ⟨u, hu⟩ := hT.isCompact.elim_finite_subfamily_closed (fun s : ι ↦ s.val)
    (fun s ↦ s.property.1.1) h
  set W : Set (D \ U : Set X) := ⋂ i ∈ u, i.val
  have hW : IsClopen W := isClopen_biInter_finset fun i _ ↦ i.property.1
  have hxW : (⟨x, hx⟩ : (D \ U : Set X)) ∈ W := mem_iInter₂.2 fun i _ ↦ i.property.2
  have hWT : ∀ z ∈ W, (z : X) ∉ closure U := fun z hzW hzT ↦ hu.notMem_of_mem_left hzT hzW
  obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.1 hW.isOpen
  have hWc : IsClosed (((↑) : (D \ U : Set X) → X) '' W) :=
    (hW.isClosed.isCompact.image continuous_subtype_val).isClosed
  -- The image of `W` is relatively clopen in `D`, so it is all of `D`; but `D` meets `U`.
  have hcov : D ⊆ O \ closure U ∪ (((↑) : (D \ U : Set X) → X) '' W)ᶜ := by
    intro z hzD
    by_cases hz : z ∈ ((↑) : (D \ U : Set X) → X) '' W
    · obtain ⟨w, hwW, rfl⟩ := hz
      refine Or.inl ⟨?_, hWT w hwW⟩
      rwa [← hOW] at hwW
    · exact Or.inr hz
  have hdisj : D ∩ ((O \ closure U) ∩ (((↑) : (D \ U : Set X) → X) '' W)ᶜ) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro z ⟨hzD, ⟨hzO, hzU⟩, hzW⟩
    have hzDU : z ∈ D \ U := ⟨hzD, fun h ↦ hzU (subset_closure h)⟩
    refine hzW ⟨⟨z, hzDU⟩, ?_, rfl⟩
    rwa [← hOW]
  rcases isPreconnected_iff_subset_of_disjoint.1 hDc _ _ (hO.sdiff isClosed_closure)
      hWc.isOpen_compl hcov hdisj with hDO | hDW
  · obtain ⟨z, hzD, hzU⟩ := hDU
    exact (hDO hzD).2 (subset_closure hzU)
  · exact hDW hx.1 (mem_image_of_mem _ hxW)

/-- A nontrivial closed connected set has a compact nontrivial connected piece
through each of its points inside every neighborhood, in a proper metric space. -/
theorem exists_local_subcontinuum {X : Type*} [MetricSpace X] [ProperSpace X]
    {B : Set X} (hB : IsClosed B) (hBc : IsPreconnected B) (hBn : ¬ B.Subsingleton)
    {x : X} (hx : x ∈ B) {O : Set X} (hO : O ∈ 𝓝 x) :
    ∃ R : Set X, x ∈ R ∧ R ⊆ B ∩ O ∧ IsCompact R ∧ IsPreconnected R ∧
      ¬ R.Subsingleton := by
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ B, x ≠ y := by
    by_contra! h
    exact hBn (fun u hu v hv ↦ (h u hu).symm.trans (h v hv))
  obtain ⟨ε, hε, hεO⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hO
  let r := min ε (dist x y / 2)
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have hr : 0 < r := lt_min hε (half_pos hd)
  have hry : r < dist x y := (min_le_right _ _).trans_lt (half_lt_self hd)
  have hrO : Metric.closedBall x r ⊆ O :=
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hεO
  let U := (Metric.closedBall x r)ᶜ
  have hU : IsOpen U := Metric.isClosed_closedBall.isOpen_compl
  have hyU : y ∈ U := by simpa [U, Metric.mem_closedBall, dist_comm] using hry
  have hxD : x ∈ B \ U := ⟨hx, by simp [U, hr.le]⟩
  have hDc : IsCompact (B \ U) := by
    simpa [U] using (isCompact_closedBall x r).inter_left hB
  obtain ⟨z, hzR, hzU⟩ :=
    connectedComponentIn_diff_inter_closure_nonempty_of_compact_diff
      hBc hDc ⟨y, hy, hyU⟩ hxD
  let R := connectedComponentIn (B \ U) x
  have hRD : R ⊆ B \ U := connectedComponentIn_subset _ _
  have hRb : R ⊆ Metric.closedBall x r := by
    intro p hp
    simpa [U] using (hRD hp).2
  have hznot : z ∉ Metric.ball x r := by
    apply closure_minimal (s := U) (t := (Metric.ball x r)ᶜ) _
      Metric.isOpen_ball.isClosed_compl hzU
    exact compl_subset_compl.mpr Metric.ball_subset_closedBall
  refine ⟨R, mem_connectedComponentIn hxD,
    fun p hp ↦ ⟨(hRD hp).1, hrO (hRb hp)⟩,
    hDc.of_isClosed_subset (isClosed_connectedComponentIn_of_isClosed (hB.sdiff hU) x) hRD,
    isPreconnected_connectedComponentIn, ?_⟩
  intro hs
  have he : z = x := hs hzR (mem_connectedComponentIn hxD)
  exact hznot (he ▸ Metric.mem_ball_self hr)

end TopologyByExample.MillerTheory
