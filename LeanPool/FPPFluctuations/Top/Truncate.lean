/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Subpath

/-! # Truncation of exterior paths at the first contact with a disk -/

public section

open Set Metric
open scoped unitInterval

namespace FPPFluctuations.Strip

private theorem top_first_entry {X : Type*} [MetricSpace X]
    {a b p : X} {R : ℝ} (γ : Path a b) (ha : a ∉ closedBall p R) (hb : b ∈ ball p R) :
    ∃ t : I, γ t ∈ closedBall p R ∧ Disjoint (range (γ.subpath 0 t)) (ball p R) := by
  let f : I → ℝ := fun s => dist (γ s) p
  have hf : Continuous f := γ.continuous.dist continuous_const
  have h₀ : R ≤ f 0 := by
    exact (by simpa only [f, γ.source, mem_closedBall, not_le] using ha : R < f 0).le
  have h₁ : f 1 ≤ R := by
    exact (by simpa only [f, γ.target, mem_ball] using hb : f 1 < R).le
  have hc : IsClosed (f ⁻¹' Iic R) := isClosed_Iic.preimage hf
  obtain ⟨t, ht⟩ := hc.isCompact.exists_isLeast ⟨1, h₁⟩
  have htR : f t ≤ R := ht.1
  obtain ⟨s, hs, hsR⟩ := intermediate_value_Icc' (unitInterval.nonneg' (t := t))
    hf.continuousOn ⟨htR, h₀⟩
  have hst : s = t := hs.2.antisymm (ht.2 (show s ∈ f ⁻¹' Iic R from hsR.le))
  have htEq : f t = R := hst ▸ hsR
  refine ⟨t, mem_closedBall.mpr htR, Set.disjoint_left.mpr ?_⟩
  rw [γ.range_subpath_of_le 0 t unitInterval.nonneg']
  rintro _ ⟨u, hu, rfl⟩ huR
  have huR' : f u < R := huR
  have hut : u = t := hu.2.antisymm (ht.2 (show u ∈ f ⁻¹' Iic R from huR'.le))
  exact huR'.ne (hut ▸ htEq)

private theorem top_truncate_path_in {X : Type*} [MetricSpace X]
    {S : Set X} {a b p q : X} {R : ℝ} (h : JoinedIn S a b)
    (ha : a ∉ closedBall p R) (hb : b ∈ ball p R) (hS : Disjoint S (closedBall q R)) :
    ∃ T : Set X, T ⊆ S ∧ IsPathConnected T ∧ a ∈ T ∧
      (T ∩ closedBall p R).Nonempty ∧ Disjoint T (ball p R ∪ ball q R) := by
  let γ := h.somePath
  obtain ⟨t, ht, hcut⟩ := top_first_entry γ ha hb
  let η := γ.subpath 0 t
  have hη : range η ⊆ S := by
    change range (γ.subpath 0 t) ⊆ S
    rw [Path.range_subpath]
    rintro _ ⟨s, _, rfl⟩
    exact h.somePath_mem s
  let : PathConnectedSpace I :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).isPathConnected ⟨0, unitInterval.zero_mem⟩)
  refine ⟨range η, hη, isPathConnected_range η.continuous, ?_,
    ⟨γ t, η.target_mem_range, ht⟩, ?_⟩
  · simpa only [γ.source] using η.source_mem_range
  · exact disjoint_union_right.mpr ⟨hcut, hS.mono hη ball_subset_closedBall⟩

/-- Two paths attached to the same exterior set can be stopped at the two disk boundaries. -/
theorem top_truncate_arm {X : Type*} [MetricSpace X] {B S T : Set X} {p q : X} {R : ℝ}
    (hB : IsPathConnected B) (hBS : B ⊆ S) (hBT : B ⊆ T)
    (hS : IsPathConnected S) (hT : IsPathConnected T)
    (hSq : Disjoint S (closedBall q R)) (hTp : Disjoint T (closedBall p R))
    (hSp : (S ∩ ball p R).Nonempty) (hTq : (T ∩ ball q R).Nonempty) :
    ∃ K : Set X, B ⊆ K ∧ K ⊆ S ∪ T ∧ IsPathConnected K ∧
      Disjoint K (ball p R ∪ ball q R) ∧ (K ∩ closedBall p R).Nonempty ∧
      (K ∩ closedBall q R).Nonempty := by
  obtain ⟨a, ha⟩ := hB.nonempty
  obtain ⟨b, hbS, hbp⟩ := hSp
  obtain ⟨d, hdT, hdq⟩ := hTq
  have hap := Set.disjoint_left.mp hTp (hBT ha)
  have haq := Set.disjoint_left.mp hSq (hBS ha)
  obtain ⟨P, hPS, hP, haP, hPp, hPpq⟩ :=
    top_truncate_path_in (hS.joinedIn a (hBS ha) b hbS) hap hbp hSq
  obtain ⟨Q, hQT, hQ, haQ, hQq, hQqp⟩ :=
    top_truncate_path_in (hT.joinedIn a (hBT ha) d hdT) haq hdq hTp
  refine ⟨B ∪ P ∪ Q, fun _ hx => Or.inl (Or.inl hx), ?_, ?_, ?_, ?_, ?_⟩
  · exact union_subset (union_subset (hBS.trans subset_union_left)
      (hPS.trans subset_union_left)) (hQT.trans subset_union_right)
  · exact (hB.union hP ⟨a, ha, haP⟩).union hQ ⟨a, Or.inl ha, haQ⟩
  · have hBpq : Disjoint B (ball p R ∪ ball q R) :=
      disjoint_union_right.mpr ⟨hTp.mono hBT ball_subset_closedBall,
        hSq.mono hBS ball_subset_closedBall⟩
    rw [union_comm (ball q R)] at hQqp
    exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hBpq, hPpq⟩, hQqp⟩
  · exact hPp.mono (inter_subset_inter_left _ (fun _ hx => Or.inl (Or.inr hx)))
  · exact hQq.mono (inter_subset_inter_left _ subset_union_right)

end FPPFluctuations.Strip
