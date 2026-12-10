/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MillerDenseGraphs

/-!
# Avoiding graphs in a prescribed open strip

Density inside an open horizontal strip is enough to construct a graph
contained in that strip. A temporary dense enlargement outside the strip
allows the uniform-fusion theorem to apply; uniform approximation of the
middle height then ensures that every retained graph point belongs to the
original prescribed set. All countably many forbidden points are avoided.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample.MillerGraphs

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [ZeroDimensionalSpace X] [T1Space X] [SecondCountableTopology X] [Nonempty X]

omit [TopologicalSpace X] [CompactSpace X] [ZeroDimensionalSpace X] [T1Space X]
  [SecondCountableTopology X] in
/-- A countable subset cannot fill any open vertical strip. -/
theorem exists_strip_point_notMem {T : Set (X × ℝ)} (hT : T.Countable)
    {a b : ℝ} (hab : a < b) : ∃ p : X × ℝ, p.2 ∈ Ioo a b ∧ p ∉ T := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hcount := hT.image Prod.snd
  have hex : ∃ y ∈ Ioo a b, y ∉ Prod.snd '' T := by
    by_contra h
    push Not at h
    have hc : (Ioo a b).Countable := hcount.mono h
    exact (not_le_of_gt hab) (Cardinal.Real.Ioo_countable_iff.mp hc)
  obtain ⟨y, hy, hyT⟩ := hex
  exact ⟨(x, y), hy, fun hp ↦ hyT ⟨(x, y), hp, rfl⟩⟩

/-- Construct a continuous graph inside an open strip with dense exact trace and avoidance. -/
theorem exists_graph_in_strip (T H : Set (X × ℝ)) (hTc : T.Countable) (hH : H.Countable)
    (hdis : Disjoint H T) {a b : ℝ} (hab : a < b)
    (hT : {p : X × ℝ | p.2 ∈ Ioo a b} ⊆ closure T) :
    ∃ g : C(X, ℝ), (∀ x, g x ∈ Ioo a b) ∧ (∀ p ∈ H, g p.1 ≠ p.2) ∧
      Dense {x | (x, g x) ∈ T} := by
  classical
  let S : Set (X × ℝ) := {p | p.2 ∈ Ioo a b}
  let D : Set (X × ℝ) := T ∪ Sᶜ
  have hD : Dense D := by
    intro p
    by_cases hp : p ∈ S
    · exact closure_mono subset_union_left (hT hp)
    · exact subset_closure (Or.inr hp)
  obtain ⟨p, hpS, hpT⟩ := exists_strip_point_notMem hTc hab
  let K : Set (X × ℝ) := insert p (H ∩ S)
  have hKc : K.Countable := (hH.mono inter_subset_left).insert p
  have hKne : K.Nonempty := insert_nonempty _ _
  have hKD : Disjoint K D := by
    apply disjoint_left.mpr
    intro z hz hzD
    have hzS : z ∈ S := by
      rcases hz with rfl | hz
      · exact hpS
      · exact hz.2
    have hzT : z ∉ T := by
      rcases hz with rfl | hz
      · exact hpT
      · exact hdis.notMem_of_mem_left hz.1
    exact hzD.elim hzT (fun h ↦ h hzS)
  let f : C(X, ℝ) := ContinuousMap.const X ((a + b) / 2)
  obtain ⟨g, hgf, havoid, hdense⟩ := exists_dense_trace_graph_of_nonempty D K hD
    hKc hKne hKD f (show 0 < (b - a) / 4 by linarith)
  have hgS (x : X) : g x ∈ Ioo a b := by
    have hx := (ContinuousMap.dist_apply_le_dist x).trans_lt hgf
    change dist (g x) ((a + b) / 2) < (b - a) / 4 at hx
    rw [Real.dist_eq, abs_lt] at hx
    constructor <;> linarith [hx.1, hx.2]
  refine ⟨g, hgS, ?_, ?_⟩
  · intro z hz he
    have hzS : z ∈ S := by change z.2 ∈ Ioo a b; rw [← he]; exact hgS z.1
    exact havoid z (mem_insert_of_mem _ ⟨hz, hzS⟩) he
  · apply hdense.mono
    intro x hx
    exact hx.resolve_right (fun h ↦ h (hgS x))

omit [CompactSpace X] [ZeroDimensionalSpace X] [T1Space X]
  [SecondCountableTopology X] [Nonempty X] in
/-- A continuous graph intersects a closed set in a nowhere-dense horizontal set
if that closed set misses a dense exact trace on the graph. -/
theorem isNowhereDense_graph_preimage (g : C(X, ℝ)) {T R : Set (X × ℝ)}
    (hT : Dense {x | (x, g x) ∈ T}) (hR : IsClosed R) (hdis : Disjoint R T) :
    IsNowhereDense ((fun x ↦ (x, g x)) ⁻¹' R) := by
  have hc : Continuous (fun x ↦ (x, g x)) := continuous_id.prodMk g.continuous
  have hclosed : IsClosed ((fun x ↦ (x, g x)) ⁻¹' R) := hR.preimage hc
  rw [IsNowhereDense, hclosed.closure_eq]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨y, hy, hyT⟩ := hT.inter_open_nonempty _ isOpen_interior ⟨x, hx⟩
  have hyR := interior_subset (s := (fun x ↦ (x, g x)) ⁻¹' R) hy
  exact hdis.notMem_of_mem_left hyR hyT

end TopologyByExample.MillerGraphs
