/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith

/-! # Persistence of open support on a moving compact time interval
Source: manuscript §2.4, lines 269–280, expanded in PROOF_ROUTE Section 2 items 4–5.
-/

@[expose] public section

open Set
open scoped Topology

namespace Hilbert16

/-- A family of paths remains in an open support on its moving closed time interval
near a reference parameter. Only continuity of the normalized paths at the reference
parameter is required; no continuity of the total extensions outside the intervals
is used.

Source: the compact support argument for regular passages in manuscript §2.4,
lines 269–280. DAG: G11_MovingIntervalSupport.

Proof: normalize each interval by `a(w) + t * (b(w) - a(w))`, for `t ∈ [0,1]`.
Continuity and openness give a neighborhood of each point of the compact base fiber
on which the normalized path lies in the support. The compact tube lemma gives one
parameter neighborhood that works for the whole fiber. Intersect with the original
open parameter domain. Every time in the moving interval is the image of
`(time - a(w)) / (b(w) - a(w)) ∈ [0,1]`, since the interval has positive length.
-/
theorem movingIntervalSupport {P E : Type*} [TopologicalSpace P] [TopologicalSpace E]
    (U : Set P) (z : P) (hU : IsOpen U) (hz : z ∈ U)
    (a b : P → ℝ) (c : P → ℝ → E) (S : Set E) (hS : IsOpen S)
    (hab : ∀ w ∈ U, a w < b w)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1,
      ContinuousAt (fun q : P × ℝ ↦ c q.1 (a q.1 + q.2 * (b q.1 - a q.1))) (z, t))
    (hbase : ∀ t ∈ Icc (a z) (b z), c z t ∈ S) :
    ∃ V : Set P, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧
      ∀ w ∈ V, ∀ t ∈ Icc (a w) (b w), c w t ∈ S := by
  have htube : {q : P × ℝ | c q.1 (a q.1 + q.2 * (b q.1 - a q.1)) ∈ S} ∈
      nhds z ×ˢ nhdsSet (Icc (0 : ℝ) 1) := by
    apply isCompact_Icc.mem_prod_nhdsSet_of_forall
    intro t ht
    rw [← nhds_prod_eq]
    apply (hc t ht).preimage_mem_nhds
    apply hS.mem_nhds
    apply hbase
    have hpos := hab z hz
    constructor <;> nlinarith [ht.1, ht.2]
  obtain ⟨W, hW, K, hK, hWK⟩ := Filter.mem_prod_iff.mp htube
  obtain ⟨V, hVW, hV, hzV⟩ := mem_nhds_iff.mp hW
  refine ⟨U ∩ V, hU.inter hV, ⟨hz, hzV⟩, inter_subset_left, ?_⟩
  intro w hw t ht
  have hpos : 0 < b w - a w := sub_pos.mpr (hab w hw.1)
  have hr : (t - a w) / (b w - a w) ∈ Icc (0 : ℝ) 1 := by
    exact ⟨div_nonneg (sub_nonneg.mpr ht.1) hpos.le,
      (div_le_one hpos).mpr (sub_le_sub_right ht.2 _)⟩
  have hm := hWK (a := (w, (t - a w) / (b w - a w)))
    ⟨hVW hw.2, subset_of_mem_nhdsSet hK hr⟩
  change c w (a w + (t - a w) / (b w - a w) * (b w - a w)) ∈ S at hm
  simpa only [div_mul_cancel₀ _ (ne_of_gt hpos), add_sub_cancel] using hm

end Hilbert16
