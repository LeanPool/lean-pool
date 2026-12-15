/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.AnalyticFamily.JointRegularity
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic.Linarith

/-! # C2Rectangle -/

@[expose] public section

namespace Hilbert16.PositiveWordFamily

/-- A common C² rectangle for a word family legal on a compact set at parameter zero.
Source: §1.1, lines 53–78 and §3.3, line 379 of the source TeX.
Proof: joint C² regularity at each point of `{0} × K` follows by the preceding
finite-composition theorem. The set of C² points is open since the order is finite.
The compact tube lemma gives a parameter neighborhood whose product with a
neighborhood of K lies in this open set. Choose a closed symmetric interval inside
that parameter neighborhood, shrinking its positive radius below the supplied bound. -/
theorem exists_contDiffOn_rectangle (W : PositiveWordFamily) (K : Set ℝ)
    (hK : IsCompact K) (ha : AnalyticOn W {0}) (hl : (word W 0).LegalOn K)
    (R : ℝ) (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∃ Ω : Set (ℝ × ℝ), IsOpen Ω ∧
      Set.Icc (-r) r ×ˢ K ⊆ Ω ∧
      ContDiffOn ℝ 2 (fun z : ℝ × ℝ ↦ (word W z.1).eval z.2) Ω := by
  let H : ℝ × ℝ → ℝ := fun z ↦ (word W z.1).eval z.2
  let Ω := {z | ContDiffAt ℝ 2 H z}
  have ho : IsOpen Ω := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact (show ContDiffAt ℝ 2 H z from hz).eventually (by simp)
  have hm : Ω ∈ nhds (0 : ℝ) ×ˢ nhdsSet K := by
    apply hK.mem_prod_nhdsSet_of_forall
    intro x hx
    rw [← nhds_prod_eq]
    apply ho.mem_nhds
    apply contDiffAt_eval W 0 x ha
    intro y hy k hk
    exact hl y (by simpa only [Set.mem_singleton_iff.mp hy] using hx) k hk
  rcases Filter.mem_prod_iff.mp hm with ⟨T, hT, V, hV, hTV⟩
  obtain ⟨d, hd, hdT⟩ := Metric.mem_nhds_iff.mp hT
  let r := min R (d / 2)
  have hr : 0 < r := lt_min hR (half_pos hd)
  refine ⟨r, hr, min_le_left _ _, Ω, ho, ?_,
    fun z hz ↦ (show ContDiffAt ℝ 2 H z from hz).contDiffWithinAt⟩
  intro z hz
  apply hTV
  refine ⟨hdT ?_, mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hV z.2 hz.2)⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  have hab : |z.1| ≤ r := abs_le.mpr hz.1
  exact hab.trans_lt (lt_of_le_of_lt (min_le_right R (d / 2)) (by linarith))

end Hilbert16.PositiveWordFamily
