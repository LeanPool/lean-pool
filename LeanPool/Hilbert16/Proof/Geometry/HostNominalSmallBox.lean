/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostNominalSaddleChartData

/-! # Small nominal closed boxes inside prescribed vertex neighborhoods

Source: §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- Nominal closed double-size boxes fit in any open neighborhood of the vertex,
with their open triple-size boxes still lying in the common chart square.

Source: §2.4, lines 253–280, the finite compact-separation step in the omitted
cyclic neighborhood construction. DAG: G11B_HostNominalSmallBox.
Proof: the chart is continuous at the origin, which lies in its source. Pull back
the prescribed open neighborhood and choose a positive metric ball contained in it.
Choose each face coordinate smaller than one quarter of the ball radius, the chart
radius and its prescribed upper bound. The product norm is the maximum of the two
absolute coordinates, so the closed double-size rectangle lies strictly in that ball.
The triple-size rectangle lies strictly in the common chart square. -/
theorem HostNominalSaddleChartData.smallPositiveBox
    {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    {D₀ : HostSectionGaps.Data d T} {k : Edge s}
    (C : HostNominalSaddleChartData D₀ k)
    (O : Set Plane) (hO : IsOpen O) (hvertex : HostSectionGaps.vertexPoint d k ∈ O)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ u v : ℝ, 0 < u ∧ u < a ∧ 0 < v ∧ v < b ∧
      3 * u < C.radius ∧ 3 * v < C.radius ∧
      C.H 0 '' (Icc (0 : ℝ) (2 * u) ×ˢ Icc (0 : ℝ) (2 * v)) ⊆ O := by
  obtain ⟨_, h0, _, hr, _, hsrc, _⟩ := C.valid
  have hzero : (0 : ℝ × ℝ) ∈ (C.H 0).source :=
    (hsrc 0 h0).1 ⟨⟨by simpa using hr, hr⟩, ⟨by simpa using hr, hr⟩⟩
  have hpre : (C.H 0) ⁻¹' O ∈ 𝓝 (0 : ℝ × ℝ) :=
    ((C.H 0).continuousAt hzero).preimage_mem_nhds
      (hO.mem_nhds (by rw [(hsrc 0 h0).2]; exact hvertex))
  obtain ⟨r, hrpos, hrsub⟩ := Metric.mem_nhds_iff.mp hpre
  let u := min a (min C.radius r) / 4
  let v := min b (min C.radius r) / 4
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hua : 4 * u ≤ a := by dsimp [u]; linarith [min_le_left a (min C.radius r)]
  have hvb : 4 * v ≤ b := by dsimp [v]; linarith [min_le_left b (min C.radius r)]
  have hurad : 4 * u ≤ C.radius := by
    dsimp [u]
    linarith [min_le_right a (min C.radius r), min_le_left C.radius r]
  have hvrad : 4 * v ≤ C.radius := by
    dsimp [v]
    linarith [min_le_right b (min C.radius r), min_le_left C.radius r]
  have hur : 4 * u ≤ r := by
    dsimp [u]
    linarith [min_le_right a (min C.radius r), min_le_right C.radius r]
  have hvr : 4 * v ≤ r := by
    dsimp [v]
    linarith [min_le_right b (min C.radius r), min_le_right C.radius r]
  refine ⟨u, v, hu, by linarith, hv, by linarith, by linarith, by linarith, ?_⟩
  rintro z ⟨w, hw, rfl⟩
  apply hrsub
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
  constructor
  · rw [Real.norm_eq_abs, abs_of_nonneg hw.1.1]
    linarith [hw.1.2]
  · rw [Real.norm_eq_abs, abs_of_nonneg hw.2.1]
    linarith [hw.2.2]

end Hilbert16.HostCyclicPassage
