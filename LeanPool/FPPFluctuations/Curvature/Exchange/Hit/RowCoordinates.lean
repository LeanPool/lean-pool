/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.Bands
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.Geometry
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.RowTime
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact row coordinates at the even number of layers in a marked radius. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

/-- Row spans and starting times at an even number of layers per radius. -/
theorem hit_row_spans_and_starts {L : ℕ} (o : Site) (r : ℝ) (s : ℕ)
    (hL : (L : ℝ) ≠ 0) (hr : r = 2 * s * L) :
    (∀ i : Fin 4, (rowLayers L r i : ℝ) * L = rowLength i * r) ∧
    (∀ i : Fin 4, (((rowCut L r o i - o.1 : ℤ) * L : ℤ) : ℝ) = rowStart i * r) := by
  obtain ⟨hstart, hend⟩ := hit_row_bands o s hL hr
  have he (i : Fin 4) :
      (((rowCut L r o i + rowLayers L r i - rowCut L r o i : ℤ) : ℝ)) * L =
        rowLength i * r := by
    conv_lhs => rw [hend, hstart]
    fin_cases i <;> norm_num [rowLength, hr] <;> ring_nf
    all_goals exact Or.inl trivial
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simpa only [add_sub_cancel_left, Int.cast_natCast] using he i
  · rw [hstart]
    fin_cases i <;> norm_num [rowStart, hr] <;> ring

/-- Every vertex of a row segment lies in the prescribed time span, measured from the
original option site. -/
theorem hit_row_segment_scaledU (μ : PtNorm 1) (t r : ℝ) {L d : ℕ} (o : Site) (i : Fin 4)
    (hL : 1 ≤ L) (hr : 0 < r)
    (hspan : (rowLayers L r i : ℝ) * L = rowLength i * r)
    (hstart : (((rowCut L r o i - o.1 : ℤ) * L : ℤ) : ℝ) = rowStart i * r)
    {S H ε : ℝ} {f : ℝ → ℝ} {c : ℝ} {box : Set (Vertex 1)} {ω : Config 1}
    {u v : Vertex 1} {p : (latticeGraph 1).Walk u v} {a b n : ℕ}
    (hseg : RowSegment μ t r (rowLength i) L (rowCut L r o i) (rowLayers L r i)
      (rowBase t L d r o i) S H ε f c box ω p a b)
    (han : a ≤ n) (hnb : n ≤ b) :
    rowStart i ≤ scaledU (siteVertex L d o) r (p.getVert n) ∧
      scaledU (siteVertex L d o) r (p.getVert n) ≤ rowStart i + rowLength i := by
  obtain ⟨hlo, hhi⟩ := hit_row_time_interval μ t r (rowLength i) hr hL hspan hseg n han hnb
  rw [hit_scaledU_add_channelTime r L d o i (p.getVert n) hr.ne' hstart]
  exact ⟨le_add_of_nonneg_right hlo, add_le_add_right hhi _⟩

end FPPCurvature
