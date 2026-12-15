/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Lattice.IntCells.Mesh
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.ScCell.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A mesh for both cap orientations in the profile cost window (pl:2480). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Mesh coordinates based on a time and transverse origin. -/
noncomputable def profileCostMeshIndex (a : ℤ) (h t m w d : ℝ) (x : Vertex 1) : ℤ × ℤ :=
  (⌊((x.1 : ℝ) - a) / (m * d)⌋, ⌊lineOffset t h x / (w * d)⌋)

/-- A rounded anchor one cap length before or after a mesh point. -/
noncomputable def profileCostMeshAnchor (a : ℤ) (h t m w d : ℝ) (i : ℤ × ℤ) (back : Bool) :
    Vertex 1 :=
  intCellAnchor m t w a (if back then d * i.1 - 1 else d * i.1 + 1) (h / w + d * i.2)

private theorem profileCost_abs_floor_mul_sub {x d : ℝ} (hd : 0 < d) :
    |x - d * (⌊x / d⌋ : ℝ)| ≤ d := by
  have hlo := (le_div_iff₀ hd).mp (Int.floor_le (x / d))
  have hhi := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (x / d))
  exact abs_le.mpr ⟨by linarith only [hlo, hd, mul_comm d (⌊x / d⌋ : ℝ)],
    by linarith only [hhi, mul_comm d (⌊x / d⌋ : ℝ),
      show ((⌊x / d⌋ : ℝ) + 1) * d = (⌊x / d⌋ : ℝ) * d + d by ring]⟩

/-- Every mesh cell fits in the caps from both of its rounded anchors. -/
theorem profileCost_mesh_cover {m t w θ : ℝ} (hm : 0 < m) (hw : 0 < w) (hθ : 0 < θ)
    (htime : 1 ≤ θ * m) (hheight : 1 ≤ θ * w) (a : ℤ) (h : ℝ) (x : Vertex 1) (back : Bool) :
    let i := profileCostMeshIndex a h t m w (θ / 2) x
    let u := profileCostMeshAnchor a h t m w (θ / 2) i back
    let v := if back then x - u else u - x
    |(v.1 : ℝ) - m| ≤ θ * m ∧ |lineOffset t 0 v| ≤ θ * w := by
  dsimp only
  let d := θ / 2
  let i := profileCostMeshIndex a h t m w d x
  have hd : 0 < d := half_pos hθ
  have htime' : |((x.1 : ℝ) - a) / m - d * i.1| ≤ d := by
    have he : (((x.1 : ℝ) - a) / m) / d = ((x.1 : ℝ) - a) / (m * d) := by rw [div_div]
    simpa only [he, i, profileCostMeshIndex] using
      (profileCost_abs_floor_mul_sub (x := ((x.1 : ℝ) - a) / m) hd)
  have hheight' : |scCoordY t w x - (h / w + d * i.2)| ≤ d := by
    have he : scCoordY t w x - (h / w + d * i.2) = lineOffset t h x / w - d * i.2 := by
      unfold scCoordY lineOffset
      field_simp
      ring
    rw [he]
    simpa only [div_div, i, profileCostMeshIndex] using
      (profileCost_abs_floor_mul_sub (x := lineOffset t h x / w) hd)
  have H := intCell_anchor_cover hm hw htime hheight a x (d * i.1) (h / w + d * i.2) back htime'
    hheight'
  simpa only [profileCostMeshAnchor, lineOffset, sub_zero, i, d] using H

/-- Absolute index size is at most one more than the absolute coordinate. -/
theorem profileCost_abs_floor_le (x : ℝ) : |(⌊x⌋ : ℝ)| ≤ |x| + 1 := by
  exact abs_le.mpr ⟨by linarith only [Int.lt_floor_add_one x, neg_abs_le x],
    by linarith only [Int.floor_le x, le_abs_self x]⟩

/-- Coordinates that enumerate all sites without retaining the absolute location of the reference
line.
-/
noncomputable def profileCostSiteIndex (a : ℤ) (h t : ℝ) (x : Vertex 1) : ℤ × ℤ :=
  (x.1 - a, x.2 0 - ⌊h + t * x.1⌋)

/-- Vertex with the indicated integer coordinates relative to the reference line. -/
noncomputable def profileCostSite (a : ℤ) (h t : ℝ) (i : ℤ × ℤ) : Vertex 1 :=
  vtx (a + i.1) (⌊h + t * (a + i.1 : ℤ)⌋ + i.2)

theorem profileCost_site_index (a : ℤ) (h t : ℝ) (x : Vertex 1) :
    profileCostSite a h t (profileCostSiteIndex a h t x) = x := by
  simpa only [profileCostSite, profileCostSiteIndex, add_sub_cancel, add_sub_cancel_left] using
    scCell_vtx_self x

theorem profileCost_site_index_height (a : ℤ) (h t : ℝ) (x : Vertex 1) :
    |((profileCostSiteIndex a h t x).2 : ℝ)| ≤ |lineOffset t h x| + 1 := by
  simp only [profileCostSiteIndex, Int.cast_sub]
  let b := h + t * (x.1 : ℝ)
  change |(x.2 0 : ℝ) - (⌊b⌋ : ℝ)| ≤ _
  have hlo := Int.floor_le b
  have hhi := Int.lt_floor_add_one b
  calc
    _ = |lineOffset t h x + (b - (⌊b⌋ : ℝ))| := by
      congr 1
      unfold lineOffset b
      ring
    _ ≤ |lineOffset t h x| + |b - (⌊b⌋ : ℝ)| := abs_add_le _ _
    _ ≤ |lineOffset t h x| + 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith only [hhi]

end FPPCurvature
