/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Root.Minimizers
public import LeanPool.FPPFluctuations.Curvature.Profile.Root.Cells
import LeanPool.FPPFluctuations.Curvature.Profile.Root.Geometry
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Cutting at an arbitrary visit controls the displacement at the final scale. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph
open scoped NNReal ENNReal

theorem profileRoot_cells_bot_lt (μ : PtNorm 1) (t : ℝ) (N : ℕ) {a A b : ℝ}
    (hN : 1 ≤ N) (ha : 0 ≤ a) (ω : Config 1)
    (hω : ProfileRootCellsGood μ t N a A b ω) :
    ⊥ < regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω := by
  let Q := scaleR μ N t
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hQ : 0 < Q := (FPPLattice.Provider.scaleR_spec μ hn t).1
  refine (EReal.bot_lt_coe (-A * b * Q)).trans_le ?_
  apply profileRoot_le_regFlat
  intro j π _hπ
  have h := hω (vtx 0 0) (vtx N j) π (by simp [vtx]) (by simp [vtx])
    (Int.natCast_nonneg N) le_rfl
  have h₀ : lineOffset t 0 (vtx 0 0) = 0 := by simp [lineOffset, vtx]
  rw [h₀, abs_zero, mul_zero, zero_div, sub_zero] at h
  have hnon := div_nonneg
    (mul_nonneg ha (abs_nonneg (lineOffset t 0 (vtx N j - vtx 0 0)))) hQ.le
  exact (by linarith only [hnon] : -A * b * Q ≤ _).trans h

/-- A bound on the total reduced cost bounds every visit between the faces. -/
theorem profileRoot_abs_offset_le_of_cells (μ : PtNorm 1) (t : ℝ) (N : ℕ) {a A b M : ℝ}
    (hN : 1 ≤ N) (ha : 0 < a) (ω : Config 1)
    (hω : ProfileRootCellsGood μ t N a A b ω)
    {j : ℤ} (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j))
    (hcost : reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ M * b * scaleR μ N t)
    {z : Vertex 1} (hz : z ∈ π.support) (hz₀ : 0 ≤ z.1) (hzN : z.1 ≤ N) :
    |lineOffset t 0 z| ≤ (2 * (M + 2 * A) / a) * b * scaleW μ N t := by
  let Q := scaleR μ N t
  let p := deriv (slopeCost μ) t
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hQ : 0 < Q := (FPPLattice.Provider.scaleR_spec μ hn t).1
  obtain ⟨i, rfl, _⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  have hzR : ((π.getVert i).1 : ℝ) ≤ N := by exact_mod_cast hzN
  have h₀ : lineOffset t 0 (vtx 0 0) = 0 := by simp [lineOffset, vtx]
  have hpre := hω (vtx 0 0) (π.getVert i) (π.take i) (by simp [vtx])
    (by simp [vtx]) hz₀ hzR
  rw [h₀, abs_zero, mul_zero, zero_div, sub_zero,
    show π.getVert i - vtx 0 0 = π.getVert i by
      exact (congrArg (fun x : Vertex 1 => π.getVert i - x) profileRoot_vtx_origin).trans (sub_zero
        _)] at hpre
  have hpost := hω (π.getVert i) (vtx N j) (π.drop i) hz₀ hzR hzN le_rfl
  have hnon := div_nonneg (mul_nonneg ha.le
    (abs_nonneg (lineOffset t 0 (vtx N j - π.getVert i)))) hQ.le
  have hsplit := profileRoot_reducedCost_take_add_drop μ t p ω π i
  have hh : a / 2 * |lineOffset t 0 (π.getVert i)| / Q ≤ (M + 2 * A) * b * Q := by
    change reducedCost μ t p ω π ≤ M * b * Q at hcost
    have hc := (add_le_add hpre hpost).trans (hsplit.le.trans hcost)
    change a * |lineOffset t 0 (π.getVert i)| / Q - A * b * Q +
      (a * |lineOffset t 0 (vtx N j - π.getVert i)| / Q -
        a / 2 * |lineOffset t 0 (π.getVert i)| / Q - A * b * Q) ≤ M * b * Q at hc
    linarith only [hc, hnon, show (M + 2 * A) * b * Q = M * b * Q + 2 * (A * b * Q) by ring,
      show a * |lineOffset t 0 (π.getVert i)| / Q =
        2 * (a / 2 * |lineOffset t 0 (π.getVert i)| / Q) by ring]
  rw [show (2 * (M + 2 * A) / a) * b * scaleW μ N t = (M + 2 * A) * b * Q * Q / (a / 2) by
    dsimp [scaleW, Q]; ring]
  apply (le_div_iff₀ (show 0 < a / 2 by positivity)).2
  rw [mul_comm _ (a / 2)]
  exact (div_le_iff₀ hQ).mp hh

end FPPCurvature
