/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates.Frame
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import LeanPool.FPPFluctuations.Lattice.Curv
import LeanPool.FPPFluctuations.Lattice.ScCell.Geometry
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Tangent reduction, anchor comparisons, and the natural width for the cost window. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice

/-- The subtracted tangent functional is additive along consecutive displacements. -/
theorem profileCost_tangentLine_comp (μ : PtNorm 1) (t b : ℝ) (x y z : Vertex 1) :
    tangentLine μ t b (z - x) = tangentLine μ t b (y - x) + tangentLine μ t b (z - y) := by
  simp only [tangentLine, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
  ring

/-- Triangle inequality for free passage times with a common tangent subtracted. -/
theorem profileCost_reduced_triangle (μ : PtNorm 1) (t b : ℝ) (ω : Config 1)
    (x y z : Vertex 1) :
    (passageTime ω x z : ℝ) - tangentLine μ t b (z - x) ≤
      ((passageTime ω x y : ℝ) - tangentLine μ t b (y - x)) +
        ((passageTime ω y z : ℝ) - tangentLine μ t b (z - y)) := by
  have hp : (passageTime ω x z : ℝ) ≤ (passageTime ω x y : ℝ) + (passageTime ω y z : ℝ) := by
    exact_mod_cast passageTime_triangle ω x y z
  rw [profileCost_tangentLine_comp μ t b x y z]
  linarith only [hp]

/-- At positive time displacement the deterministic profile equals the norm minus its tangent. -/
theorem profileCost_K_eq_norm_sub (μ : PtNorm 1) (t : ℝ) (x y : Vertex 1)
    (hl : 0 < (y - x).1) :
    profileK μ t ((y - x).1 : ℝ) (lineOffset t 0 (y - x)) =
      μ.val (point y - point x) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) := by
  let d := y - x
  let m := d.1.toNat
  have hmZ : (m : ℤ) = d.1 := Int.toNat_of_nonneg hl.le
  have hdpos : 0 < d.1 := hl
  have hm : 1 ≤ m := by omega
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt hm)
  have hd : vtx (m : ℤ) (d.2 0) = d := by rw [hmZ, scCell_vtx_self]
  rw [← point_sub]
  change profileK μ t (d.1 : ℝ) (lineOffset t 0 d) = μ.val (point d) - tangentLine μ t _ d
  rw [← hd, norm_point_vtx_eq_mul_slopeCost μ m hm]
  change profileK μ t (m : ℝ) ((d.2 0 : ℝ) - 0 - t * m) =
    (m : ℝ) * slopeCost μ ((d.2 0 : ℝ) / m) -
      (slopeCost μ t * m + deriv (slopeCost μ) t * ((d.2 0 : ℝ) - t * m))
  rw [profileK_eq μ t hm₀.ne']
  have he : t + ((d.2 0 : ℝ) - 0 - t * m) / m = (d.2 0 : ℝ) / m := by
    field_simp
    ring
  rw [he]
  ring

/-- On a cap, the bound in secant coordinates transfers to the tangent coordinates. -/
theorem profileCost_cap_tangent_le (μ : PtNorm 1) (t b : ℝ) {q w d U : ℝ}
    (hq : 0 < q) (hw : 0 < w)
    (hs : |b - deriv (slopeCost μ) t| ≤ q / w) (ω : Config 1) (x y : Vertex 1)
    (hxy : |lineOffset t 0 (y - x)| ≤ d * w)
    (hcap : intFreeCost μ t b q hq ω x y ≤ U) :
    (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤ (U + d) * q := by
  have hp := (div_le_iff₀ hq).mp hcap
  simp only [scLinear] at hp
  have herr : (b - deriv (slopeCost μ) t) * lineOffset t 0 (y - x) ≤ d * q := calc
    _ ≤ |(b - deriv (slopeCost μ) t) * lineOffset t 0 (y - x)| := le_abs_self _
    _ ≤ q / w * (d * w) := by
      rw [abs_mul]
      exact mul_le_mul hs hxy (abs_nonneg _) (div_nonneg hq.le hw.le)
    _ = d * q := by field_simp
  rw [tangentLine] at ⊢
  change (passageTime ω x y : ℝ) - _ ≤ U * q at hp
  have he : tangentLine μ t b (y - x) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) =
      (b - deriv (slopeCost μ) t) * lineOffset t 0 (y - x) := by
    simp only [tangentLine, lineOffset, sub_zero]
    ring
  rw [tangentLine, tangentLine] at he
  linarith only [hp, he, herr, show (U + d) * q = U * q + d * q by ring]

/-- The growth inequality bounds the whole envelope at the natural width. -/
theorem profileCost_envelope_bounds (μ : PtNorm 1) (t : ℝ) {s c : ℝ}
    (hs : 1 ≤ s) (hc : 0 < c)
    (hg : ∀ r : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t) :
    scaleR μ s t ≤ envelopeB μ (1 / 10) 1 s t ∧
      envelopeB μ (1 / 10) 1 s t ≤ c⁻¹ * scaleR μ s t := by
  constructor
  · have h := scaleRA_le_envelopeB μ (by norm_num : (0 : ℝ) < 1 / 10) zero_lt_one hs t
    rwa [scaleRA_one] at h
  · apply envelopeB_le_of_forall μ hs t
    intro r hr hrs
    rw [scaleRA_one, ← div_eq_inv_mul, le_div_iff₀ hc]
    simpa only [mul_assoc, mul_comm c] using hg r hr hrs

end FPPCurvature
