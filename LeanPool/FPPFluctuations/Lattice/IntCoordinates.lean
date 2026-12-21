/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Convex.Defs
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates.Frame
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Intrinsic lattice coordinates

The width and reduced norm identities are from the coordinate conventions of
`paper/lattice/intrinsic.tex`, lines 187–220. Durations and the central cheap event
use the rounded lattice endpoints of the cheap-crossing proposition.
-/

public section

namespace FPPLattice

open CurvatureVariance

/-- The comparison factor for a displacement of relative length `r`. -/
@[expose] noncomputable def intTimeFactor (r : ℝ) : ℝ :=
  if r ≤ 1 then r ^ (1 / 10 : ℝ) else Real.sqrt r

/-- The width lies between the natural squared scale and `q` times the natural scale. -/
theorem int_width_bounds (μ : PtNorm 1) {s q w : ℝ} (hs : 0 < s) (hw : 0 < w)
    (t : ℝ) (hq : scaleR μ s t ≤ q) (heq : s * secondDiff μ t (w / s) = q) :
    scaleR μ s t ^ 2 ≤ w ∧ w ≤ q * scaleR μ s t ∧ q * scaleR μ s t ≤ q ^ 2 := by
  obtain ⟨hR, hReq⟩ := scaleR_spec μ hs t
  obtain ⟨hlower, hupper⟩ := sq_le_and_le_mul_of_secondDiff_eq μ hs hR hq hw hReq heq
  exact ⟨hlower, hupper, by simpa only [pow_two] using
    mul_le_mul_of_nonneg_left hq (hR.le.trans hq)⟩

private theorem int_pt2_smul (c a b : ℝ) : c • pt2 a b = pt2 (c * a) (c * b) := by
  apply WithLp.ofLp_injective
  apply Prod.ext <;> rfl

/-- Homogeneity gives the reduced norm of a forward displacement in the scaled chart. -/
theorem int_reduced_norm (μ : PtNorm 1) {s q w r : ℝ} (hs : 0 < s) (_hq : 0 < q)
    (_hw : 0 < w) (hr : 0 < r) (t x : ℝ) (heq : s * secondDiff μ t (w / s) = q) :
    (μ.val (pt2 (s * r) (t * (s * r) + w * x)) -
      (s * r * slopeCost μ t + symmSecant μ t (w / s) * (w * x))) / q =
      r * reducedSlopeCost μ t (w / s) (x / r) := by
  have htransverse : s * r * (w / s * (x / r)) = w * x := by
    field_simp [hs.ne', hr.ne']
  have hpoint : pt2 (s * r) (t * (s * r) + w * x) =
      (s * r) • pt2 1 (t + w / s * (x / r)) := by
    rw [int_pt2_smul, mul_one, mul_add, htransverse, mul_comm (s * r) t]
  have hd : secondDiff μ t (w / s) = q / s :=
    (eq_div_iff hs.ne').2 (by simpa only [mul_comm] using heq)
  rw [hpoint, map_smul_eq_mul, Real.norm_of_nonneg (mul_pos hs hr).le]
  change (s * r * slopeCost μ (t + w / s * (x / r)) -
    (s * r * slopeCost μ t + symmSecant μ t (w / s) * (w * x))) / q = _
  rw [reducedSlopeCost, hd, ← htransverse]
  rw [div_div_eq_mul_div]
  ring

/-- The number of lattice steps in a strip of relative duration `h`. -/
@[expose] noncomputable def intDuration (h : ℚ) (n : ℕ) : ℕ :=
  (⌊(h : ℝ) * n⌋ : ℤ).toNat

/-- A central crossing cheaper than its shape cost by `η` times the natural scale. -/
@[expose] noncomputable def intCheapEvent (μ : PtNorm 1) (n : ℕ) (t : ℝ) (h : ℚ) (η : ℝ) :
    Set (Config 1) :=
  let m := intDuration h n
  {ω | (passageTime ω 0 (vtx m (round ((m : ℝ) * t))) : ℝ) <
    (m : ℝ) * slopeCost μ t - η * scaleR μ n t}

end FPPLattice
