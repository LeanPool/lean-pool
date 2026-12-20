/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.MidpointLiftedPaths
public import LeanPool.TwoHarmonicPrice.NativePhysicalFrontierMeasure
public import Mathlib.Analysis.Normed.Group.AddCircle

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! # The shorter angle on the actual visible torus coordinate -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace C201.AppendixB

/-- The shorter geodesic displacement of the real lift reduced modulo 2π. -/
def physicalShorterAngle (z : ℝ) : ℝ :=
  ‖(z : AddCircle (2 * Real.pi))‖

theorem continuous_physicalShorterAngle : Continuous physicalShorterAngle :=
  (AddCircle.continuous_mk' (2 * Real.pi)).norm

theorem physicalShorterAngle_nonneg (z : ℝ) : 0 ≤ physicalShorterAngle z :=
  norm_nonneg _

theorem physicalShorterAngle_le_pi (z : ℝ) : physicalShorterAngle z ≤ Real.pi := by
  have hp : 0 < (2 : ℝ) * Real.pi := by positivity
  calc
    physicalShorterAngle z ≤ |2 * Real.pi| / 2 :=
      AddCircle.norm_le_half_period (2 * Real.pi) (x := (z : AddCircle (2 * Real.pi))) hp.ne'
    _ = Real.pi := by rw [abs_of_pos hp]; ring

theorem physicalShorterAngle_le_abs (z : ℝ) : physicalShorterAngle z ≤ |z| := by
  rw [← Real.norm_eq_abs]
  exact QuotientAddGroup.norm_mk_le_norm

/-- Every integer-frequency cosine is unchanged by the shorter-angle fold. -/
theorem cos_physicalShorterAngle (n : ℕ) (z : ℝ) :
    Real.cos ((n : ℝ) * physicalShorterAngle z) = Real.cos ((n : ℝ) * z) := by
  rw [physicalShorterAngle, AddCircle.norm_eq]
  let k : ℤ := round ((2 * Real.pi)⁻¹ * z)
  change Real.cos ((n : ℝ) * |z - (k : ℝ) * (2 * Real.pi)|) = _
  have hs :
    (n : ℝ) * |z - (k : ℝ) * (2 * Real.pi)| = |(n : ℝ) * (z - (k : ℝ) * (2 * Real.pi))| := by
    simp only [abs_mul, abs_of_nonneg (show 0 ≤ (n : ℝ) from Nat.cast_nonneg n)]
  rw [hs, Real.cos_abs]
  have h :
    (n : ℝ) * (z - (k : ℝ) * (2 * Real.pi)) =
      (n : ℝ) * z + ((-(n : ℤ) * k : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [h, Real.cos_add_int_mul_two_pi]

/-- For the literal quotient path this fold equals the native distance
between the actual visible start and endpoint. -/
theorem physicalShorterAngle_torus_endpoint {d : ℕ} (period : Fin d → ℝ) (vis : Fin d)
    (hperiod : period vis = 2 * Real.pi)
    (p : LiftedPathTorus period × BasedRealPath (Fin d → ℝ)) :
    physicalShorterAngle (p.2.1 1 vis) =
      ‖p.1 vis + (liftedPathTorusQuotient period (p.2.1 1)) vis - p.1 vis‖ := by
  rw [add_comm, add_sub_cancel_right]
  change physicalShorterAngle (p.2.1 1 vis) = ‖(p.2.1 1 vis : AddCircle (period vis))‖
  generalize p.2.1 1 vis = z
  rw [hperiod]
  rfl

/-- Epigraph feasibility expressed directly using the real lifted endpoint
cosines, after folding to the actual shorter angle for the generator law. -/
theorem physicalFrontierEpigraph_mem_of_real_displacement {Ω : Type*} [MeasurableSpace Ω]
    {S : Measure Ω} [IsProbabilityMeasure S] {m σ : ℝ} {u Z : Ω → ℝ} (hm : 0 < m)
    (hZmeas : Measurable Z) (hu : Measurable u) (hu₀ : ∀ ω, 0 ≤ u ω)
    (hZ : Integrable (fun ω => (Z ω) ^ 2 * midpointWeight (u ω)) S)
    (hweighted : (∫ ω, (Z ω) ^ 2 * midpointWeight (u ω) ∂S) ≤ 2 * m)
    (hentropy : Integrable (fun ω => 2 * (u ω * Real.tanh (u ω))) S)
    (hbudget : (∫ ω, 2 * (u ω * Real.tanh (u ω)) ∂S) ≤ σ) :
    ((1 - physicalFrontierCorrelation S 1 Z) / m, (1 - physicalFrontierCorrelation S 2 Z) / m,
        σ / m) ∈
      frontierEpigraph := by
  have hmem :=
    physicalFrontierEpigraph_mem (l := physicalShorterAngle ∘ Z) hm
      (continuous_physicalShorterAngle.measurable.comp hZmeas) hu
      (fun ω => physicalShorterAngle_nonneg (Z ω)) (fun ω => physicalShorterAngle_le_pi (Z ω))
      hu₀ (fun ω => physicalShorterAngle_le_abs (Z ω)) hZ hweighted hentropy hbudget
  simpa only [physicalFrontierCorrelation, Function.comp_apply,
    cos_physicalShorterAngle] using hmem

end C201.AppendixB
