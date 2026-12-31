/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Process.WeakCocycleUniformLower
public import LeanPool.LPPCommonDirection.Busemann.Process.WeakDriftMajorant
public import LeanPool.LPPCommonDirection.Busemann.Process.ExtremeDriftPinning
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.ProcessShift
import LeanPool.LPPCommonDirection.Busemann.Process.ShiftTopology

/-!
# A lower cocycle estimate at an extreme tilt

An extreme supporting tilt determines the random drift in the uniform lower cocycle estimate.
This gives the fixed-tilt bound used for confinement in Theorem A.4(a) of arXiv:1908.09040v3.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability
open scoped NNReal Topology

namespace LPP.Busemann

/-- At an extreme supporting tilt, the cocycle has a uniform lower bound given
by that tilt, up to a sublinear error. Extremality identifies the random drift
in the confinement step for Theorem A.4(a) of arXiv:1908.09040v3. -/
theorem ae_uniform_recovering_cocycle_lower_at_extreme_support
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hneg : LPPStatements.HasNegativePartMomentAbove μ 1)
    (P : Measure ProcessSample) [IsProbabilityMeasure P]
    (hMarginal : P.map processEnvironment = environmentLaw μ)
    (hShift : ∀ z : Lattice, MeasurePreserving (processShift z) P P)
    (B : Lattice → Lattice → ProcessSample → ℝ)
    (hB : isShiftCovariantCocycle P processShift B)
    (hInt : ∀ x y, Integrable (B x y) P)
    (hRec : recoversWeightMapAE P processEnvironment B)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (η : InteriorDirection) (h : SupportTilt g)
    (hh : SupportsAt g η h.val)
    (hext : (∀ k : SupportTilt g, SupportsAt g η k.val → h.val.1 ≤ k.val.1) ∨
      (∀ k : SupportTilt g, SupportsAt g η k.val → k.val.1 ≤ h.val.1))
    (hMean : ∀ i : Fin 2,
      (∫ s, B 0 (finiteEdgeStep i) s ∂P) = -finiteTiltCoordinate h.val i) :
    ∀ᵐ s ∂P, ∀ (x : Lattice) (ε : ℝ), 0 < ε → ∃ N : ℕ, 1 ≤ N ∧
      ∀ z : ℕ × ℕ, N ≤ z.1 + z.2 →
        -h.val.1 * (z.1 : ℝ) + -h.val.2 * (z.2 : ℝ) -
          ε * ((z.1 + z.2 : ℕ) : ℝ) ≤
            B x (x + ((z.1 : ℤ), (z.2 : ℤ))) s := by
  classical
  -- Construct axis drifts, then pin them with the extreme support condition.
  obtain ⟨u, hu, huInv⟩ := exists_full_action_directional_drifts_of_action
    P processShift processShift_zero processShift_add hShift B hB hInt
  have hAxis (i : Fin 2) := (hu i).2.2.1
  have hRays := ae_tendsto_cocycle_rays_of_full_action_axis_drifts
    P processShift processShift_zero processShift_add hShift B hB hInt u hAxis huInv
  have hOriginRays : ∀ᵐ s ∂P, ∀ d : ℕ × ℕ, Tendsto
      (fun n : ℕ => B 0 (n • ((d.1 : ℤ), (d.2 : ℤ))) s / (n : ℝ)) atTop
      (𝓝 (u 0 s * (d.1 : ℝ) + u 1 s * (d.2 : ℝ))) := by
    filter_upwards [hRays] with s hs
    intro d
    simpa only [zero_add] using hs 0 d
  have hMajorant := ae_shape_below_drift_of_fixed_ray_limits
    μ P hMarginal g hShape B hB.2.2 hRec u hOriginRays
  have hHom (c : ℝ≥0) (z : Quadrant) : g (c • z) = (c : ℝ) * g z :=
    hShape.2.1 c z
  have hUMean (i : Fin 2) : (∫ s, u i s ∂P) = -finiteTiltCoordinate h.val i :=
    (hu i).2.2.2.1.trans (hMean i)
  have hPinned := ae_drift_eq_of_extreme_support_mean g hHom P u
    (fun i => (hu i).2.1) η h hh hext hUMean hMajorant
  have hLower := ae_uniform_recovering_cocycle_lower_of_negative_moment
    μ hneg P processShift processEnvironment measurable_fst hMarginal
    processShift_zero processShift_add hShift B hB hInt hRec u hAxis huInv
  filter_upwards [hPinned, hLower] with s hp hl
  have hFirst : u 0 s = -h.val.1 := by
    simpa only [finiteTiltCoordinate, Fin.val_zero, ite_true] using hp.2 0
  have hSecond : u 1 s = -h.val.2 := by
    simpa only [finiteTiltCoordinate, Fin.val_one, one_ne_zero, ite_false] using hp.2 1
  simpa only [hFirst, hSecond] using hl

end LPP.Busemann
