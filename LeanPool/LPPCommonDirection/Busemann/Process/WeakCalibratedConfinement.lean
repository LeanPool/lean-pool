/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Process.CalibratedPaths
public import LeanPool.LPPCommonDirection.Busemann.Geometry.SupportIdentities
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.SupportTilt
import Mathlib.Tactic

/-!
# Centered cocycles along calibrated endpoints

Calibration and the shape estimate turn a uniform lower cocycle bound into convergence along
calibrated endpoints. This is the confinement step for Theorem A.4(a) of arXiv:1908.09040v3.
-/

@[expose] public section

open Filter LPPDifferentiability
open scoped NNReal Topology

namespace LPP.Busemann

/-- The centered cocycle along calibrated endpoints, divided by path length,
tends to zero. Calibration and the shape estimate combine with a uniform
lower cocycle bound in this confinement step for Theorem A.4(a) of
arXiv:1908.09040v3. -/
theorem calibrated_endpoints_centered_of_uniform_lower
    (ω : Environment) (C : Lattice → Lattice → ℝ)
    (hC : isAdditive C) (hRec : recoversEnvironment ω C)
    (g : Quadrant → ℝ)
    (hHom : ∀ (c : ℝ≥0) (z : Quadrant), g (c • z) = (c : ℝ) * g z)
    (h : SupportTilt g) (x : Lattice)
    (hLower : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧
      ∀ z : ℕ × ℕ, N ≤ z.1 + z.2 →
        -h.val.1 * (z.1 : ℝ) + -h.val.2 * (z.2 : ℝ) -
          ε * ((z.1 + z.2 : ℕ) : ℝ) ≤ C x (x + ((z.1 : ℤ), (z.2 : ℤ))))
    (hShape : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ z : ℕ × ℕ,
      N ≤ z.1 + z.2 →
        |lastPassage ω x z - g ((z.1 : ℝ≥0), (z.2 : ℝ≥0))| ≤
          ε * ((z.1 + z.2 : ℕ) : ℝ))
    (d : ℕ → ℕ × ℕ) (hLen : ∀ n, (d n).1 + (d n).2 = n)
    (p : ∀ n, LPPDifferentiability.Path x (d n))
    (hCal : ∀ n, ∀ k : Fin ((d n).1 + (d n).2),
      C ((p n).vertex k.castSucc) ((p n).vertex k.succ) =
        ω ((p n).vertex k.castSucc)) :
    Tendsto (fun n : ℕ =>
      (C x (x + (((d n).1 : ℤ), ((d n).2 : ℤ))) +
        h.val.1 * ((d n).1 : ℝ) + h.val.2 * ((d n).2 : ℝ)) / (n : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨η, hη⟩ := h.property
  have hMajorant :=
    ((supportsAt_iff_through_origin_majorant_and_contact g η h.val hHom).mp hη).1
  -- Calibration and shape convergence squeeze the centered cocycle.
  have hCalibrated (n : ℕ) :
      lastPassage ω x (d n) = C x (x + (((d n).1 : ℤ), ((d n).2 : ℤ))) := by
    have hp := calibrated_path_weight_eq_and_maximizing
      ω C hC hRec x (d n) (p n) (hCal n)
    exact hp.2.symm.trans hp.1
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N₁, _, hN₁⟩ := hLower (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hShape (ε / 2) (by positivity)
  refine ⟨max 1 (max N₁ N₂), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 (max N₁ N₂)).trans hn
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnN : max N₁ N₂ ≤ n := (le_max_right 1 (max N₁ N₂)).trans hn
  have hLowerN := hN₁ (d n) (by rw [hLen n]; exact (le_max_left N₁ N₂).trans hnN)
  have hShapeN := hN₂ (d n) (by rw [hLen n]; exact (le_max_right N₁ N₂).trans hnN)
  rw [hLen n] at hLowerN hShapeN
  have hPlane : g (((d n).1 : ℝ≥0), ((d n).2 : ℝ≥0)) ≤
      -h.val.1 * ((d n).1 : ℝ) + -h.val.2 * ((d n).2 : ℝ) := by
    simpa only [NNReal.coe_natCast] using
      hMajorant (((d n).1 : ℝ≥0), ((d n).2 : ℝ≥0))
  have hUpperN := (le_abs_self
    (lastPassage ω x (d n) - g (((d n).1 : ℝ≥0), ((d n).2 : ℝ≥0)))).trans hShapeN
  rw [hCalibrated n] at hUpperN
  have hAbs : |C x (x + (((d n).1 : ℤ), ((d n).2 : ℤ))) +
      h.val.1 * ((d n).1 : ℝ) + h.val.2 * ((d n).2 : ℝ)| ≤
      (ε / 2) * (n : ℝ) := by
    apply abs_le.mpr
    constructor <;> linarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hnPos]
  exact lt_of_le_of_lt ((div_le_iff₀ hnPos).mpr hAbs) (by linarith)

end LPP.Busemann
