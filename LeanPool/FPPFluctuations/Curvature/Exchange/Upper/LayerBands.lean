/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Anchors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! No changeable row layer intersects the interval between the inside anchors. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- An eligible edge between the inside anchors cannot lie in any prescribed row band. -/
theorem upper_middle_not_rowBand {L : ℕ} {r : ℝ} (s : ℕ) (o : Site)
    (hL : (L : ℝ) ≠ 0) (hr : r = 2 * s * L) (x : Edge 1)
    (hleft : scaledCut L r o (-1 / 2) ≤ layerOf L x)
    (hright : layerOf L x < scaledCut L r o (1 / 2))
    (i : Fin 4) :
    x ∉ layerBand L (rowCut L r o i) (rowCut L r o i + rowLayers L r i) := by
  have hh (u : ℝ) (v : ℤ) (hv : u * 2 * s = v) :
      scaledCut L r o u = (o.1 : ℤ) + v := by
    apply upper_scaledCut_eq _ _ _ _ hL
    rw [hr, ← hv]
    ring
  have hstart (i : Fin 4) :
      rowCut L r o i = (o.1 : ℤ) + (![-4 * (s : ℤ), -2 * (s : ℤ), (s : ℤ), 2 * (s : ℤ)] : Fin 4 →
        ℤ) i := by
    unfold rowCut
    apply hh
    fin_cases i <;> norm_num [rowStart]
  have hlen (i : Fin 4) : rowLayers L r i = if i = 0 ∨ i = 3 then 2 * s else s := by
    apply upper_rowLayers_eq _ _ _ hL
    fin_cases i <;> norm_num [rowLength, hr] <;> ring
  rw [hh (-1 / 2) (-(s : ℤ)) (by push_cast; ring)] at hleft
  rw [hh (1 / 2) (s : ℤ) (by push_cast; ring)] at hright
  intro hx
  obtain ⟨_, hlo, hhi⟩ := hx
  rw [hstart] at hlo hhi
  rw [hlen] at hhi
  fin_cases i <;> norm_num at hlo hhi <;> omega

end FPPCurvature
