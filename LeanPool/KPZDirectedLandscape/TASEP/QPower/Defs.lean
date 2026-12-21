/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Newton.Coefficients
public import Mathlib.Data.PNat.Basic

/-! Geometric walk kernels and the signed one-step inverse from MQR (2.8) and (2.22). -/

@[expose] public section

namespace KPZDirectedLandscape.TASEP

/-- Positive geometric-walk powers and the identity at exponent zero. -/
noncomputable def qPower (n : ℕ) (x y : ℤ) : ℝ :=
  if n = 0 then if x = y then 1 else 0
  else if (n : ℤ) ≤ x - y then (2 : ℝ) ^ (y - x) * polyChoose (x - y - 1) (n - 1)
  else 0

/-- MQR (2.22), used only at positive powers. -/
noncomputable def qBar (n : ℕ+) (x y : ℤ) : ℝ :=
  (2 : ℝ) ^ (y - x) * polyChoose (x - y - 1) (n.val - 1)

/-- The signed inverse step, with an up-shift of weight two and a diagonal of weight minus one. -/
noncomputable def qInv (x y : ℤ) : ℝ :=
  (if y = x + 1 then 2 else 0) - (if y = x then 1 else 0)

/-- The one-step kernel is the geometrically weighted strict descent. -/
theorem qPower_one (x y : ℤ) :
    qPower 1 x y = if y < x then (2 : ℝ) ^ (y - x) else 0 := by
  have h : (1 : ℤ) ≤ x - y ↔ y < x := by omega
  simp [qPower, h, polyChoose]

end KPZDirectedLandscape.TASEP
