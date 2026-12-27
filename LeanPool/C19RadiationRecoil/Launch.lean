/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanRadiationPressureDerivation. -/
module

public import LeanPool.C19RadiationRecoil.Planar

/-! # Initial layers of the pulse and material slab -/

@[expose] public section
namespace RadiationPressure

open LeanDirac C19Core.CoarseGraining Complex
open scoped BigOperators
noncomputable section

/-- Time step on the quarter-turn carrier's native dispersion branch. -/
def dt : ℝ := Real.sqrt (1 / 390)
/-- Exact rational square of the time step used to certify the interaction signs. -/
abbrev tau : ℝ := 1 / 390
/-- Axial regulator amplitude shared by the illuminated and baseline preparations. -/
abbrev radius : ℝ := 57 / 5
/-- Transverse carrier amplitude completing the vacuum regulator magnitude. -/
abbrev amplitude : ℝ := 76 / 5
/-- First transverse component on the leading illuminated plane. -/
abbrev u : ℝ := amplitude * (5 / 13)
/-- Second transverse component on the leading illuminated plane. -/
abbrev v : ℝ := -amplitude * (12 / 13)
/-- Rational cosine of the incident carrier's time advance. -/
abbrev clockCos : ℝ := 63 / 65
/-- Rational sine of the incoming direction's time advance. -/
abbrev clockSin : ℝ := 16 / 65

theorem dt_pos : 0 < dt := by unfold dt; positivity
theorem dt_sq : dt ^ 2 = tau := by exact Real.sq_sqrt (by norm_num)

/-- Write three ordered components into the native complex field. -/
def vec (a b c : ℂ) (j : Fin 3) : ℂ := if j = 0 then a else if j = 1 then b else c

/-- Slab data with unit rescaled phase charge and support on plane zero. -/
def matter (old : Bool) (z : Plane) : C3 :=
  if z = 0 then vec (if old then 1 - I else 1) 0 0 else 0

/-- Current-layer transverse carrier on planes minus two and minus one. -/
def maskSample (z : Plane) : ℝ × ℝ :=
  if z = -1 then (u, v) else if z = -2 then (v, -u) else (0, 0)

/-- The newer layer is held fixed in the phase-direction control; only the
older incident sample is changed. No coordinate is held after launch. -/
def chiSample (illuminated : Bool) (direction : ℝ) (old : Bool) (z : Plane) : C3 :=
  let m := if illuminated then maskSample z else (0, 0)
  if old then vec (m.1 * clockCos - direction * m.2 * clockSin : ℝ)
    (m.2 * clockCos + direction * m.1 * clockSin : ℝ) radius
  else vec m.1 m.2 radius

/-- Choose one of the two committed incident or control layers. -/
def launch (illuminated : Bool) (direction : ℝ) (old : Bool) : State Plane :=
  ⟨matter old, chiSample illuminated direction old⟩

/-- Advance both fields using the complete native centered update. -/
def next (old now : State Plane) : State Plane := LeanGauge.advance dt (c19Bond geometry) old now

/-- First unrestricted layer computed from the two prepared layers. -/
def second (illuminated : Bool) (direction : ℝ) : State Plane :=
  next (launch illuminated direction true) (launch illuminated direction false)

/-- Second unrestricted layer used for the first nonzero charge-center measurement. -/
def third (illuminated : Bool) (direction : ℝ) : State Plane :=
  next (launch illuminated direction false) (second illuminated direction)

end
end RadiationPressure
