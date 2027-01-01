/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Probe.OrderLaw
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Rotor.Pigment

/-! # Comb and rise bounds for valid rotors -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Prism

open NSA Growth ScaleSeq Igneous Igneous.Freeze
open Square HX Pas Assembly

namespace Rotor

/-- Allowed tail mesh error. -/
@[trop_unfold] def slip := (ScaleSeq.Q 350000)⁻¹

/-- Gauge comparison margin. -/
@[trop_unfold] def haze := (ScaleSeq.Q 300000)⁻¹

variable {S : NSA.Obj.{0}} {m : ℕˢ} {D : Rotor S m} {t : ℝˢ}

/-- The image of the `natural` route under the paint map of the rotor `D`. -/
@[internal] def dye (D : Rotor S m) := D.paint (natural S)

lemma Valid.comb_le (h : D.Valid t) : (comb : ℝˢ) ≤ m := by
  have p := h.teeth
  standardize with p
  exact_mod_cast Nat.le_of_dvd p.1 p.2

lemma rise (h : D.Valid t) (x y : S) {d r}
    (hd : hval (D.index y) ≤ hval (D.index x) + d)
    (r0 : 0 ≤ r) (l : (d : ℝˢ) ≤ t * pencilWidth * (r + slip) + 2) :
    D.dye x - D.dye y < D.a*r + haze := by
  rw [← D.pos_natural] at hd
  refine (h.paint_budget (natural S) x y hd).trans_lt ?_
  have m0 : 0 < (m:ℝˢ) := by exact_mod_cast h.m_pos
  rw [div_lt_iff₀ h.pos, ← sub_pos]
  have main : (d:ℝˢ)/m ≤ D.a*D.θ*(r+slip)+2/m := by
    rw [div_le_iff₀ m0, add_mul, div_mul_cancel₀ _ m0.ne']
    exact l.trans (by
      apply add_le_add_left
      convert mul_le_mul_of_nonneg_right h.slope (add_nonneg r0 (show 0 ≤ slip by trop)) using 1
      ring)
  have margin : D.a*D.θ*slip + 2/m + 1/(comb:ℝˢ) < haze*D.θ := by
    trop [h.pos,h.θ,h.a,h.a_pos,h.comb_le,h.θ_inv]
  linarith only [main,margin]

end Rotor
end OAI.NumberTheory.RankCircuits.Prism
