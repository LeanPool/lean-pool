/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.MW.Breeze.Current
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.WFlags.Basic
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # Unit ratios of stages -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Breeze
open NSA Growth ScaleSeq HX HX.Obj Square Igneous Freeze

open Cabinet
open scoped Square.CastFees Stage.Bounds Rotor.Hints

variable {z : Archive} {T : Torch z} {S : Stage z.main} {R : Rotor (booth T) S}

theorem slot_ratio (S : Stage z.main) : HasSt (S.s.a * (S.s.nu / S.s.mu)) 1 := by
  have a (s : Slot) : 1 - s.a/s.b ≤ s.ell := by
    standardize
    have h := Real.one_sub_inv_le_log_of_pos (div_pos s.pos' s.pos)
    rw [inv_div] at h
    exact h
  have b (s : Slot) : s.a/s.b ≤ s.a * (s.nu / s.mu) ∧ s.a * (s.nu / s.mu) ≤ 1 := by
    constructor
    · calc
        _ = s.a * ((s.mu / s.b) / s.mu) := by field_simp [s.mu_pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right s.nu_bounds.1 s.mu_pos.le)
          s.a_pos.le
    · calc
        _ ≤ s.a * ((s.mu / s.a) / s.mu) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right s.nu_bounds.2 s.mu_pos.le)
              s.a_pos.le
        _ = _ := by field_simp [s.a_pos.ne',s.mu_pos.ne']
  rw [HasSt,EmbedStd.one]
  have c : |S.s.a * (S.s.nu / S.s.mu)-1| ≤ S.s.ell := by
    rw [abs_of_nonpos (sub_nonpos.mpr (b S.s).2)]
    linarith only [a S.s,(b S.s).1]
  trop [S.thin.1]

theorem invoice_div (S : Stage z.main) (F : S.V.Flag) :
    S.invoice F = -(S.k.body S.s 0).dg F / z.main.G.res (S.s.nu / S.u) := by
  change -(S.D.mult * (S.k.body S.s 0).dg F) = _
  rw [div_eq_inv_mul,←z.main.G.res_inv (by trop) (by trop),inv_div,mul_neg]; rfl

theorem invoice_mu (h : S.u = S.s.nu / S.s.mu) (F : S.V.Flag) :
    S.invoice F = -(S.k.body S.s 0).dg F / z.main.G.res S.s.mu := by
  rw [invoice_div,h,div_div_cancel₀ S.s.nu_pos.ne']

end OAI.NumberTheory.RankCircuits.MW.Breeze
