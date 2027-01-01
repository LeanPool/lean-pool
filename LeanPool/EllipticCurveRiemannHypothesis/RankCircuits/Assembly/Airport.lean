/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Air
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Dock
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Analytic.HW
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

/-! # Leases for cabs -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable {z : Archive}

theorem Cab.lease (F : Cab z) : F.Lease := by
  refine ⟨2^z.E.r,one_le_pow₀ (by norm_num),fun p =>
    ⟨F.dawn (ns_std p),fun {_} hw => ?_⟩⟩
  have h := F.rough (ns_std p) hw
  rw [HPanel.charge_std,
    show (2:ℝˢ)^z.E.r * std p.charge = std (2^z.E.r * p.charge) by
      rw [std_mul, std_pow, std_ofNat], Scale.res_std] at h
  exact h

end OAI.NumberTheory.RankCircuits.Assembly
