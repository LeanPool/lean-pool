/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Iw.Gear
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Iw.Breeze
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Iw.Flare
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Iw.Slope

/-! # Proof of the gear interface -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

instance gear : Gear where
  cool hp s := s.cool hp
  roll hp s holds tor h := by
    obtain ⟨C, bound⟩ := h
    obtain ⟨t, thin⟩ := s.thin hp holds tor C bound
    exact thin.roll
  amplify hp s h holds sa cf xm hx ne t budget :=
    (sa.loft hp s h holds).fire.flare (h.grade s hp) holds cf xm hx ne t _
      (by simp; omega) budget

end OAI.NumberTheory.RankCircuits.XL.Iw
