/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Reef.Ledge
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.Generic
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Classic.Signal

/-! # The signal hypothesis for transcendental points -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open Analytic Gal

/-- The assertion that a transcendental point over `Xcyc` on a curve realising an irreducible `W`
yields `Classic.Signal`. -/
class Jetty : Prop where
  signal {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (P : Pt (spread E Xcyc)) (hP : Transcendental ℚ P.x)
    {p : Nat.Primes} (hp : 2 < p.val) (W : GRep p)
    (hr : Realizes E W) (hi : W.Irred) :
    Classic.Signal p W.trFr

end OAI.NumberTheory.RankCircuits.XL.Reef
