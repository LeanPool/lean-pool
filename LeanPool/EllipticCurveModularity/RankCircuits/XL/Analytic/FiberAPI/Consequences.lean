/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.Wave
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.Candles
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.FiberAPI
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.Inflame
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.Candles.Consequences

/-! # Consequences of `FiberAPI` -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto North
open Nat (Primes)

lemma Edge.flake {b t} (ht : Edge b t) (hb : Pedestal b)
    {v q} (hv : Reduces v q) (hq : ¬ q.val ∣ b) : Flake v t where
  horiz _ := ht.unit hb
  vert a := (FiberAPI.edge_gauss hb hv hq ht a).1

end OAI.NumberTheory.RankCircuits.XL.Analytic
