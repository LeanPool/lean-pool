/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.Localized
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Gal.GRep

/-! # Diagnostic property of irreducible representations -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

/-- Chebotarev detection at irreducible labels. -/
class Bell : Prop where
  diagnostic {p : Primes} (V : GRep p) (hp : 2 < p.val) (h : V.Irred) :
    Diagnostic p V.trFr

end OAI.NumberTheory.RankCircuits.XL.Sys
