/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.Prim
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.Lit
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.Zone

/-! # Calibrating literal structures to places -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

/-- A ready primitive supply yields a literal structure whose lines agree with calibrated places. -/
class CalibrateLit : Prop where
  run {W : Coh} [W.Strict] {F : NF} (P : W.Prim F) : P.Ready →
    ∃ L : W.Lit F, ∀ {p : Nat.Primes} (v : Abs (some p)) (q : W.Place),
      P.Calibrated v q → ∀ t : ℝ, L.line (t • (v.restr F).zone.bill) = q.line t

end OAI.NumberTheory.BSD.RADCOM.Coh
