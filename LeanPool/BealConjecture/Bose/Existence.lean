/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Bose.Gauss
public import LeanPool.BealConjecture.Cone.Costs
import LeanPool.BealConjecture.Bose.Zoom
import LeanPool.BealConjecture.Bose.Universality

/-! # Existence in the Bose development -/

public section
namespace OAI.NumberTheory.Beal

open LocalModel.BoseImpl

instance bose : Bose where
  laws := boseLaws
  tends_μ L I hb _ hf := tends_μ I L hb hf
  tends_seed_loss := tends_seed_loss

instance univBose : UnivBose := universality

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

theorem LocalModel.bose (L : LocalModel B p) : L.BoseLaws := Bose.laws L

end OAI.NumberTheory.Beal
