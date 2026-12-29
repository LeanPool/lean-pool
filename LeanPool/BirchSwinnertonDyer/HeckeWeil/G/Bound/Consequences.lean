/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.Clock
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.Fee
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.Bound
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.ClockProof

/-! # Consequences of `ClockAPI` -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

variable {P : Type} {ν : P → ℝ} {S : Bare ν} {T : Tests S} {s : Finset P}
variable {A B : S.F} {x : S.X A} {y : S.X B} {a b : ℝ}

namespace ChargeBound

lemma degen (h : ChargeBound T s x a) {y D : S.X A}
    (hc : Clocked D y) (ht : Touch D x y) :
    ChargeBound T s y a :=
  (ClockAPI.degen hc ht (h.addClock .two)).right

end ChargeBound

end OAI.NumberTheory.HeckeWeil.G
