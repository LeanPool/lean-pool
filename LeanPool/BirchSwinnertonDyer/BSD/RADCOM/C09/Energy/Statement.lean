/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Energy.Input
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Energy.Ramps
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Energy.Wave
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.Full
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.Trace

/-! # Statement of the packet energy bound -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy

universe u

/-- The packet bound, with finiteness for all packets. -/
def PacketBound {G : QGroup} (a : ℕ) (h : Price G) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Packet) ⦃t : ℝ⦄, 0 < t →
    let d := h (t + p.mass) (p.profile G)
    d ≠ ⊥ ∧ d ≠ ⊤ ∧
      d.toReal - t * p.comass - a * ‖p.q‖^2 ∈ Set.Icc 0 (C * p.δ^2)

/-- Ramp, collision and scaling laws with full group and correct trace imply the packet bound. -/
def Statement : Prop :=
  ∀ ⦃tr : Nat.Primes → ℤ⦄ ⦃a : ℕ⦄ ⦃G : QGroup⦄ ⦃B : EvalBase.{u}⦄
    ⦃R : Rotation B G⦄ ⦃h : Price G⦄ ⦃c : Charge G⦄,
    RampLaw tr a → G.Full → R.Trace tr →
    CollisionLaw R h c → ScalingLaw h → PacketBound a h

end OAI.NumberTheory.BSD.RADCOM.C09.Energy
