/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Ready
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.Rotor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.PriceDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization

/-!
# Bridge: universal price for phase RFs, before fullness
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM

/-- Theorem interface: a prefull phase family gives a rotor with tapes whose price computes its
heights and tests. -/
class C08.PhasePriceTheory : Prop where
  bridge {W : Coh} [W.Here] [W.Scaled] [W.TorComplete]
    {S : GoodSet} {G : QGroup} {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
    (h : F.Prefull R) :
    R.rotor.HasTapes ∧
    (∀ w, ∀ {P : Profile G}, P.Lsc → F.h w P = R.rotor.price.cost w P) ∧
    (∀ {P : Profile G}, F.Test P ↔ R.rotor.price.Regular P)

end OAI.NumberTheory.BSD.RADCOM
