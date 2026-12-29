/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.PhaseTask
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.Phase
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Ready
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.Rotor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.PriceDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization

/-! # Consequences of `PhaseTask` -/

public section
namespace OAI.NumberTheory.BSD.RADCOM

namespace PhaseRF.Prefull

variable {W : Coh} [W.Here] [W.Scaled] [W.TorComplete]
  {S : GoodSet} {G : QGroup} {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
  (h : F.Prefull R)

include h

theorem hasTapes : R.rotor.HasTapes :=
  (C08.PhasePriceTheory.bridge h).1

theorem h_eq_price (w) {P : Profile G} (hP : P.Lsc) :
    F.h w P = R.rotor.price.cost w P :=
  (C08.PhasePriceTheory.bridge h).2.1 _ hP

theorem test_iff {P : Profile G} : F.Test P ↔ R.rotor.price.Regular P :=
  (C08.PhasePriceTheory.bridge h).2.2

end PhaseRF.Prefull
end OAI.NumberTheory.BSD.RADCOM
