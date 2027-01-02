/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Ready
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Kernel
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.KernelProof

/-! # Consequences of `KernelTheory` -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} (F : PhaseRF W S G)

lemma Valid.k {F : PhaseRF W S G} (h : F.Valid) : F.KernelLaw :=
  KernelTheory.law h

namespace KernelLaw

variable {F} (h : F.KernelLaw) {P Q : Profile G} {B : Box} {w : ℝ}

include h

end KernelLaw

open Filter Topology

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
