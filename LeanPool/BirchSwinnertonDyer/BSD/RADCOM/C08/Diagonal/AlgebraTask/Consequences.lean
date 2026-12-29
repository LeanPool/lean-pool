/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.AlgebraTask
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.Algebra

/-! # Consequences of `AlgebraTheory` -/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Filter Topology

namespace Kernel.Basic

variable {W : Coh} [W.Strict] [W.Metric] {G : QGroup}

theorem diag {T S : Kernel W G} (hT : T.Basic) (hS : S.Basic) : T.DiagAlgebra S :=
  C08.AlgebraTheory.diag_algebra hT hS

end Kernel.Basic
end OAI.NumberTheory.BSD.RADCOM
