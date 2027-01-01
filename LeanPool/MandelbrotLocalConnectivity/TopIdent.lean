/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Final

/-! # Theorem A.1 for the top theorem -/

public section

open Set Filter Topology Metric Complex

namespace MLC

/--
**[Jas26b, Theorem A.1]** in the form used by the top theorems. All hypotheses are ACCEPTED.
-/
theorem exists_rootExt (B : Ident.RiemannMapping) (B' : SatTextbook) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ SatFam.RootExt r₁ :=
  Ident.theorem_A_1 B'.unif B'.schottky B B'.unif' B'.gaussBonnet B'.leauFatou

open MLC.Primitive MLC.SatFam

end MLC
