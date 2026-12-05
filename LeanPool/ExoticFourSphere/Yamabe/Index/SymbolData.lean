/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinGauge
public import LeanPool.ExoticFourSphere.Yamabe.Dirac.Symbol

/-!
# Index: Symbol Data
-/

namespace ExoticFourSphere

open scoped Yamabe.NormedInstances

@[expose] public noncomputable section

namespace Yamabe.Index

open Monopole

/-- (Square) Clifford representation for the combined group. -/
abbrev SymbolData (E F : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  Dirac.CliffordPair SpinGaugeGroup.rotRep E F

end Yamabe.Index

end

end ExoticFourSphere
