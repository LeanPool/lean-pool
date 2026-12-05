/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Dirac.Operator
public import LeanPool.ExoticFourSphere.Yamabe.Index.SymbolData
public import LeanPool.ExoticFourSphere.Yamabe.Index.EllipticSymbol
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.MeasuredManifold

/-!
# Dirac: Clifford Index Def
-/

namespace ExoticFourSphere

open scoped Yamabe.NormedInstances

@[expose] public noncomputable section

namespace Yamabe.Dirac.CliffordPair

open Manifolds Monopole Index

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]

/-- Index of the Dirac symbol associated to the representation,
bundle and solder. -/
def index (r : SymbolData E F) (B : Bundle X SpinGaugeGroup) (θ : Solder X (Rn 4)) : ℤ :=
  symbolIndex (B.push r.ρ) (B.push r.τ) (r.principalSymbol θ)

end Yamabe.Dirac.CliffordPair

end

end ExoticFourSphere
