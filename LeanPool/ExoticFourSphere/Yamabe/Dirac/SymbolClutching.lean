/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Index.SymbolModel
public import LeanPool.ExoticFourSphere.Yamabe.Index.SymbolData
public import LeanPool.ExoticFourSphere.Yamabe.Clutching.QuaternionPowers

/-!
# Dirac: Symbol Clutching
-/

namespace ExoticFourSphere

open scoped Yamabe.NormedInstances

@[expose] public noncomputable section

namespace Yamabe.Dirac.CliffordPair

open Monopole Index Clutching

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (r : SymbolData E F) (k : Fin 3 → ℤ)

/-- Model for the index of `r` on a spherical manifold at charges `k`,
with the standard clutch representatives. -/
def symbolModel : SymbolModel E F where
  sourceAction u := r.ρ (combinedClutch k u)
  targetAction u := r.τ (combinedClutch k u)
  symbol v := r.σ v

@[simp] theorem symbolModel_src (u : Sp1) : (r.symbolModel k).sourceAction u
  = r.ρ (combinedClutch k u) := rfl

@[simp] theorem symbolModel_tgt (u : Sp1) : (r.symbolModel k).targetAction u
  = r.τ (combinedClutch k u) := rfl

@[simp] theorem symbolModel_sig (v : Rn 4) : (r.symbolModel k).symbol v = r.σ v := rfl

end Yamabe.Dirac.CliffordPair

end

end ExoticFourSphere
