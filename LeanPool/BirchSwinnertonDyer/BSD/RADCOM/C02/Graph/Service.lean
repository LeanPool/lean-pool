/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Graph.Has
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stable
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.RescaleCost
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Transverse
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.ResetProof

/-!
# Stability of integral matrix graphs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Graph

open OAI.NumberTheory.HeckeWeil AR G

open Filter C02 OAI.NumberTheory.Transcendence.Schanuel.CAT.UL

/-- Interface for stability of the property `Has` of admitting integral matrix graphs, including
under ultralimits. -/
class Service : Prop where
  stable
      {P : Type} {ν : P → ℝ} (K : Type) [Field K] (v : P → K → ℝ)
      (active : P → Prop) :
    Stable (ν := ν) (Has K v active)
  ultra {P : Type} {ν : P → ℝ} {K : Type} [Field K] {v : P → K → ℝ}
      {ι : Type 1} (u : Ultrafilter ι) [Free u] {S : ι → Stage ν}
      {active : ι → P → Prop} (h : ∀ i, Has K v (active i) (S i))
      {final : P → Prop}
      (hf : ∀ p, final p → ∀ᶠ i in (u : Filter ι), active i p) :
    Has K v final (Ultra.stage u S)

end OAI.NumberTheory.BSD.RADCOM.Graph
