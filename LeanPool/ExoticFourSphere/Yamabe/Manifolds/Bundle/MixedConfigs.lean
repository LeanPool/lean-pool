/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Monopole.Configurations
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.MixedConnections

/-!
# Mixed regularity of configurations
-/

namespace ExoticFourSphere

@[expose] public section
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds.Bundle

open Yamabe Monopole

variable {X E : Type}
  [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Z : Type} [TopologicalSpace Z] [Space Z]

/-- Mixed regularity of a family of raw configurations. -/
def MixedConfigWithin (B : Bundle X SpinGaugeGroup) (n : ℕ∞) (m : ℕ)
    (c : Z → Configuration X) (s : Set Z) (z : Z) (x : X) : Prop :=
  B.adjointGaugeBundle.MixedConnectionWithin n m (fun w => (c w).A) s z x ∧
  B.positiveSpinors.MixedSectionWithin n m (fun w => (c w).v) s z x

/-- Abbreviation for `B.MixedConfigWithin n m c Set.univ z x`. -/
abbrev MixedConfig (B : Bundle X SpinGaugeGroup) (n : ℕ∞) (m : ℕ)
    (c : Z → Configuration X) (z : Z) (x : X) : Prop :=
  B.MixedConfigWithin n m c Set.univ z x

attribute [jet_goal c 2] MixedConfigWithin
attribute [jet_abbrev] MixedConfig

end Yamabe.Manifolds.Bundle

end

end ExoticFourSphere
