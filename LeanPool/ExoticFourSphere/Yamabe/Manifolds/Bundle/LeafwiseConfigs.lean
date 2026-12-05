/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.ConfigFamilies
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.FamilyParameters
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.BundleParametricSections

/-! # Continuous families as leafwise configurations -/

namespace ExoticFourSphere

public section

open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds.Bundle
open Yamabe.Monopole
open Function (uncurry)

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : Type} [TopologicalSpace T]
  {B : Bundle X SpinGaugeGroup} {n : ℕ∞} {z : Param T → Configuration X}
  {s : Set X} {p : Param T} {x : X}

theorem configDifferences_param (B : Bundle X SpinGaugeGroup) :
    (B.pull (Prod.snd : Param T × X → X)).configDifferences = B.configDifferences.pull Prod.snd
      := by
  unfold configDifferences
  rw [tangentBundle_param]
  rfl

theorem configFamilyWithin_param_iff_smoothConfigWithin :
    B.ConfigFamilyWithin n z s p x ↔
      (B.pull (Prod.snd : Param T × X → X)).SmoothConfigWithin n (uncurry z) (Prod.snd ⁻¹' s)
        (p, x) := by
  rw [ConfigFamilyWithin, SmoothConfigWithin,
    connectionFamilyWithin_param_iff_smoothConnectionWithin]
  rfl

theorem configFamilyAt_param_iff_smoothConfigAt :
    B.ConfigFamilyAt n z p x ↔
      (B.pull (Prod.snd : Param T × X → X)).SmoothConfigAt n (uncurry z) (p, x) :=
  configFamilyWithin_param_iff_smoothConfigWithin

theorem configFamilyOn_param_iff_smoothConfigOn :
    B.ConfigFamilyOn n z s ↔
      (B.pull (Prod.snd : Param T × X → X)).SmoothConfigOn n (uncurry z) (Prod.snd ⁻¹' s) :=
  ⟨fun h q hx => configFamilyWithin_param_iff_smoothConfigWithin.mp (h q.1 q.2 hx),
   fun h p x hx => configFamilyWithin_param_iff_smoothConfigWithin.mpr (h (p, x) hx)⟩

theorem configFamily_param_iff_smoothConfig :
    B.ConfigFamily n z ↔
      (B.pull (Prod.snd : Param T × X → X)).SmoothConfig n (uncurry z) :=
  ⟨fun h q => configFamilyAt_param_iff_smoothConfigAt.mp (h q.1 q.2),
   fun h p x => configFamilyAt_param_iff_smoothConfigAt.mpr (h (p, x))⟩

end Yamabe.Manifolds.Bundle

end

end ExoticFourSphere
