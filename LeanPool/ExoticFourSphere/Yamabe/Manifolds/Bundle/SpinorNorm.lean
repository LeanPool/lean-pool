/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.Configurations
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.Isometries

/-! # Spinor norm -/

namespace ExoticFourSphere

public section

open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds.Bundle
open Yamabe.Monopole

variable {X : Type}

theorem isometric_positiveSpinors (B : Bundle X SpinGaugeGroup) : B.positiveSpinors.Isometric :=
  fun _ _ => SpinGaugeGroup.norm_pos _

theorem isometric_negativeSpinors (B : Bundle X SpinGaugeGroup) : B.negativeSpinors.Isometric :=
  fun _ _ => SpinGaugeGroup.norm_neg _

variable [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Bundle X SpinGaugeGroup} {n : ℕ∞} {z : Configuration X} {s : Set X} {x : X}

@[aos]
theorem SmoothConfigWithin.norm_sq_v (h : B.SmoothConfigWithin n z s x) : SmoothWithin n
    (fun y => ‖z.v y‖ ^ 2) s x :=
  h.v.norm_sq B.isometric_positiveSpinors

theorem SmoothConfigWithin.norm_v (h : B.SmoothConfigWithin n z s x) : ContinuousWithinAt
    (fun y => ‖z.v y‖) s x :=
  h.v.continuous_norm B.isometric_positiveSpinors

theorem SmoothConfigAt.norm_v (h : B.SmoothConfigAt n z x) : ContinuousAt (fun y => ‖z.v y‖) x :=
  h.v.continuous_norm B.isometric_positiveSpinors

theorem SmoothConfigOn.norm_v (h : B.SmoothConfigOn n z s) : ContinuousOn (fun y => ‖z.v y‖) s :=
  h.v.continuous_norm B.isometric_positiveSpinors

theorem SmoothConfig.norm_v (h : B.SmoothConfig n z) : Continuous (fun y => ‖z.v y‖) :=
  h.v.continuous_norm B.isometric_positiveSpinors

end Yamabe.Manifolds.Bundle

end

end ExoticFourSphere
