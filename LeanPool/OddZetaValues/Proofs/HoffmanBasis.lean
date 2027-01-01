/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module

public import LeanPool.OddZetaValues.MixedTate.Hoffman.Actor
public import LeanPool.OddZetaValues.MixedTate.Hoffman.Defs
public import LeanPool.OddZetaValues.MixedTate.LoopD.Drive
public import LeanPool.OddZetaValues.MixedTate.LoopD.Engine
public import LeanPool.OddZetaValues.MixedTate.LoopD.Qual
import LeanPool.OddZetaValues.MixedTate.Actor.Proof
import LeanPool.OddZetaValues.MixedTate.Hoffman.Independence
import LeanPool.OddZetaValues.MixedTate.LoopD.Scales
import LeanPool.OddZetaValues.MixedTate.LoopD.Transfer
import LeanPool.OddZetaValues.PadicLogarithms.Theorems
import LeanPool.OddZetaValues.Proofs.CurvePeriodFoundations
import LeanPool.OddZetaValues.Proofs.ZetaAndExponentials

/-! # Hoffman Basis -/

public section

theorem OAI.NumberTheory.Transcendence.LoopD.Engine.EngineScales.assembled :
    OAI.NumberTheory.Transcendence.LoopD.Engine.EngineScales :=
  @OAI.NumberTheory.Transcendence.LoopD.Engine.EngineScales.assemblyStep

theorem OAI.NumberTheory.Transcendence.LoopD.DRigid.assembled :
    OAI.NumberTheory.Transcendence.LoopD.DRigid :=
  @OAI.NumberTheory.Transcendence.LoopD.DRigid.assemblyStep
    (@OAI.NumberTheory.Transcendence.Drive.Closure.assembled)
    (@OAI.NumberTheory.Transcendence.LoopD.Engine.EngineScales.assembled)
    (@OAI.NumberTheory.Transcendence.LoopD.WorldLaw.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.Kalman.ControlLaw.assembled)

theorem OAI.NumberTheory.Transcendence.LoopD.DQual.assembled :
    OAI.NumberTheory.Transcendence.LoopD.DQual :=
  @OAI.NumberTheory.Transcendence.LoopD.DQual.assemblyStep
    (@OAI.NumberTheory.Transcendence.LoopD.DRigid.assembled)

theorem OAI.NumberTheory.Transcendence.MixedTate.Hoffman.ActorAssembly.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Hoffman.ActorAssembly :=
  @OAI.NumberTheory.Transcendence.MixedTate.Hoffman.ActorAssembly.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.Transcendence.Drive.Closure.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CoverReadyQual.assembled)
    (@OAI.NumberTheory.Transcendence.LoopD.DQual.assembled)

theorem OAI.NumberTheory.Transcendence.MixedTate.Hoffman.HoffmanBasis.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Hoffman.HoffmanBasis :=
  @OAI.NumberTheory.Transcendence.MixedTate.Hoffman.HoffmanBasis.assemblyStep
    (@OAI.NumberTheory.Transcendence.MixedTate.Hoffman.ActorAssembly.assembled)

theorem OAI.NumberTheory.Transcendence.MixedTate.Hoffman.FreeGenerators.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Hoffman.FreeGenerators :=
  @OAI.NumberTheory.Transcendence.MixedTate.Hoffman.FreeGenerators.assemblyStep
    (@OAI.NumberTheory.Transcendence.MixedTate.Hoffman.ActorAssembly.assembled)

theorem OAI.NumberTheory.Transcendence.MixedTate.Hoffman.PiOddIndependent.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Hoffman.PiOddIndependent :=
  @OAI.NumberTheory.Transcendence.MixedTate.Hoffman.PiOddIndependent.assemblyStep
    (@OAI.NumberTheory.Transcendence.MixedTate.Hoffman.FreeGenerators.assembled)
