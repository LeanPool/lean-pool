/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A finite-dimensional family of forcing coefficients, including path time. -/

namespace ExoticFourSphere

@[expose] public section
noncomputable section
namespace Yamabe.Continuation

/-- Stabilization stage; `e` is the forward-time unit with no forcing. -/
structure ParameterStage (I : Type) where
  /-- Parameters of `ParameterStage`, of type `Type`. -/
  parameters : Type
  [add : NormedAddCommGroup parameters]
  [mod : NormedSpace ℝ parameters]
  [fd : FiniteDimensional ℝ parameters]
  /-- Time of `ParameterStage`, of type `parameters →L[ℝ] ℝ`. -/
  time : parameters →L[ℝ] ℝ
  /-- E of `ParameterStage`, of type `parameters`. -/
  e : parameters
  time_e : time e = 1
  /-- L of `ParameterStage`, of type `Type`. -/
  L : Type
  [fin : Fintype L]
  /-- Labels of `ParameterStage`, of type `L → I`. -/
  labels : L → I
  /-- Weight of `ParameterStage`, of type `L → parameters →L[ℝ] ℝ`. -/
  weight : L → parameters →L[ℝ] ℝ
  weight_e : ∀ i, weight i e = 0

namespace ParameterStage
attribute [instance] add mod fd fin

variable {I J : Type}

/-- Path alone. -/
@[implicit_reducible]
def base (I : Type) : ParameterStage I where
  parameters := ℝ
  time := .id ..
  e := 1
  time_e := rfl
  L := Empty
  labels := Empty.elim
  weight := Empty.elim
  weight_e i := i.elim

/-- Add probe parameters, product def-eq on the right. -/
@[implicit_reducible]
def extend (s : ParameterStage I) [Fintype J] (j : J → I) : ParameterStage I where
  parameters := s.parameters × (J → ℝ)
  time := s.time.comp (.fst ..)
  e := (s.e, 0)
  time_e := s.time_e
  L := s.L ⊕ J
  labels := Sum.elim s.labels j
  weight := Sum.elim (fun i => (s.weight i).comp (.fst ..))
    (fun i => (ContinuousLinearMap.proj i).comp (.snd ..))
  weight_e := by
    rintro (i | i)
    · exact s.weight_e i
    · rfl

end ParameterStage
end Yamabe.Continuation

end

end

end ExoticFourSphere
