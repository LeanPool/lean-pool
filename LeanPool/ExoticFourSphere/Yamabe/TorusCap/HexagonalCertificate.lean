/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinAxes
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Solder.InducedOrientation
import LeanPool.ExoticFourSphere.Yamabe.Fredholm.LinearSign
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Gram.Basic
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Smooth.LinearMaps
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.Basic
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Space.Basic

/-!
# Torus Cap: Hexagonal Certificate
-/

namespace ExoticFourSphere

public section
noncomputable section
namespace Yamabe.TorusCap

open Manifolds Fredholm Monopole Filter
open scoped Yamabe.NormedInstances

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Regularity certificate in a positive global trivialization. -/
structure FlatFrame (o : Orientation X) (θ : Solder X E4) : Prop where
  orient : θ.orient = o
  goodVB {n} : Solder.Regular 1 n θ
  good {n} : (1 : Bundle X SO4).SmoothSolder n θ
  metric {n} : Riemannian.SmoothMetric n θ.metric

lemma FlatFrame.of_pos [FiniteDimensional ℝ E] (ht : tangentBundle X = 1)
    {o : Orientation X} {θ : Solder X E4} (hs : Smooth ⊤ θ)
    (hp : ∀ x, (o x).Pos (LinearOrientation.coordinateOrientation 4) (θ x)) : FlatFrame o θ := by
  have hv {n} : Solder.Regular 1 n θ := by
    intro x
    refine ⟨?_, .of_forall fun y => (hp y).isInvertible⟩
    rw [ht]
    exact (hs.of_le le_top).smoothWithin
  refine ⟨?_, hv, ?_, ?_⟩
  · funext x
    unfold Solder.orient Orientation.ofCLM
    rw [← (hp x).cmap_eq]
    simp
  · intro n
    unfold Bundle.SmoothSolder
    rw [Bundle.push_one]
    exact hv
  · have hm : Smooth ⊤ θ.metric := by
      have hc : Smooth ⊤ (fun _ : X => Gram.std E4) := smooth_const
      exact ((hc.clm_comp hs).clm_flip.clm_comp hs).clm_flip
    intro n x
    refine ⟨?_, .of_forall fun y => (IsGram.std _).pull (hp y).bijective.injective⟩
    rw [ht]
    exact (hm.of_le le_top).smoothWithin

end Yamabe.TorusCap

end

end

end ExoticFourSphere
