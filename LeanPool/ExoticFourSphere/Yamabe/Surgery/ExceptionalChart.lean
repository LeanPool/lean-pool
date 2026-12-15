/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Surgery.CornerCoord.Box
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.TorusCharts
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.SpaceLocalDiffeomorphism

/-! Exceptional half-turn corner local model -/

namespace ExoticFourSphere

public section

namespace Yamabe.Surgery

open CornerCoord Manifolds

/-- Tube coordinates around an exceptional corner. Normal and angular
coordinates are paired; angles in turns. Dictionary:
`((p_c,c),(p_f,f))`. Deck action: simultaneous sign on the p's,
translation of f by half a turn. -/
structure ExceptionalChart (X : Type) [TopologicalSpace X] [Space X] where
  /-- Width of `ExceptionalChart`, of type `ℝ`. -/
  width : ℝ
  pos : 0 < width
  /-- Map of `ExceptionalChart`, of type `CornerCoord → X`. -/
  map : CornerCoord → X
  la : ∀ {x}, x ∈ box width → LocalDiffeomorphismAt ⊤ map x
  fiber : ∀ {x y}, x ∈ box width → y ∈ box width →
    (map x = map y ↔ x = y ∨ x = deck y)

variable {X : Type} [TopologicalSpace X] [Space X]

instance : CoeFun (ExceptionalChart X) (fun _ => CornerCoord → X) :=
  ⟨ExceptionalChart.map⟩

theorem ExceptionalChart.map_deck (e : ExceptionalChart X) {x : CornerCoord}
    (hx : x ∈ box e.width) : e (deck x) = e x :=
  (e.fiber ((deck_mem_box _ _).mpr hx) hx).mpr (.inr rfl)

end Yamabe.Surgery

end

end ExoticFourSphere
