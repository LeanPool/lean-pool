/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilySides
public import LeanPool.BurnsideX.Proof.Turns.FamilyOccurrenceStep
public import Mathlib.Order.Cover
public import LeanPool.BurnsideX.Proof.Turns.MarkedCubeComparison

/-! # The core-independent marked cube of a certification family -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The existing stage and face laws give the marked-cube interface without
referring to chosen protected cores. This permits comparison of independently
constructed complete families on the same source. -/
theorem RankCertificationFamilyHypotheses.marked_cube
    {m n r N : ℕ} {A : FreeGroup (Fin m)}
    {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
    {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {occ sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {roots sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {left right : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    (h : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
      words occ roots left right sideOcc sideRoots) :
    RankMarkedTurnCubeHypotheses m n r words occ roots := by
  classical
  have hactive (T : Finset (Fin N)) (j : Fin N) (hj : j ∉ T) :
      j ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
  have htransport (T : Finset (Fin N)) (i j : Fin N) (hi : i ∉ T) (hj : j ∉ insert i T) :=
    (h.face T i (hactive T i hi)).2.2 j
      (Finset.mem_erase.mpr ⟨(fun heq => hj (Finset.mem_insert.mpr (Or.inl heq))),
        hactive T j (fun hjT => hj (Finset.mem_insert_of_mem hjT))⟩)
  exact {
    maximal := fun T j hj => (h.stage T).maximal j (hactive T j hj)
    relator := fun T j hj => (h.stage T).relator j (hactive T j hj)
    fractional := fun T j hj => (h.stage T).fractional j (hactive T j hj)
    long := fun T j hj => (h.stage T).sixteen_periods (hactive T j hj)
    output := fun T i hi => (h.face T i (hactive T i hi)).2.1
    before := fun T i j hi hj hji => (htransport T i j hi hj).before_context hji |>.1
    after := fun T i j hi hj hij => (htransport T i j hi hj).after_context hij |>.1 }

end BurnsideX.Proof
