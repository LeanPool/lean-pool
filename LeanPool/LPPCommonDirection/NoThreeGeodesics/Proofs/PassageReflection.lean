/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LastPassage.Swap
import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LatticeDisplacement
import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.EnvironmentSwap

/-!
# Reflection of passage differences

Swapping the two coordinates preserves passage differences to reachable targets. This turns the
east crossing inequality into the north crossing inequality in Lemma 2.1 of *Geodesics with a
common direction in the planar corner growth model*.
-/

@[expose] public section

open LPPDifferentiability LPP.Busemann

namespace LPP.NoThreeGeodesics

/-- Coordinate reflection preserves reachable passage differences (Lemma 2.1). -/
theorem reachablePassageDifference_reflection
    (ω : WeightEnvironment) (x y v : Lattice) :
    reachablePassageDifference (environmentSwap ω) x.swap y.swap v.swap =
      reachablePassageDifference ω x y v := by
  have hOrder (a : Lattice) : a.swap ≤ v.swap ↔ a ≤ v := by
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  have hPassage (a : Lattice) (ha : a ≤ v) (hR : a.swap ≤ v.swap) :
      orderedPassage (environmentSwap ω) ⟨(a.swap, v.swap), hR⟩ =
        orderedPassage ω ⟨(a, v), ha⟩ := by
    change lastPassage (environmentSwap ω) a.swap (natDisplacement a.swap v.swap) =
      lastPassage ω a (natDisplacement a v)
    have hDisplacement : natDisplacement a.swap v.swap = (natDisplacement a v).swap := rfl
    rw [hDisplacement, lastPassage_swap]
    rfl
  by_cases h : x ≤ v ∧ y ≤ v
  · simp only [reachablePassageDifference, hOrder, h]
    exact congrArg₂ (· - ·) (hPassage x h.1 ((hOrder x).mpr h.1))
      (hPassage y h.2 ((hOrder y).mpr h.2))
  · simp only [reachablePassageDifference, hOrder, h, dite_false]

end LPP.NoThreeGeodesics
