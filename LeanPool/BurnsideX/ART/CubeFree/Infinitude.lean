/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.CubeFree.OverlapFreeSequence
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Data.Set.Finite.Basic

/-!
# CubeFree: Infinitude

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace ART

/-- Infinitely many binary cube-free words follow from the explicit
overlap-free sequence, by taking prefixes of distinct lengths. -/
theorem infinite_cubeFree_binary : Set.Infinite {w : List Bool | IsCubeFree w} := by
  obtain ⟨s, hs⟩ := exists_overlapFree_binary
  let words : ℕ → List Bool := fun N => List.ofFn (fun i : Fin N => s i)
  have hinj : Function.Injective words := by
    intro i j heq
    have hlen := congrArg List.length heq
    simpa only [words, List.length_ofFn] using hlen
  apply (Set.infinite_range_of_injective hinj).mono
  rintro w ⟨N, rfl⟩
  exact isCubeFree_prefix_of_overlapFree s hs N

/-- The elementary alphabet embedding transfers the binary-word result to
reduced words on at least two free generators. -/
theorem infinite_cubeFree_freeGroup (m : ℕ) (hm : 2 ≤ m) :
    Set.Infinite {w : FreeGroup (Fin m) | IsCubeFree w.toWord} := by
  let letter : Bool → Fin m × Bool := fun b => (Fin.castLE hm (finTwoEquiv.symm b), true)
  have hletter : Function.Injective letter := by
    intro a b h
    apply finTwoEquiv.symm.injective
    apply Fin.castLE_injective hm
    exact congrArg Prod.fst h
  have hred (w : List Bool) : FreeGroup.IsReduced (w.map letter) := by
    rw [FreeGroup.IsReduced, List.isChain_map]
    exact List.isChain_iff_forall_rel_of_append_cons_cons.mpr (fun _ _ _ _ _ _ => rfl)
  have hmk : Function.Injective (fun w : List Bool => FreeGroup.mk (w.map letter)) := by
    intro w v h
    have hwords := congrArg FreeGroup.toWord h
    rw [FreeGroup.toWord_mk, (hred w).reduce_eq,
      FreeGroup.toWord_mk, (hred v).reduce_eq] at hwords
    exact List.map_injective_iff.mpr hletter hwords
  apply (infinite_cubeFree_binary.image hmk.injOn).mono
  rintro x ⟨w, hw, rfl⟩
  change IsCubeFree ((FreeGroup.mk (w.map letter)).toWord)
  rw [FreeGroup.toWord_mk, (hred w).reduce_eq]
  exact hw.map hletter

end ART
