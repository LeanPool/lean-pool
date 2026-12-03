/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.SplitPrime26Depth64D3D7AllMask
public import LeanPool.Freely290.Candidate26FullUpgradeTargets
public import LeanPool.Freely290.SplitPrimeBinaryWindow
public import LeanPool.Freely290.SharedBinaryWindowBasisR512

/-! # Candidate 26 ordinary shared window 138

Finite checks and representation data for escalation candidate 26.
-/

@[expose] public section
namespace Freely290

private def candidate26OrdinarySharedWindow138C : SplitBinaryQuartic :=
  ⟨-1, -4, -2, -1, 5, 1, 10⟩
private def candidate26OrdinarySharedWindow138Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (0, 2), (1, 2), (-2, 1),
    (-1, 2), (2, 2), (3, 0), (3, 1), (-2, 2), (-3, 1), (0, 3), (1, 3), (3, 2), (2, 3),
    (-1, 3), (4, 1), (4, 0), (2, 4), (4, 3)]
private def candidate26OrdinarySharedWindow138Rows : List ShiftMaskRow :=
  [⟨0,
      freelyPackedNat%[
          0xaeceace6aeeea6ee,
          0x2caeaaecaece2eeeaa6ea6caaeae8eeca6eeaea6ae6caeeaacee8e6eaeea2ee6,
          0x8aeeaeceace6aeeea6ee2caeaaecaece2eeeaa6ea6caaeae8eeca6eeaea6ae6c,
          0xaeeaacee8e6eaeea2ee68aeeaeceace6aeeea6ee2caeaaecaece2eeeaa6ea6ca,
          0xaeae8eeca6eeaea6ae6caeeaacee8e6eaeea2ee68aeeaeceace6aeeea6ee2cae,
          0xaaecaece2eeeaa6ea6caaeae8eeca6eeaea6ae6caeeaacee8e6eaeea2ee68aee
        ]⟩,
    ⟨1,
      freelyPackedNat%[
          0x4020420800004800,
          0xc24004024020c00040804824404060024800404840824004420020804004c008,
          0x60004020420800004800c24000024020c0004480482440406002480040484082,
          0x4000420020804004c00864004020420800004800c24004024020c00040804824,
          0x404060024800404840824004420020804000c00860004020420800004800c240,
          0x00024020c00044804820404060024800404840824004420020804004c0086400
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x400000000000040000000000000000000000000000000000400000000000,
          0x0400000000000000000000004400000000000000000000000000000000000000,
          0x0004000040000000000000000000000000000000000040000000000004000000,
          0x0000000000000000000000000000400000040000040000000000000000000000,
          0x4400000000000000000400000000000000000000000000004000000000000000
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x40000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000004000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000040000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000400000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩]
private def candidate26OrdinarySharedWindow138Cost (z : ℕ) :=
  26554 * z ^ 2
private theorem candidate26OrdinarySharedWindow138Cover :
    splitPrime26Depth64D3D7AllMaskRequired &&&
        ShiftMaskRow.union candidate26OrdinarySharedWindow138Rows =
      splitPrime26Depth64D3D7AllMaskRequired :=
  by decide +kernel

private theorem candidate26OrdinarySharedWindow138Result {n : ℕ} (hs : Squarefree n)
    (hc : n ∉ critical) :
    Represents candidate26OrdinarySharedWindow138C.matrix.toQuadraticForm' n :=
  by
  let r : Fin 1344 := ⟨n % 1344, Nat.mod_lt _ (by decide)⟩
  let z := ShiftMaskRow.select candidate26OrdinarySharedWindow138Rows r.val
  have hsf : Squarefree (Nat.gcd r.val 1344) :=
    by
    dsimp [r]
    rw [← Nat.gcd_rec]
    exact hs.squarefree_of_dvd (Nat.gcd_dvd_right 1344 n)
  have hr :=
    (splitPrime26Depth64D3D7AllMaskGuardValid r).trans
      (splitPrime26Depth64D3D7AllMaskGuard_of_squarefree r hsf)
  have hg :=
    ShiftMaskRow.periodic_good (by decide : 0 < 1344) splitPrime26Depth64D3D7AllMaskGood
      splitPrime26Depth64D3D7AllMaskPeriod splitPrime26Depth64D3D7AllMaskValues
      candidate26OrdinarySharedWindow138Cost candidate26OrdinarySharedWindow138Rows
      candidate26OrdinarySharedWindow138Cover (by decide +kernel) r hr
  have hb :=
    ShiftMaskRow.cost_bound_of_cover candidate26OrdinarySharedWindow138Rows
      candidate26OrdinarySharedWindow138Cover candidate26OrdinarySharedWindow138Cost
      238986 (by decide +kernel) hr
  apply
    splitPrimeSharedWindow (r := r.val) (z := z) splitPrime26Depth64D3D7 26554 238986
      ![![1, 0, 0, 142], ![0, 1, 0, 23], ![0, 0, 1, 12], ![0, 0, 0, 68]]
      (by decide +kernel) hs rfl hb hg
  intro hn
  exact
    candidate26OrdinarySharedWindow138C.represents_initial_of_shared_binary_window
      sharedBinaryWindowBasisR512 238986 16 candidate26OrdinarySharedWindow138Pairs
      splitPrimeWindowExceptions (fun e he _ ↦ splitPrimeWindowException_mem e he)
      (by decide +kernel) hn hs hc

theorem candidate26OrdinarySharedWindow138_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 138).toQuadraticForm') :
    Universal Q := by
  apply universal_iff_squarefree_representation.mpr
  intro n _ hs
  by_cases he : n ∈ critical
  · exact hc n he
  · apply represents_of_comp f
    rw [hf,
      matrixQuadraticEqCheck_sound (A := candidate26FullUpgradeQuadTarget 138) (B :=
        candidate26OrdinarySharedWindow138C.matrix) (by decide +kernel)]
    exact candidate26OrdinarySharedWindow138Result hs he

end Freely290
