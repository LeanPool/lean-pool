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

/-! # Candidate 26 ordinary shared window 078

Finite checks and representation data for escalation candidate 26.
-/

@[expose] public section
namespace Freely290

private def candidate26OrdinarySharedWindow078C : SplitBinaryQuartic :=
  ⟨-1, -5, -2, 0, 5, 0, 10⟩
private def candidate26OrdinarySharedWindow078Pairs : List (ℤ × ℤ) :=
  [(0, 0), (0, 1), (1, 0), (1, 1), (-1, 1), (0, 2), (1, 2), (2, 1), (2, 0), (2, 2),
    (-1, 2), (-2, 1), (1, 3), (0, 3), (3, 1), (2, 3), (3, 0), (-2, 2), (-1, 3), (-3, 1),
    (1, 4), (2, 4), (0, 4), (4, 1), (4, 2), (-2, 3), (4, 0), (-3, 2), (4, 3), (-1, 4),
    (4, 4), (-2, 4), (5, 2), (-4, 2), (5, 0), (-3, 4)]
private def candidate26OrdinarySharedWindow078Rows : List ShiftMaskRow :=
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
          0x20420840004800,
          0x824004024020c00004804824404060020800400840824004020060804004c008,
          0x24004020420840000800c2000402402080000480482440002002480040484082,
          0x0004420060804004800824004020420800004800c24004020020c00004804824,
          0x004060024800400800824004420060800004c00824004020020840004800c200,
          0x04024020c00004800824400060024800004840824004420020804004c0082400
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x4000000000000000,
          0x4000400000000000400000000000000040000000000000004000000000000000,
          0x0000000000000000400000004000000040004000000000004000000000000000,
          0x4000000000000000400000000000000000000000000040004000000040000000,
          0x4000000000000000000000000000000040000000000000004000000000000000,
          0x4000000000004000400000000000000040000000000000004000000000000000
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x4000000000000000000000400000000000000000000000400000000000000000,
          0x0000000000000000000000000000000040000000000000000000000000000000,
          0x0000000000000000400000000000000000000000400000000000000000000040,
          0x0000000000000000000000400000000000000000000000000000000000004000
        ]⟩,
    ⟨4,
      freelyPackedNat%[
          0x40000000000000000000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000040000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨6,
      freelyPackedNat%[
          0x40000000000000000000000000000000000000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩]
private def candidate26OrdinarySharedWindow078Cost (z : ℕ) :=
  3910 * z ^ 2
private theorem candidate26OrdinarySharedWindow078Cover :
    splitPrime26Depth64D3D7AllMaskRequired &&&
        ShiftMaskRow.union candidate26OrdinarySharedWindow078Rows =
      splitPrime26Depth64D3D7AllMaskRequired :=
  by decide +kernel

private theorem candidate26OrdinarySharedWindow078Result {n : ℕ} (hs : Squarefree n)
    (hc : n ∉ critical) :
    Represents candidate26OrdinarySharedWindow078C.matrix.toQuadraticForm' n :=
  by
  let r : Fin 1344 := ⟨n % 1344, Nat.mod_lt _ (by decide)⟩
  let z := ShiftMaskRow.select candidate26OrdinarySharedWindow078Rows r.val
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
      candidate26OrdinarySharedWindow078Cost candidate26OrdinarySharedWindow078Rows
      candidate26OrdinarySharedWindow078Cover (by decide +kernel) r hr
  have hb :=
    ShiftMaskRow.cost_bound_of_cover candidate26OrdinarySharedWindow078Rows
      candidate26OrdinarySharedWindow078Cover candidate26OrdinarySharedWindow078Cost
      140760 (by decide +kernel) hr
  apply
    splitPrimeSharedWindow (r := r.val) (z := z) splitPrime26Depth64D3D7 3910 140760
      ![![1, 0, 0, 90], ![0, 1, 0, 5], ![0, 0, 1, 10], ![0, 0, 0, 34]] (by decide +kernel)
      hs rfl hb hg
  intro hn
  exact
    candidate26OrdinarySharedWindow078C.represents_initial_of_shared_binary_window
      sharedBinaryWindowBasisR512 140760 16 candidate26OrdinarySharedWindow078Pairs
      splitPrimeWindowExceptions (fun e he _ ↦ splitPrimeWindowException_mem e he)
      (by decide +kernel) hn hs hc

theorem candidate26OrdinarySharedWindow078_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 78).toQuadraticForm') :
    Universal Q := by
  apply universal_iff_squarefree_representation.mpr
  intro n _ hs
  by_cases he : n ∈ critical
  · exact hc n he
  · apply represents_of_comp f
    rw [hf,
      matrixQuadraticEqCheck_sound (A := candidate26FullUpgradeQuadTarget 78) (B :=
        candidate26OrdinarySharedWindow078C.matrix) (by decide +kernel)]
    exact candidate26OrdinarySharedWindow078Result hs he

end Freely290
