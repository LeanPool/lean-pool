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

/-! # Candidate 26 ordinary shared window 108

Finite checks and representation data for escalation candidate 26.
-/

@[expose] public section
namespace Freely290

private def candidate26OrdinarySharedWindow108C : SplitBinaryQuartic :=
  ⟨-1, -4, -2, -2, 5, -1, 10⟩
private def candidate26OrdinarySharedWindow108Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 1), (2, 0), (1, 2), (0, 2), (2, 2),
    (-2, 1), (3, 1), (-1, 2), (3, 2), (3, 0), (1, 3), (2, 3), (0, 3), (3, 3), (-2, 2),
    (-3, 1), (4, 2), (4, 1), (-1, 3), (4, 0), (4, 3), (2, 4), (1, 4), (3, 4), (-3, 2),
    (0, 4), (5, 2), (-4, 1), (4, 4), (5, 1), (5, 0), (-1, 4), (1, 5), (-3, 3)]
private def candidate26OrdinarySharedWindow108Rows : List ShiftMaskRow :=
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
          0x4020420840000800,
          0x8200440240208000448048244000200248004048408200044200608040048008,
          0x6400402042080000480082404402002080004480482400406002480040080082,
          0x4004420060800004800864004020020840004800820004024020800044800824,
          0x4000600248000048408240044200208040048008640000204208400048008240,
          0x4402402080000480482440406002080040084082400402006080400480082400
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x4000,
          0x4000000000004000000000000000400000000000000040000000000000000000,
          0x0000000000004000000040000000400040000000000000000000000000004000,
          0x0000000000004000000000000000400000000000400040000000400000004000,
          0x0000000000004000000000000000400000000000000040000000000000004000,
          0x0000000040004000000000000000400000000000000000000000000000004000
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x40000000000000000000000000000000004000,
          0x0000000000000000000000000000000000000000000040000000000000400000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0040000000000000000000000000000000004000000000000000000000000000,
          0x0000000000000000000000000000000000400000000040000000000040000000
        ]⟩,
    ⟨4,
      freelyPackedNat%[
          0x40000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000004000000000000000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨6,
      freelyPackedNat%[
          0x400000000000000000000000000000000000000000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩]
private def candidate26OrdinarySharedWindow108Cost (z : ℕ) :=
  5270 * z ^ 2
private theorem candidate26OrdinarySharedWindow108Cover :
    splitPrime26Depth64D3D7AllMaskRequired &&&
        ShiftMaskRow.union candidate26OrdinarySharedWindow108Rows =
      splitPrime26Depth64D3D7AllMaskRequired :=
  by decide +kernel

private theorem candidate26OrdinarySharedWindow108Result {n : ℕ} (hs : Squarefree n)
    (hc : n ∉ critical) :
    Represents candidate26OrdinarySharedWindow108C.matrix.toQuadraticForm' n :=
  by
  let r : Fin 1344 := ⟨n % 1344, Nat.mod_lt _ (by decide)⟩
  let z := ShiftMaskRow.select candidate26OrdinarySharedWindow108Rows r.val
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
      candidate26OrdinarySharedWindow108Cost candidate26OrdinarySharedWindow108Rows
      candidate26OrdinarySharedWindow108Cover (by decide +kernel) r hr
  have hb :=
    ShiftMaskRow.cost_bound_of_cover candidate26OrdinarySharedWindow108Rows
      candidate26OrdinarySharedWindow108Cover candidate26OrdinarySharedWindow108Cost
      189720 (by decide +kernel) hr
  apply
    splitPrimeSharedWindow (r := r.val) (z := z) splitPrime26Depth64D3D7 5270 189720
      ![![1, 0, 0, 76], ![0, 1, 0, 25], ![0, 0, 1, 16], ![0, 0, 0, 34]]
      (by decide +kernel) hs rfl hb hg
  intro hn
  exact
    candidate26OrdinarySharedWindow108C.represents_initial_of_shared_binary_window
      sharedBinaryWindowBasisR512 189720 16 candidate26OrdinarySharedWindow108Pairs
      splitPrimeWindowExceptions (fun e he _ ↦ splitPrimeWindowException_mem e he)
      (by decide +kernel) hn hs hc

theorem candidate26OrdinarySharedWindow108_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 108).toQuadraticForm') :
    Universal Q := by
  apply universal_iff_squarefree_representation.mpr
  intro n _ hs
  by_cases he : n ∈ critical
  · exact hc n he
  · apply represents_of_comp f
    rw [hf,
      matrixQuadraticEqCheck_sound (A := candidate26FullUpgradeQuadTarget 108) (B :=
        candidate26OrdinarySharedWindow108C.matrix) (by decide +kernel)]
    exact candidate26OrdinarySharedWindow108Result hs he

end Freely290
