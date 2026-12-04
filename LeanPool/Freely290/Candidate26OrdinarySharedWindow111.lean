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

/-! # Candidate 26 ordinary shared window 111

Finite checks and representation data for escalation candidate 26.
-/

@[expose] public section
namespace Freely290

private def candidate26OrdinarySharedWindow111C : SplitBinaryQuartic :=
  ⟨-1, -4, -2, -1, 5, -2, 10⟩
private def candidate26OrdinarySharedWindow111Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (0, 1), (1, 1), (2, 1), (-1, 1), (2, 0), (1, 2), (2, 2), (0, 2),
    (3, 1), (-2, 1), (3, 2), (-1, 2), (3, 0), (2, 3), (1, 3), (3, 3), (0, 3), (4, 1),
    (4, 2), (-3, 1), (4, 3), (4, 0), (5, 1), (5, 3), (3, 5)]
private def candidate26OrdinarySharedWindow111Rows : List ShiftMaskRow :=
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
          0x4020420840004800,
          0xc24044024020c00000804824404060024800404800824004420020804000c008,
          0x60004020420840004800c24040024020c0000480482040406002480040480082,
          0x4004420020804004c00864004020420840004800c24044024020c00000804824,
          0x404060024800404800824004420020804004c00860004020420840004800c240,
          0x40024020c00004804824404060024800404800824000420020804004c0086400
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x40000000000000000000000000000000000000000040000,
          0x0400000000000000000000000400000000000000000400000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000004000000,
          0x0000000000000000000000000000000000000000040000000000000000000000,
          0x0400000000000000000000000000000000000000000400000000000000000000
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x400000000000000000000000400000000000400000000000,
          0x0000000000000000000000000000000000004000000000000000000000004000,
          0x0000000040000000000000000000000000000000000000000000000040000000,
          0x0000000000000000400000000000400000000000000000000000000000000000,
          0x0000000000004000000000000000000000004000000000004000000000000000
        ]⟩]
private def candidate26OrdinarySharedWindow111Cost (z : ℕ) :=
  21658 * z ^ 2
private theorem candidate26OrdinarySharedWindow111Cover :
    splitPrime26Depth64D3D7AllMaskRequired &&&
        ShiftMaskRow.union candidate26OrdinarySharedWindow111Rows =
      splitPrime26Depth64D3D7AllMaskRequired :=
  by decide +kernel

private theorem candidate26OrdinarySharedWindow111Result {n : ℕ} (hs : Squarefree n)
    (hc : n ∉ critical) :
    Represents candidate26OrdinarySharedWindow111C.matrix.toQuadraticForm' n :=
  by
  let r : Fin 1344 := ⟨n % 1344, Nat.mod_lt _ (by decide)⟩
  let z := ShiftMaskRow.select candidate26OrdinarySharedWindow111Rows r.val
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
      candidate26OrdinarySharedWindow111Cost candidate26OrdinarySharedWindow111Rows
      candidate26OrdinarySharedWindow111Cover (by decide +kernel) r hr
  have hb :=
    ShiftMaskRow.cost_bound_of_cover candidate26OrdinarySharedWindow111Rows
      candidate26OrdinarySharedWindow111Cover candidate26OrdinarySharedWindow111Cost
      194922 (by decide +kernel) hr
  apply
    splitPrimeSharedWindow (r := r.val) (z := z) splitPrime26Depth64D3D7 21658 194922
      ![![1, 0, 0, 154], ![0, 1, 0, 35], ![0, 0, 1, 36], ![0, 0, 0, 68]]
      (by decide +kernel) hs rfl hb hg
  intro hn
  exact
    candidate26OrdinarySharedWindow111C.represents_initial_of_shared_binary_window
      sharedBinaryWindowBasisR512 194922 16 candidate26OrdinarySharedWindow111Pairs
      splitPrimeWindowExceptions (fun e he _ ↦ splitPrimeWindowException_mem e he)
      (by decide +kernel) hn hs hc

theorem candidate26OrdinarySharedWindow111_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 111).toQuadraticForm') :
    Universal Q := by
  apply universal_iff_squarefree_representation.mpr
  intro n _ hs
  by_cases he : n ∈ critical
  · exact hc n he
  · apply represents_of_comp f
    rw [hf,
      matrixQuadraticEqCheck_sound (A := candidate26FullUpgradeQuadTarget 111) (B :=
        candidate26OrdinarySharedWindow111C.matrix) (by decide +kernel)]
    exact candidate26OrdinarySharedWindow111Result hs he

end Freely290
