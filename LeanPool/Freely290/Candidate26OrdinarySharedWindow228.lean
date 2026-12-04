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
public import LeanPool.Freely290.Candidate26OrdinarySharedWindow228Initial

/-! # Candidate 26 ordinary shared window 228

Finite checks and representation data for escalation candidate 26.
-/

@[expose] public section
namespace Freely290

private def candidate26OrdinarySharedWindow228Rows : List ShiftMaskRow :=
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
          0x20000840000800,
          0x4240000200008000448000244000200048000008400200004200008040048000,
          0x64000020400800004800020040020000c0000480002400006000080040480002,
          0x4000020040800004c00024000020000840000800424000020000800044800024,
          0x4000200048000048400200004200008040048000640000204008000048000240,
          0x40020000c00004800024000060000800404800024000020040800004c0002400
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x4000420000000000,
          0x8000440000204000000048000000400200004000008040040000600000004008,
          0x00004000020040000000c0000400002000004000480040000002400000004080,
          0x0004400020000000000840004000420000000000800044000020400000004800,
          0x000040020000400000804004000060000000400800004000020040000000c000,
          0x0400002000004000480040000002400000004080000440002000000000084000
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x4000,
          0x0000000000000000000000000000000000000040000000000000000000000000,
          0x0000000000000000000000000000000000000000000000400000000000000000,
          0x0000000000004000000000000000000000004000000000000000000000000000,
          0x0040000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000400000000000000000000000000000400000000000
        ]⟩,
    ⟨4,
      freelyPackedNat%[
          0x40000000000000000000000000000000000000,
          4 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨5,
      freelyPackedNat%[
          0x400000000000000000000000000000000000000000,
          3 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨7,
      freelyPackedNat%[
          0x40000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000004000000000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨14,
      freelyPackedNat%[
          0x400000000000000000000000000000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000400000000000000000000000000000000000000000000000000000000000
        ]⟩]
private def candidate26OrdinarySharedWindow228Cost (z : ℕ) :=
  11118 * z ^ 2
private theorem candidate26OrdinarySharedWindow228Cover :
    splitPrime26Depth64D3D7AllMaskRequired &&&
        ShiftMaskRow.union candidate26OrdinarySharedWindow228Rows =
      splitPrime26Depth64D3D7AllMaskRequired :=
  by decide +kernel

private theorem candidate26OrdinarySharedWindow228Result {n : ℕ} (hs : Squarefree n)
    (hc : n ∉ critical) :
    Represents candidate26OrdinarySharedWindow228C.matrix.toQuadraticForm' n :=
  by
  let r : Fin 1344 := ⟨n % 1344, Nat.mod_lt _ (by decide)⟩
  let z := ShiftMaskRow.select candidate26OrdinarySharedWindow228Rows r.val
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
      candidate26OrdinarySharedWindow228Cost candidate26OrdinarySharedWindow228Rows
      candidate26OrdinarySharedWindow228Cover (by decide +kernel) r hr
  have hb :=
    ShiftMaskRow.cost_bound_of_cover candidate26OrdinarySharedWindow228Rows
      candidate26OrdinarySharedWindow228Cover candidate26OrdinarySharedWindow228Cost
      2179128 (by decide +kernel) hr
  apply
    splitPrimeSharedWindow (r := r.val) (z := z) splitPrime26Depth64D3D7 11118 2179128
      ![![1, 0, 0, 20], ![0, 1, 0, 3], ![0, 0, 1, 6], ![0, 0, 0, 34]] (by decide +kernel)
      hs rfl hb hg
  intro hn
  exact
    splitPrimeSlices_cover candidate26OrdinarySharedWindow228C false 1048576 2179128 3
      (by decide) (by decide) candidate26OrdinarySharedWindow228Finite hn hs (by simp) hc

theorem candidate26OrdinarySharedWindow228_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 228).toQuadraticForm') :
    Universal Q := by
  apply universal_iff_squarefree_representation.mpr
  intro n _ hs
  by_cases he : n ∈ critical
  · exact hc n he
  · apply represents_of_comp f
    rw [hf,
      matrixQuadraticEqCheck_sound (A := candidate26FullUpgradeQuadTarget 228) (B :=
        candidate26OrdinarySharedWindow228C.matrix) (by decide +kernel)]
    exact candidate26OrdinarySharedWindow228Result hs he

end Freely290
