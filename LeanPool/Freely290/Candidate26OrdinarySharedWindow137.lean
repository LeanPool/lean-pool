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
public import LeanPool.Freely290.Candidate26OrdinarySharedWindow137Initial

/-! # Candidate 26 ordinary shared window 137

Finite checks and representation data for escalation candidate 26.
-/

@[expose] public section
namespace Freely290

private def candidate26OrdinarySharedWindow137Rows : List ShiftMaskRow :=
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
          0x4020420000000800,
          0xc04044020020400040804804004060024000400800804004420060000000c008,
          0x44004020020040000800c0000402002040004080080440006002400000084080,
          0x4004420020000000c00844000020420040000800804044020020400000804804,
          0x404060020000400840804004020060000000c00804004020420040000800c000,
          0x4402002000004080480440002002400040084080000442006000000080084400
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x840004000,
          0x0200000000008000040000204000000008000000400200000000008040040000,
          0x2000000040080000400002004000000080000400402000000000080040000002,
          0x0000000040804004000020004000000800004000420000000000800044000020,
          0x0000000008000000000200004000008040040000600000000008000040000200,
          0x00000000c0000400002000004000080000000002000000000080400440002000
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x40000000000000000000000000,
          0x0000000000000000000000400000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000040000040000000000000000000000000000000000000000000000040,
          0x0000000000000000000000000000000000000000400000000000000000000000
        ]⟩,
    ⟨4,
      freelyPackedNat%[
          0x400000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000400000000000000000000000000000
        ]⟩,
    ⟨5,
      freelyPackedNat%[
          0x400000000000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000400000000000000000000000000000000000000000
        ]⟩,
    ⟨7,
      freelyPackedNat%[
          0x40000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000400000000000000000000000000000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000400000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨14,
      freelyPackedNat%[
          0x4000000000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩]
private def candidate26OrdinarySharedWindow137Cost (z : ℕ) :=
  6630 * z ^ 2
private theorem candidate26OrdinarySharedWindow137Cover :
    splitPrime26Depth64D3D7AllMaskRequired &&&
        ShiftMaskRow.union candidate26OrdinarySharedWindow137Rows =
      splitPrime26Depth64D3D7AllMaskRequired :=
  by decide +kernel

private theorem candidate26OrdinarySharedWindow137Result {n : ℕ} (hs : Squarefree n)
    (hc : n ∉ critical) :
    Represents candidate26OrdinarySharedWindow137C.matrix.toQuadraticForm' n :=
  by
  let r : Fin 1344 := ⟨n % 1344, Nat.mod_lt _ (by decide)⟩
  let z := ShiftMaskRow.select candidate26OrdinarySharedWindow137Rows r.val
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
      candidate26OrdinarySharedWindow137Cost candidate26OrdinarySharedWindow137Rows
      candidate26OrdinarySharedWindow137Cover (by decide +kernel) r hr
  have hb :=
    ShiftMaskRow.cost_bound_of_cover candidate26OrdinarySharedWindow137Rows
      candidate26OrdinarySharedWindow137Cover candidate26OrdinarySharedWindow137Cost
      1299480 (by decide +kernel) hr
  apply
    splitPrimeSharedWindow (r := r.val) (z := z) splitPrime26Depth64D3D7 6630 1299480
      ![![1, 0, 0, 52], ![0, 1, 0, 35], ![0, 0, 1, 2], ![0, 0, 0, 34]] (by decide +kernel)
      hs rfl hb hg
  intro hn
  exact
    splitPrimeSlices_cover candidate26OrdinarySharedWindow137C false 1048576 1299480 2
      (by decide) (by decide) candidate26OrdinarySharedWindow137Finite hn hs (by simp) hc

theorem candidate26OrdinarySharedWindow137_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 137).toQuadraticForm') :
    Universal Q := by
  apply universal_iff_squarefree_representation.mpr
  intro n _ hs
  by_cases he : n ∈ critical
  · exact hc n he
  · apply represents_of_comp f
    rw [hf,
      matrixQuadraticEqCheck_sound (A := candidate26FullUpgradeQuadTarget 137) (B :=
        candidate26OrdinarySharedWindow137C.matrix) (by decide +kernel)]
    exact candidate26OrdinarySharedWindow137Result hs he

end Freely290
