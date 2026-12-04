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
public import LeanPool.Freely290.Candidate26OrdinarySharedWindow160Initial

/-! # Candidate 26 ordinary shared window 160

Finite checks and representation data for escalation candidate 26.
-/

@[expose] public section
namespace Freely290

private def candidate26OrdinarySharedWindow160Rows : List ShiftMaskRow :=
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
          0x4020420040000800,
          0xc04044020020400040804804404060024000400840804004420060000000c008,
          0x40004020420040000800c0404002002040004080480440406002400040084080,
          0x4000420060000000c00844004020420040000800c04044020020400040804804,
          0x404060024000400840804004420060000000c00840004020420040000800c040,
          0x40020020400040804800404060024000400840804004420060000000c0084400
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x800004000,
          0x0200000000008000040000200000000008000000000200000000008040040000,
          0x2000000000080000400002000400000080000400002000000000080000000002,
          0x0004000000804004000020000000000800004000020000000000800004000020,
          0x0000000008000000000200000000008040040000200000000008000040000200,
          0x0400000080000400002000000000080000000002000000000080400400002000
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x40000000000000000000000000,
          0x0400000000000000000000000000000000000000000000000000000000400000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000040000000000000000000000000040000000000000000000000,
          0x0000000000000000000400000000000000400000000000000000000000000000
        ]⟩,
    ⟨7,
      freelyPackedNat%[
          0x40000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000400000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000004000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000400000000000000000000000000000000000000000000000000000000000
        ]⟩]
private def candidate26OrdinarySharedWindow160Cost (z : ℕ) :=
  30906 * z ^ 2
private theorem candidate26OrdinarySharedWindow160Cover :
    splitPrime26Depth64D3D7AllMaskRequired &&&
        ShiftMaskRow.union candidate26OrdinarySharedWindow160Rows =
      splitPrime26Depth64D3D7AllMaskRequired :=
  by decide +kernel

private theorem candidate26OrdinarySharedWindow160Result {n : ℕ} (hs : Squarefree n)
    (hc : n ∉ critical) :
    Represents candidate26OrdinarySharedWindow160C.matrix.toQuadraticForm' n :=
  by
  let r : Fin 1344 := ⟨n % 1344, Nat.mod_lt _ (by decide)⟩
  let z := ShiftMaskRow.select candidate26OrdinarySharedWindow160Rows r.val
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
      candidate26OrdinarySharedWindow160Cost candidate26OrdinarySharedWindow160Rows
      candidate26OrdinarySharedWindow160Cover (by decide +kernel) r hr
  have hb :=
    ShiftMaskRow.cost_bound_of_cover candidate26OrdinarySharedWindow160Rows
      candidate26OrdinarySharedWindow160Cover candidate26OrdinarySharedWindow160Cost
      1514394 (by decide +kernel) hr
  apply
    splitPrimeSharedWindow (r := r.val) (z := z) splitPrime26Depth64D3D7 30906 1514394
      ![![1, 0, 0, 118], ![0, 1, 0, 33], ![0, 0, 1, 32], ![0, 0, 0, 68]]
      (by decide +kernel) hs rfl hb hg
  intro hn
  exact
    splitPrimeSlices_cover candidate26OrdinarySharedWindow160C false 1048576 1514394 2
      (by decide) (by decide) candidate26OrdinarySharedWindow160Finite hn hs (by simp) hc

theorem candidate26OrdinarySharedWindow160_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 160).toQuadraticForm') :
    Universal Q := by
  apply universal_iff_squarefree_representation.mpr
  intro n _ hs
  by_cases he : n ∈ critical
  · exact hc n he
  · apply represents_of_comp f
    rw [hf,
      matrixQuadraticEqCheck_sound (A := candidate26FullUpgradeQuadTarget 160) (B :=
        candidate26OrdinarySharedWindow160C.matrix) (by decide +kernel)]
    exact candidate26OrdinarySharedWindow160Result hs he

end Freely290
