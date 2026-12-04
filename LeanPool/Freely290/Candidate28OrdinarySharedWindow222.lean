/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.SplitPrime28Depth16D5D33AllMask
public import LeanPool.Freely290.Candidate28FullUpgradeTargets
public import LeanPool.Freely290.SplitPrimeBinaryWindow
public import LeanPool.Freely290.SharedBinaryWindowBasisR256Via512

/-! # Candidate 28 ordinary shared window 222

Finite checks and representation data for escalation candidate 28.
-/

@[expose] public section
namespace Freely290

private def candidate28OrdinarySharedWindow222C : SplitBinaryQuartic :=
  ⟨-1, -2, 0, 0, 5, -2, 10⟩
private def candidate28OrdinarySharedWindow222Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (1, 2), (0, 2),
    (2, 2), (3, 0), (-1, 2), (-3, 1), (-2, 2), (4, 1), (4, 0), (0, 3), (2, 3), (4, 2),
    (-4, 1), (-2, 3), (4, 3), (-4, 2), (2, 4), (0, 4), (-6, 1)]
private def candidate28OrdinarySharedWindow222Rows : List ShiftMaskRow :=
  [⟨0,
      freelyPackedNat%[
          0x6aeec2eca8ea4ae6eaec,
          0xeacaeaa6ea6e6acee8aeea4ee2a6e8eecacea2ee6a6ec2ecaaea6ae6eaec6aca,
          0xeaa4aa6e6ac6e8aeea6ae2aee8eecacea2ee6aeec2eca8ea6ae6a2eceacacaa4,
          0xea6eeacee8aeea4ee2aee86ecacea0ae6aeecaecaaea6ae6e2eceacaeaa4ea6a,
          0x6acee8acea6ee2e6e86ecaeea2ae6aeec2ecaaea4ae6e2ec6acaeaa6aa6aeace,
          0xe8acea6ee2aee86ecacea2ae6a6ecaeca8ea4ae6eaeceacaeaa4ea6aeac6e8ac,
          0xea4ae2eee8eecaeea2ee6a6ecaecaaea4ae6a2eceacacaa6ea6e6ac6e8aeea6a,
          0xe2eee86ecaeea0ae6a6ec2ecaaea6ae6aaeceacacaa6ea6aeac6e8acea6ae2a6,
          0xe8eecacea0ee6aeecaecaaea4ae6aaec6acacaa4aa6eeacee8aeea6ee2e6e8ee,
          0xcaeea0ee6a6ecaeca8ea6ae6e2ec6acaeaa6aa6eeac6e8aeea4ae2e6e86ecaee,
          0xa2ae6aeecaeca8ea6ae6aaec6acacaa6aa6a6acee8acea4ee2eee8eecaeea0ee
        ]⟩,
    ⟨1,
      freelyPackedNat%[
          0x40024000600a4000402,
          0x0404040800008420040000a00408060004200c00008024000400840004028404,
          0x040800008428040000840400020004200c0004002c00060084000c0204042408,
          0x00000420040000a00400060004200e0004002400040084000c020404040a0000,
          0x8420040200800408060004000c0000002c00040084000c028404040800000420,
          0x040200800400068004200c00048024000600840004020404040a000404200402,
          0x00a40400020004000c00048024000400a4000c02040424080000842004000084,
          0x0400028004000c0004802c000400840004020404240800040428040200840408,
          0x020004200c00000024000400a40004020404240a000004200400008004080600,
          0x04000e0000802400060084000c02040404080000042804000084040802800400,
          0x0c00000024000600840004028404240800048420040200800400060004000e00
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x80000802000000080000,
          0x0020004004800000020004000840000020004000840008020000000800000020,
          0x0042448000000200040008400400200040008000000200000008400000200042,
          0x0480000002000400084000802000400080000002000000080000002000400480,
          0x0000020004000800008020004040840000020000200800000020004004800000,
          0x0200040008400000200040408000000200002008000000200040048000080200,
          0x0400080004002000400080000002000000084000002000400480000802000400,
          0x0800040020004240800000020000000840000020004004800000020004000840,
          0x0400200042008400000200000008400080200040048000000200040008000000,
          0x2000400084000002000000080000802000404480000002000420080004002000,
          0x4000840000020000000840000020004044800000020004200800000020004000
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x400000000,
          0x0000000000000000000000000000000000000000000000000004000000000000,
          0x0000000000000000000000000000000000000000000000040000000000000000,
          0x0000000000000000000000000000000000000000000400000000000000000004,
          0x0000000000000000000000000000000000000004000000000000000000040000,
          0x0000000000000000000000000000000000040000000000000000000000000000,
          0x0000000000000000000000000000000400000000000000000000000000000000,
          0x0000000000000000000000000004000000000000000000000000000000000000,
          0x0000000000000000000000040000000000000000000000000000000000000000,
          0x0000000000000000000400000000000000000000000000000000000000000000,
          0x0000000000000004000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨4,
      freelyPackedNat%[
          0x400000000000,
          0x0000000000000000004000000000000000000000000000004000000000000000,
          0x0000000000000040000000000000000000000000000040000000000000000000,
          0x0000000000400000000000000000004000000000400000000000000000000000,
          0x0000004000000000000000000000000000004000000000000000000040000000,
          0x0040000000000000000000000000000040000000000000000000000000000040,
          0x0000000000000000000000000000400000000000000000000000000000400000,
          0x0000000000000000000000004000000000000000000000000000004000000000,
          0x0000000000000000000040000000000000000000400000000040000000000000,
          0x0000000000000000400000000000000000000000000000400000000000000000,
          0x0040000000004000000000000000000000000000004000000000000000000000
        ]⟩]
private def candidate28OrdinarySharedWindow222Cost (z : ℕ) :=
  3078 * z ^ 2
private theorem candidate28OrdinarySharedWindow222Cover :
    splitPrime28Depth16D5D33AllMaskRequired &&&
        ShiftMaskRow.union candidate28OrdinarySharedWindow222Rows =
      splitPrime28Depth16D5D33AllMaskRequired :=
  by decide +kernel

private theorem candidate28OrdinarySharedWindow222Result {n : ℕ} (hs : Squarefree n)
    (hc : n ∉ critical) :
    Represents candidate28OrdinarySharedWindow222C.matrix.toQuadraticForm' n :=
  by
  let r : Fin 2640 := ⟨n % 2640, Nat.mod_lt _ (by decide)⟩
  let z := ShiftMaskRow.select candidate28OrdinarySharedWindow222Rows r.val
  have hsf : Squarefree (Nat.gcd r.val 2640) :=
    by
    dsimp [r]
    rw [← Nat.gcd_rec]
    exact hs.squarefree_of_dvd (Nat.gcd_dvd_right 2640 n)
  have hr :=
    (splitPrime28Depth16D5D33AllMaskGuardValid r).trans
      (splitPrime28Depth16D5D33AllMaskGuard_of_squarefree r hsf)
  have hg :=
    ShiftMaskRow.periodic_good (by decide : 0 < 2640) splitPrime28Depth16D5D33AllMaskGood
      splitPrime28Depth16D5D33AllMaskPeriod splitPrime28Depth16D5D33AllMaskValues
      candidate28OrdinarySharedWindow222Cost candidate28OrdinarySharedWindow222Rows
      candidate28OrdinarySharedWindow222Cover (by decide +kernel) r hr
  have hb :=
    ShiftMaskRow.cost_bound_of_cover candidate28OrdinarySharedWindow222Rows
      candidate28OrdinarySharedWindow222Cover candidate28OrdinarySharedWindow222Cost 49248
      (by decide +kernel) hr
  apply
    splitPrimeSharedWindow (r := r.val) (z := z) splitPrime28Depth16D5D33 3078 49248
      ![![1, 0, 0, 22], ![0, 1, 0, 0], ![0, 0, 1, 6], ![0, 0, 0, 19]] (by decide +kernel)
      hs rfl hb hg
  intro hn
  exact
    candidate28OrdinarySharedWindow222C.represents_initial_of_shared_binary_window
      sharedBinaryWindowBasisR256Via512 49248 14 candidate28OrdinarySharedWindow222Pairs
      splitPrimeWindowExceptions (fun e he _ ↦ splitPrimeWindowException_mem e he)
      (by decide +kernel) hn hs hc

theorem candidate28OrdinarySharedWindow222_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 222).toQuadraticForm') :
    Universal Q := by
  apply universal_iff_squarefree_representation.mpr
  intro n _ hs
  by_cases he : n ∈ critical
  · exact hc n he
  · apply represents_of_comp f
    rw [hf,
      matrixQuadraticEqCheck_sound (A := candidate28FullUpgradeQuadTarget 222) (B :=
        candidate28OrdinarySharedWindow222C.matrix) (by decide +kernel)]
    exact candidate28OrdinarySharedWindow222Result hs he

end Freely290
