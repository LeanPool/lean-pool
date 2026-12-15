/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.SplitPrime28Depth64D5D9AllMask
public import LeanPool.Freely290.Candidate28FullUpgradeTargets
public import LeanPool.Freely290.SplitPrimeBinaryWindow
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow218Initial

/-! # Candidate 28 ordinary shared window 218

Finite checks and representation data for escalation candidate 28.
-/

@[expose] public section
namespace Freely290

private def candidate28OrdinarySharedWindow218Rows : List ShiftMaskRow :=
  [⟨0,
      freelyPackedNat%[
          0x6a6e82cca8e24ae4,
          0xa2ec6a8acaa4a26a68c6e82caa4ae2a6e86ccace20ae4a6ec2e8a8ea4a66a2cc,
          0x6ac2caa4aa6a6a86c8ace24ae0a6e86e8acea0a66a6cc2ec28aa4ae6a2e868ca,
          0xca24aa4a6ac6e8acea4a62a6c86ec2caa0ae6a6e82cca8e24ae4a2ec6a8acaa4,
          0xa26a68c6e82caa4ae2a6e86ccace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a,
          0x6a86c8ace24ae0a6e86e8acea0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6,
          0xe8acea4a62a6c86ec2caa0ae6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82c,
          0xaa4ae2a6e86ccace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24a,
          0xe0a6e86e8acea0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6,
          0xc86ec2caa0ae6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
          0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
          0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
        ]⟩,
    ⟨1,
      freelyPackedNat%[
          0x84002c024604a008,
          0x4c020424044a04808428024204840c40028024204a00848024020004a4080c02,
          0x8424204844840428020204a00c48020024000e4080802c024204840844028424,
          0x240a04848420024004a40c0802802420480084002c020604a0080c020424044a,
          0x44808428024204840c00028024200a00848024024004a4080c02842420480484,
          0x0428024204a00c48020024004e4080802c020204840804028424244a04848420,
          0x020004a40c0802802420084084002c024604a0084c020424040a048084280242,
          0x04840c40028024204a00848024020004a4080c028424204844840428024204a0,
          0x0c08020024000e4080802c024204840844028424244a04848420024004a40c08,
          0x02802420484084002c020604a0080c020424044a44808428020204840c400280,
          0x24200a00848024024004a4080c028424200804840428024204a00c4802002400,
          0x4e0080802c020204840804028424244a04848420024004a40c08028024200840
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x4000000000000000000000000000000000000000440000000000,
          0x0000000000000000004000000000040000004000000000000400000000000000,
          0x0040000000000000000000000400000004400000000040000000400000000000,
          0x0000000000000000004000000000400000000000040000000000000000004000,
          0x0000000000000000040000000000000000004400000040000000000000000000,
          0x0040000000000400000044000000000000000000000000000040400000000000,
          0x0000000000000000000000000000440000000000000000000000000000000000,
          0x0040040000004000000000000400000000000000000000000000000000000000,
          0x0400000004000000000040000000400000000000000000000040000000000000,
          0x0000400000000000040000000000000000404000000000000000000004000000,
          0x0040000000004400000040000000000000000000000000000000040000004400
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x40000000000000000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000040000000000000000000000000000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000040000000000000000000000000000000000000000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000040000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨5,
      freelyPackedNat%[
          0x4000000000000000000000000000000000000000000,
          0x0000000000000000040000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000004000000000000000000000000000000000000000000000000000000,
          0x0000040000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000400,
          0x0000000000000000000000000000000000000000000000000000000004000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000400000000000000,
          0x0000000000000000000000000000000000000000000004000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩]
private def candidate28OrdinarySharedWindow218Cost (z : ℕ) :=
  48526 * z ^ 2
private theorem candidate28OrdinarySharedWindow218Cover :
    splitPrime28Depth64D5D9AllMaskRequired &&&
        ShiftMaskRow.union candidate28OrdinarySharedWindow218Rows =
      splitPrime28Depth64D5D9AllMaskRequired :=
  by decide +kernel

private theorem candidate28OrdinarySharedWindow218Result {n : ℕ} (hs : Squarefree n)
    (hc : n ∉ critical) :
    Represents candidate28OrdinarySharedWindow218C.matrix.toQuadraticForm' n :=
  by
  let r : Fin 2880 := ⟨n % 2880, Nat.mod_lt _ (by decide)⟩
  let z := ShiftMaskRow.select candidate28OrdinarySharedWindow218Rows r.val
  have hsf : Squarefree (Nat.gcd r.val 2880) :=
    by
    dsimp [r]
    rw [← Nat.gcd_rec]
    exact hs.squarefree_of_dvd (Nat.gcd_dvd_right 2880 n)
  have hr :=
    (splitPrime28Depth64D5D9AllMaskGuardValid r).trans
      (splitPrime28Depth64D5D9AllMaskGuard_of_squarefree r hsf)
  have hg :=
    ShiftMaskRow.periodic_good (by decide : 0 < 2880) splitPrime28Depth64D5D9AllMaskGood
      splitPrime28Depth64D5D9AllMaskPeriod splitPrime28Depth64D5D9AllMaskValues
      candidate28OrdinarySharedWindow218Cost candidate28OrdinarySharedWindow218Rows
      candidate28OrdinarySharedWindow218Cover (by decide +kernel) r hr
  have hb :=
    ShiftMaskRow.cost_bound_of_cover candidate28OrdinarySharedWindow218Rows
      candidate28OrdinarySharedWindow218Cover candidate28OrdinarySharedWindow218Cost
      1213150 (by decide +kernel) hr
  apply
    splitPrimeSharedWindow (r := r.val) (z := z) splitPrime28Depth64D5D9 48526 1213150
      ![![1, 0, 0, 88], ![0, 1, 0, 19], ![0, 0, 1, 24], ![0, 0, 0, 76]]
      (by decide +kernel) hs rfl hb hg
  intro hn
  exact
    splitPrimeSlices_cover candidate28OrdinarySharedWindow218C false 1048576 1213150 2
      (by decide) (by decide) candidate28OrdinarySharedWindow218Finite hn hs (by simp) hc

theorem candidate28OrdinarySharedWindow218_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 218).toQuadraticForm') :
    Universal Q := by
  apply universal_iff_squarefree_representation.mpr
  intro n _ hs
  by_cases he : n ∈ critical
  · exact hc n he
  · apply represents_of_comp f
    rw [hf,
      matrixQuadraticEqCheck_sound (A := candidate28FullUpgradeQuadTarget 218) (B :=
        candidate28OrdinarySharedWindow218C.matrix) (by decide +kernel)]
    exact candidate28OrdinarySharedWindow218Result hs he

end Freely290
