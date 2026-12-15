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
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow199Initial

/-! # Candidate 28 ordinary shared window 199

Finite checks and representation data for escalation candidate 28.
-/

@[expose] public section
namespace Freely290

private def candidate28OrdinarySharedWindow199Rows : List ShiftMaskRow :=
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
          0x84002c020204a008,
          0x0c020424044a44808428020204840c40028024200a00848024024404a4080c02,
          0x8424200804840428024204a00c48020024004a0080802c020204840804028424,
          0x244a04848420024004a40c08028024200c4084002c024204a0084c020424044a,
          0x04808428024204840c40028024204a00848024020404a4080c02842420484484,
          0x0428020204a00c48020024000a4080802c024204840844028424240a04848420,
          0x024004a40c08028024204c0084002c020204a0080c020424044a448084280242,
          0x04840c00028024200a00848024024404a4080c028424204804840428024204a0,
          0x0c48020024004a4080802c020204840804028424244a04848420020004a40c08,
          0x028024200c4084002c024204a0084c020424040a04808428024204840c400280,
          0x24204a00848024020404a4080c028424204844840428024204a00c0802002400,
          0x0a4080802c024204840844028424244a04848420024004a40c08028024204c40
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x44000000,
          0x4000000000000000000000400000000000000000440000000000000000000000,
          0x0000004040000000000000000000040000000040000000004400000040000000,
          0x0000000000000000000000000400000040000000000004000000000000000000,
          0x4000000000000000000000000000040000000000400000000000000000000000,
          0x0000004000000000040000004000000000000400000000000000004000000000,
          0x0000000000000400000000400000000044000000400000000000000000000000,
          0x0000004000000000440000000000000000000000000000004000000000000000,
          0x0000040000000000000000004400000040000000000000000000004000000000,
          0x0400000040000000000004000000000000000040400000000000000000000000,
          0x0000040000000000400000000000000000000000000000000000004004000000,
          0x4000000000000400000000000000000000000000000000000000040000000000
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x400000000000000000000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000400000000000000000000000000000000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000400000000000000000000000000000000000000000000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0400000000000000000000000000000000000000000000000000000000000000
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
private def candidate28OrdinarySharedWindow199Cost (z : ℕ) :=
  43966 * z ^ 2
private theorem candidate28OrdinarySharedWindow199Cover :
    splitPrime28Depth64D5D9AllMaskRequired &&&
        ShiftMaskRow.union candidate28OrdinarySharedWindow199Rows =
      splitPrime28Depth64D5D9AllMaskRequired :=
  by decide +kernel

private theorem candidate28OrdinarySharedWindow199Result {n : ℕ} (hs : Squarefree n)
    (hc : n ∉ critical) :
    Represents candidate28OrdinarySharedWindow199C.matrix.toQuadraticForm' n :=
  by
  let r : Fin 2880 := ⟨n % 2880, Nat.mod_lt _ (by decide)⟩
  let z := ShiftMaskRow.select candidate28OrdinarySharedWindow199Rows r.val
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
      candidate28OrdinarySharedWindow199Cost candidate28OrdinarySharedWindow199Rows
      candidate28OrdinarySharedWindow199Cover (by decide +kernel) r hr
  have hb :=
    ShiftMaskRow.cost_bound_of_cover candidate28OrdinarySharedWindow199Rows
      candidate28OrdinarySharedWindow199Cover candidate28OrdinarySharedWindow199Cost
      1099150 (by decide +kernel) hr
  apply
    splitPrimeSharedWindow (r := r.val) (z := z) splitPrime28Depth64D5D9 43966 1099150
      ![![1, 0, 0, 116], ![0, 1, 0, 19], ![0, 0, 1, 4], ![0, 0, 0, 76]]
      (by decide +kernel) hs rfl hb hg
  intro hn
  exact
    splitPrimeSlices_cover candidate28OrdinarySharedWindow199C false 1048576 1099150 2
      (by decide) (by decide) candidate28OrdinarySharedWindow199Finite hn hs (by simp) hc

theorem candidate28OrdinarySharedWindow199_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 199).toQuadraticForm') :
    Universal Q := by
  apply universal_iff_squarefree_representation.mpr
  intro n _ hs
  by_cases he : n ∈ critical
  · exact hc n he
  · apply represents_of_comp f
    rw [hf,
      matrixQuadraticEqCheck_sound (A := candidate28FullUpgradeQuadTarget 199) (B :=
        candidate28OrdinarySharedWindow199C.matrix) (by decide +kernel)]
    exact candidate28OrdinarySharedWindow199Result hs he

end Freely290
