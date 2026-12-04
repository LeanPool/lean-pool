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
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow237Initial

/-! # Candidate 28 ordinary shared window 237

Finite checks and representation data for escalation candidate 28.
-/

@[expose] public section
namespace Freely290

private def candidate28OrdinarySharedWindow237Rows : List ShiftMaskRow :=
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
          0x4c020424004a04808428024204840840028024204a00848024020404a4080c02,
          0x8424204844840428020204a00c48060024000a4080802c024604840844028424,
          0x200a04848420024004a40808068024204c0084002c020604a0080c020424004a,
          0x44808428024204840800028024200a00848024024404a4080c02842420480484,
          0x0428024204a00c48060024004a4080802c020604840804028424204a04848420,
          0x020004a40808068024200c4084002c024604a0084c020424000a048084280242,
          0x04840840028024204a00848024020404a4080c028424204844840428024204a0,
          0x0c08060024000a4080802c024604840844028424204a04848420024004a40808,
          0x068024204c4084002c020604a0080c020424004a448084280202048408400280,
          0x24200a00848024024404a4080c028424200804840428024204a00c4806002400,
          0x4a0080802c020604840804028424204a04848420024004a40808068024200c40
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x4004000000000000000040000000000040000000000400000000000,
          0x0000000000000000004000000000000000004000000000000000000000000000,
          0x0440000000000000000004000000000000400000000040000000400000000400,
          0x0000000000000000044000000000440000000000000000000000000000004000,
          0x0000000000000000000000000000000000004000000040000000040000000000,
          0x0040000004000000000040000000000000000000000000000440400000000000,
          0x0000040000000000040000000000400000000000000000000000000000000000,
          0x0040000000004000000000000000000000000000040000000000000000000400,
          0x0000000000000000000040000000400000000400000000000040000004000000,
          0x0000440000000000000000000000000000404000000000000000000000000000,
          0x0040000000004000000040000000040000000000000000000400000000004000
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
private def candidate28OrdinarySharedWindow237Cost (z : ℕ) :=
  52174 * z ^ 2
private theorem candidate28OrdinarySharedWindow237Cover :
    splitPrime28Depth64D5D9AllMaskRequired &&&
        ShiftMaskRow.union candidate28OrdinarySharedWindow237Rows =
      splitPrime28Depth64D5D9AllMaskRequired :=
  by decide +kernel

private theorem candidate28OrdinarySharedWindow237Result {n : ℕ} (hs : Squarefree n)
    (hc : n ∉ critical) :
    Represents candidate28OrdinarySharedWindow237C.matrix.toQuadraticForm' n :=
  by
  let r : Fin 2880 := ⟨n % 2880, Nat.mod_lt _ (by decide)⟩
  let z := ShiftMaskRow.select candidate28OrdinarySharedWindow237Rows r.val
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
      candidate28OrdinarySharedWindow237Cost candidate28OrdinarySharedWindow237Rows
      candidate28OrdinarySharedWindow237Cover (by decide +kernel) r hr
  have hb :=
    ShiftMaskRow.cost_bound_of_cover candidate28OrdinarySharedWindow237Rows
      candidate28OrdinarySharedWindow237Cover candidate28OrdinarySharedWindow237Cost
      1304350 (by decide +kernel) hr
  apply
    splitPrimeSharedWindow (r := r.val) (z := z) splitPrime28Depth64D5D9 52174 1304350
      ![![1, 0, 0, 16], ![0, 1, 0, 19], ![0, 0, 1, 32], ![0, 0, 0, 76]]
      (by decide +kernel) hs rfl hb hg
  intro hn
  exact
    splitPrimeSlices_cover candidate28OrdinarySharedWindow237C false 1048576 1304350 2
      (by decide) (by decide) candidate28OrdinarySharedWindow237Finite hn hs (by simp) hc

theorem candidate28OrdinarySharedWindow237_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 237).toQuadraticForm') :
    Universal Q := by
  apply universal_iff_squarefree_representation.mpr
  intro n _ hs
  by_cases he : n ∈ critical
  · exact hc n he
  · apply represents_of_comp f
    rw [hf,
      matrixQuadraticEqCheck_sound (A := candidate28FullUpgradeQuadTarget 237) (B :=
        candidate28OrdinarySharedWindow237C.matrix) (by decide +kernel)]
    exact candidate28OrdinarySharedWindow237Result hs he

end Freely290
