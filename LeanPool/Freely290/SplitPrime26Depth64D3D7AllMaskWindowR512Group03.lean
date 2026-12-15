/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.SplitPrimeWindowCatalogue
public import LeanPool.Freely290.SplitPrime26Depth64D3D7AllMask
public import LeanPool.Freely290.Candidate26FullUpgradeTargets
public import LeanPool.Freely290.SharedBinaryWindowBasisR512

/-! # Split prime 26 depth 64 d3 d7 all mask window r512 group 03

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR512Group03Rows :
    Fin 4 → SplitPrimeWindowRow :=
  ![⟨⟨-1, 0, -2, 0, 5, -6, 10⟩, 2278,
      ![![1, 0, 0, 6], ![0, 1, 0, 6], ![0, 0, 1, 12], ![0, 0, 0, 17]], 82008,
      [(0, 0), (1, 0), (1, 1), (0, 1), (2, 1), (2, 0), (-1, 1), (3, 1), (2, 2), (1, 2),
        (-2, 1), (3, 0), (0, 2), (3, 2), (4, 1), (-1, 2), (4, 2), (-3, 1), (4, 0), (2, 3),
        (3, 3), (-2, 2), (4, 3), (0, 3), (-4, 1), (4, 4), (-4, 2), (0, 4), (4, 5), (8, 2),
        (8, 3), (-4, 3), (8, 1), (8, 4), (8, 0), (-8, 1)],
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
              0x4020420800004800,
              0xc24004020020c00044804824004060024800400800824004420020800004c008,
              0x64004020020800004800c20004024020c0004480082440006002480000484082,
              0x4004420020804004c00864000020420800004800824004024020c00004804824,
              0x404060020800400840824004020020804004c00824004020420800000800c200,
              0x0402402080004480482440002002480040484082000442002080400480086400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x400040000000000000004000000000000000400000000000400040000000,
              0x0000000040000000000000004000000000000000400000000000000040000000,
              0x0000000040000000000000004000000000000000400040000000000000000000,
              0x0000000040000000000000004000400000000000400000000000000040000000,
              0x4000000040000000000000000000000000000000400000004000000040000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x40000000,
              0x0000000000000000000000000000000000000040000000000000000000000000,
              0x0000000000000000000000400000000000000000000000000000000000000000,
              0x0000000000000000000000000000000040000000000000000000000040000000,
              0x0000000000000040000000000000000000000000000000000000400000000040,
              0x0000000000000000000000004000000000000000000000000000000000000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x400000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000400000000000000000000000000000000000000000
            ]⟩,
        ⟨6,
          freelyPackedNat%[
              0x4000000000000000000000000000000000000000000000000000,
              3 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩]⟩,
    ⟨⟨-1, -2, -2, -2, 5, 0, 10⟩, 9554,
      ![![1, 0, 0, 38], ![0, 1, 0, 21], ![0, 0, 1, 8], ![0, 0, 0, 34]], 85986,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (0, 2), (1, 2),
        (3, 0), (3, 1), (2, 2), (-1, 2), (-3, 1), (-2, 2), (3, 2), (4, 0), (4, 1), (1, 3),
        (0, 3), (2, 3), (-4, 1), (4, 2), (-2, 3), (-4, 2), (4, 3), (6, 1)],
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
              0x8240440240208000448048244040600248004048408240044200608040008008,
              0x6400402042084000480082404402402080004480482040406002480040484082,
              0x4000420060804004800864004020420840004800824040024020800044804824,
              0x4040600248004048408240044200608040008008640040204208400048008240,
              0x4402402080004080482040406002480040484082400042006080400480086000
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x4000000000004000000000000000000000000000000000000000000000040000,
              0x0000000000000000000040000000000040000000000400000000000000000000,
              0x0004000000000000000000000000000000000000400004000000400000000000,
              0x0000000000000000000000000000000000040000000000000000000000004000,
              0x0000000040000400000400000000000000000000000400000000000000000400
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x4000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000400000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000004000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000040000000
            ]⟩]⟩,
    ⟨⟨-1, 0, -2, -2, 5, -2, 10⟩, 10370,
      ![![1, 0, 0, 6], ![0, 1, 0, 23], ![0, 0, 1, 12], ![0, 0, 0, 34]], 93330,
      [(0, 0), (1, 0), (0, 1), (1, 1), (2, 0), (-1, 1), (2, 1), (-2, 1), (1, 2), (0, 2),
        (3, 1), (3, 0), (2, 2), (-1, 2), (-3, 1), (3, 2), (4, 1), (-2, 2), (4, 0), (1, 3),
        (4, 2), (2, 3), (0, 3), (-4, 1), (4, 3), (-2, 3), (2, 4), (6, 0)],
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
              0xc24044024020c000408048200040600248004048408240000200608040048008,
              0x60004020420840004800c24044024020c0004480482400406002480040484082,
              0x4004020060804000800864004020420840004800c24044024020c00044804820,
              0x004060024800404840824000020060804004800864004020420840004800c240,
              0x40024020c0004480482400406002480040484082400402006080400080086400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x40000044000000000000000000000040000000000004000,
              0x0400000000000000000000000000000000000000000040000000000000000000,
              0x0000000000000004400000000000000000000000000000000000000000000004,
              0x4000000000000000000000040000000000004000000000000000000000000000,
              0x0400000000000000000040000000000000000000000000000000000440000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x4000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000400000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000004000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000040000000000000000000
            ]⟩]⟩,
    ⟨⟨-1, 0, -2, 0, 5, -2, 10⟩, 2822,
      ![![1, 0, 0, 2], ![0, 1, 0, 2], ![0, 0, 1, 4], ![0, 0, 0, 17]], 101592,
      [(0, 0), (1, 0), (0, 1), (1, 1), (2, 0), (-1, 1), (2, 1), (-2, 1), (3, 0), (0, 2),
        (1, 2), (3, 1), (2, 2), (-1, 2), (-3, 1), (-2, 2), (3, 2), (4, 0), (4, 1),
        (-4, 1), (1, 3), (0, 3), (4, 2), (2, 3), (-2, 3), (-4, 2), (4, 3), (0, 4),
        (-4, 3), (4, 4), (0, 5), (-4, 4), (8, 1), (8, 0), (4, 5), (8, 2), (-8, 1), (8, 3),
        (-8, 2)],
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
              0x824044024020c00004804824004060020800000840824004020060804004c008,
              0x2400402042084000080082004402402080004480482400002002480000484082,
              0x0004420060804004800864004020420800004800824044020020c00044804824,
              0x004060024800000800824004420060800004c008640040200208400048008200,
              0x04024020c00044800824000060024800004840824004420020804004c0086400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x4000000000000000,
              0x4000000000000000400000004000000040000000000000004000000000000000,
              0x4000000000000000400040000000000040000000000040004000000000000000,
              0x4000000000000000000000000000000040000000400000004000000000000000,
              0x4000000000000000400000000000000040000000000000000000000000004000,
              0x4000000000000000400040000000000000000000000000004000000000000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x40000000000000000000000000,
              0x0000000000000000000000400000000000000000000000000000000040000000,
              0x0000000000000000400000000000000000000000000000000000000000000000,
              0x0000000000004040000000000000000000000000000000004000000000000040,
              0x0000000000000000000000000000000040000000000000000000000000000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x400000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000400000000000000000000000000000000000000000
            ]⟩,
        ⟨6,
          freelyPackedNat%[
              0x4000000000000000000000000000,
              4 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩]⟩]

private def splitPrime26Depth64D3D7AllMaskWindowR512Group03Index : Fin 4 → Fin 236 :=
  ![188, 196, 212, 232]

private theorem splitPrime26Depth64D3D7AllMaskWindowR512Group03Valid :
    ∀ i,
      (splitPrime26Depth64D3D7AllMaskWindowR512Group03Rows i).check
          (candidate26FullUpgradeQuadTarget
            (splitPrime26Depth64D3D7AllMaskWindowR512Group03Index i))
          candidate26FullSeedMatrix 1344 splitPrime26Depth64D3D7AllMaskRequired
          splitPrime26Depth64D3D7AllMaskDoubled sharedBinaryWindowBasisR512 false =
        true :=
  by decide +kernel

private theorem splitPrime26Depth64D3D7AllMaskWindowR512Group03Guard (n : ℕ)
    (hs : Squarefree n) (_ : false = true → n % 16 = 14) :
    splitPrime26Depth64D3D7AllMaskRequired.testBit (n % 1344) = true :=
  by
  let r : Fin 1344 := ⟨n % 1344, Nat.mod_lt _ (by decide)⟩
  have hsf : Squarefree (Nat.gcd r.val 1344) :=
    by
    dsimp [r]
    rw [← Nat.gcd_rec]
    exact hs.squarefree_of_dvd (Nat.gcd_dvd_right 1344 n)
  exact
    (splitPrime26Depth64D3D7AllMaskGuardValid r).trans
      (splitPrime26Depth64D3D7AllMaskGuard_of_squarefree r hsf)

private theorem splitPrime26Depth64D3D7AllMaskWindowR512Group03Rep (i : Fin 4) (n : ℕ)
    (hs : Squarefree n) (hz : false = true → n % 16 = 14) (he : n ∉ critical) :
    Represents
      (candidate26FullUpgradeQuadTarget
          (splitPrime26Depth64D3D7AllMaskWindowR512Group03Index i)).toQuadraticForm'
      n :=
  SplitPrimeWindowRow.represents splitPrime26Depth64D3D7
    splitPrime26Depth64D3D7AllMaskRequired splitPrime26Depth64D3D7AllMaskDoubled false
    splitPrime26Depth64D3D7AllMaskWindowR512Group03Guard
    splitPrime26Depth64D3D7AllMaskValues sharedBinaryWindowBasisR512
    (splitPrime26Depth64D3D7AllMaskWindowR512Group03Rows i)
    (splitPrime26Depth64D3D7AllMaskWindowR512Group03Valid i) hs hz he

theorem splitPrime26Depth64D3D7AllMaskWindowR512Group03At188 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 188).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime26Depth64D3D7AllMaskWindowR512Group03Rep 0 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR512Group03At196 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 196).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime26Depth64D3D7AllMaskWindowR512Group03Rep 1 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR512Group03At212 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 212).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime26Depth64D3D7AllMaskWindowR512Group03Rep 2 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR512Group03At232 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 232).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime26Depth64D3D7AllMaskWindowR512Group03Rep 3 n hs (by simp) he)
    hc f hf

end Freely290
