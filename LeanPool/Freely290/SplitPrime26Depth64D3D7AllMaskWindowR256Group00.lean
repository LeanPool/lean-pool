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
public import LeanPool.Freely290.SharedBinaryWindowBasisR256Via512

/-! # Split prime 26 depth 64 d3 d7 all mask window r256 group 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

/-- Chunk 0 of the table `splitPrime26Depth64D3D7AllMaskWindowR256Group00Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR256Group00RowsChunk0 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -2, -2, -4, 5, -4, 10⟩, 1190,
      ![![1, 0, 0, 24], ![0, 1, 0, 24], ![0, 0, 1, 14], ![0, 0, 0, 17]], 42840,
      [(0, 0), (1, 0), (0, 1), (2, 1), (2, 0), (-1, 1), (3, 1), (0, 2), (-2, 1), (3, 0),
        (4, 2), (4, 1), (-1, 2), (0, 3), (5, 2), (-3, 1), (4, 0), (-2, 2), (5, 1),
        (-1, 3), (6, 3), (6, 2), (-4, 1), (0, 4), (6, 1), (-2, 3), (-4, 2), (8, 4),
        (8, 2), (-6, 1), (0, 6), (-2, 5), (8, 0), (10, 3), (-4, 4)],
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
              0x4020020800004800,
              0xc24044020020800044804824004060024800400800824004420060800004c008,
              0x64004020020840004800c2000402402080004480082400006002480000484082,
              0x4004420020804004c00864000020020840004800824044024020800004804824,
              0x004060020800400840824004020060804004c00824004020020840000800c200,
              0x4402402080004480482400002002480040484082000442006080400480086400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x40000000,
              0x0000000040000000000000000000000000000000400000000000000040000000,
              0x0000000000000000000000004000000000000000400000000000000040000000,
              2 × 0x0000000040000000000000004000000000000000400000000000000040000000,
              0x0000000000000000000000004000000000000000400000000000000040000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x400000000000,
              0x0000000000000000000000004000000000000000000000000000000000000000,
              0x0000000040000000000000000000000040000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000400000000000,
              0x4000000000000000000000000000000000000000000000004000000000000000,
              0x0000000040000000000040000000000000000000000000000000000000000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x40000000000000000000000000,
              0x0000000000000000000000400000000000000000000000400000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000040000000000000000000000000000000000000000000000040,
              0x0000000000000000000000400000000000000000000000000000000000000000
            ]⟩,
        ⟨6,
          freelyPackedNat%[
              0x4000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000040000000000000000000,
              0x0000000000000000000000000000400000000000000000000000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 1 of the table `splitPrime26Depth64D3D7AllMaskWindowR256Group00Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR256Group00RowsChunk1 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -4, -2, 0, 5, -2, 10⟩, 1462,
      ![![1, 0, 0, 38], ![0, 1, 0, 4], ![0, 0, 1, 8], ![0, 0, 0, 17]], 52632,
      [(0, 0), (1, 0), (0, 1), (1, 1), (2, 1), (-1, 1), (2, 0), (1, 2), (0, 2), (2, 2),
        (-2, 1), (3, 1), (-1, 2), (3, 0), (2, 3), (1, 3), (0, 3), (-2, 2), (4, 1), (4, 2),
        (4, 0), (4, 3), (-4, 1), (0, 4), (4, 4), (-4, 2), (4, 5), (0, 5), (-4, 3), (4, 6),
        (0, 6), (-4, 4), (8, 3), (4, 7)],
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
              0x4020020840004800,
              0xc20004024020c00044800824400020024800004800824004420020804004c008,
              0x64000020420840004800824004024020c0000480482440402002080040080082,
              0x4004020060804004c00824004020420840000800c20004024020800044804824,
              0x400020024800404800820004420060804004800864004020420800004800c240,
              0x04020020c00044804824004020024800400800824004420060800004c0086400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x400000000000,
              0x0000000000000000000040000000400000004000400000000000000000000000,
              0x0000400000000000000040000000000000004000000000004000400000004000,
              0x0000400000000000000040000000000000004000000000000000400000000000,
              0x0000400000000000400040000000000000004000000000000000000000000000,
              0x0000400000000000000040004000000000004000000000000000400000000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x400000000000000000000040000000000000000000000000400000000000,
              0x0000000000000000000000000000000000000000000000000000000000400000,
              0x0000000000000000000000000000000000000000000040000000000000000000,
              0x0040000000000000000000000000000000000000000000000000400000000000,
              0x4000000000000000000000000000000000400000000000000000000000000000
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
              0x4000000000000000000000000000000000000000,
              3 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 2 of the table `splitPrime26Depth64D3D7AllMaskWindowR256Group00Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR256Group00RowsChunk2 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -4, -2, -2, 5, 2, 10⟩, 6290,
      ![![1, 0, 0, 70], ![0, 1, 0, 19], ![0, 0, 1, 4], ![0, 0, 0, 34]], 56610,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (0, 2), (-2, 1), (1, 2),
        (-1, 2), (2, 2), (3, 0), (3, 1), (-2, 2), (-3, 1), (0, 3), (1, 3), (3, 2),
        (-1, 3), (2, 3), (-3, 2), (4, 0), (4, 1), (-2, 3), (-4, 1)],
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
              0x4020020840004800,
              0xc24044024020c000448048244040600248000048408240044200608040008008,
              0x64004020020840004800c24044024020c0004480482040406002480000484082,
              0x4000420060804004800864004020020840004800c24040024020c00044804824,
              0x404060024800004840824004420060804000800864004020020840004800c240,
              0x44024020c0004080482040406002480000484082400042006080400480086000
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x400000000000,
              0x0000000000000000000000000000000000000000000000000000000000044000,
              0x0000000040000000000000000000000000000000000400000000000000000000,
              0x0004000000000000400000000000400000000000000004000000000000000000,
              0x0000000000000000000000000000000000044000000000004000000000000000,
              0x0000000000000400000400000000000000000000000400000000000040000400
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x4000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000040000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000004000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000040000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 3 of the table `splitPrime26Depth64D3D7AllMaskWindowR256Group00Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR256Group00RowsChunk3 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -2, -2, -4, 5, -2, 10⟩, 1598,
      ![![1, 0, 0, 22], ![0, 1, 0, 22], ![0, 0, 1, 10], ![0, 0, 0, 17]], 57528,
      [(0, 0), (1, 0), (0, 1), (1, 1), (2, 1), (2, 0), (-1, 1), (1, 2), (2, 2), (0, 2),
        (3, 1), (-2, 1), (3, 2), (3, 0), (-1, 2), (2, 3), (1, 3), (4, 1), (4, 2), (-3, 1),
        (0, 3), (-2, 2), (4, 0), (4, 3), (4, 4), (-2, 3), (0, 4), (6, 3), (6, 1), (-4, 2),
        (2, 5), (6, 5), (-6, 1), (4, 6), (8, 2), (-2, 5), (-4, 4), (8, 6)],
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
              0x20420800004800,
              0x820044020020800004804824004060020800004800824004020060800004c008,
              0x24004020020840000800c2400402402080004480082440402002480000484082,
              0x0004020020804004800864000020420800004800824044020020800004804824,
              0x000060020800004800824004020060800004c00824004020020840000800c240,
              0x0402402080004480082440402002480000084082000402002080400480086400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x4000000040000000,
              0x0000000040004000400000000000000040000000400000004000000040000000,
              0x4000000040000000400000004000000040000000400000004000000000000000,
              0x4000400040000000400000004000000040000000000000004000400040000000,
              0x0000000040000000400000004000000040000000400000004000000040000000,
              0x4000000040000000400000004000000000000000400040004000000040000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x4000000000000000000000004000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000040000000,
              0x0000000000000000000000000000000000000000400000000000000000000000,
              0x4040000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000040400000000000000000000000000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x40000000000000000000000000000000000000000000000000000000000000,
              4 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩,
        ⟨6,
          freelyPackedNat%[
              0x4000000000000000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000004000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩]⟩

private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR256Group00Rows :
    Fin 4 → SplitPrimeWindowRow :=
  ![splitPrime26Depth64D3D7AllMaskWindowR256Group00RowsChunk0,
    splitPrime26Depth64D3D7AllMaskWindowR256Group00RowsChunk1,
    splitPrime26Depth64D3D7AllMaskWindowR256Group00RowsChunk2,
    splitPrime26Depth64D3D7AllMaskWindowR256Group00RowsChunk3]

private def splitPrime26Depth64D3D7AllMaskWindowR256Group00Index : Fin 4 → Fin 236 :=
  ![99, 120, 128, 132]

private theorem splitPrime26Depth64D3D7AllMaskWindowR256Group00Valid :
    ∀ i,
      (splitPrime26Depth64D3D7AllMaskWindowR256Group00Rows i).check
          (candidate26FullUpgradeQuadTarget
            (splitPrime26Depth64D3D7AllMaskWindowR256Group00Index i))
          candidate26FullSeedMatrix 1344 splitPrime26Depth64D3D7AllMaskRequired
          splitPrime26Depth64D3D7AllMaskDoubled sharedBinaryWindowBasisR256Via512 false =
        true :=
  by decide +kernel

private theorem splitPrime26Depth64D3D7AllMaskWindowR256Group00Guard (n : ℕ)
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

private theorem splitPrime26Depth64D3D7AllMaskWindowR256Group00Rep (i : Fin 4) (n : ℕ)
    (hs : Squarefree n) (hz : false = true → n % 16 = 14) (he : n ∉ critical) :
    Represents
      (candidate26FullUpgradeQuadTarget
          (splitPrime26Depth64D3D7AllMaskWindowR256Group00Index i)).toQuadraticForm'
      n :=
  SplitPrimeWindowRow.represents splitPrime26Depth64D3D7
    splitPrime26Depth64D3D7AllMaskRequired splitPrime26Depth64D3D7AllMaskDoubled false
    splitPrime26Depth64D3D7AllMaskWindowR256Group00Guard
    splitPrime26Depth64D3D7AllMaskValues sharedBinaryWindowBasisR256Via512
    (splitPrime26Depth64D3D7AllMaskWindowR256Group00Rows i)
    (splitPrime26Depth64D3D7AllMaskWindowR256Group00Valid i) hs hz he

theorem splitPrime26Depth64D3D7AllMaskWindowR256Group00At099 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 99).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime26Depth64D3D7AllMaskWindowR256Group00Rep 0 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR256Group00At120 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 120).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime26Depth64D3D7AllMaskWindowR256Group00Rep 1 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR256Group00At128 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 128).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime26Depth64D3D7AllMaskWindowR256Group00Rep 2 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR256Group00At132 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 132).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime26Depth64D3D7AllMaskWindowR256Group00Rep 3 n hs (by simp) he)
    hc f hf

end Freely290
