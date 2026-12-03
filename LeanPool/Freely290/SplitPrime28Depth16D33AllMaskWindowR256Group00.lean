/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.SplitPrimeWindowCatalogue
public import LeanPool.Freely290.SplitPrime28Depth16D33AllMask
public import LeanPool.Freely290.Candidate28FullUpgradeTargets
public import LeanPool.Freely290.SharedBinaryWindowBasisR256Via512

/-! # Split prime 28 depth 16 d33 all mask window r256 group 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

private noncomputable def splitPrime28Depth16D33AllMaskWindowR256Group00Rows :
    Fin 2 → SplitPrimeWindowRow :=
  ![⟨⟨-1, -3, 0, -2, 5, -8, 10⟩, 10,
      ![![1, 0, 0, 4], ![0, 1, 0, 1], ![0, 0, 1, 2], ![0, 0, 0, 2]], 43560,
      [(0, 0), (1, 1), (1, 0), (0, 1), (2, 2), (1, 2), (2, 0), (-1, 1), (3, 3), (2, 3),
        (0, 2), (4, 4), (1, 3), (3, 0), (3, 4), (-2, 1), (-1, 2), (2, 4), (5, 5), (0, 3),
        (4, 5), (4, 0), (3, 5), (1, 4), (-2, 2), (6, 6), (5, 6), (4, 6), (6, 7)],
      [⟨0,
          freelyPackedNat%[
              0x68a6,
              0x8268a0ca4824ca6ca08a6826c24c228a68268a4ca08248a6ca48a2c26824c268,
              0xa28268a4ca4820ca68a48a6c22c248268a68228a48a4824ca2ca48a6c26c20c2
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x8248,
              0x2082482082482082482082482082482082482082482082482082482082482082,
              0x4820824820824820824820824820824820824820824820824820824820824820
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x400040000000400040000000400040000000400000000000400000000000400,
              0x0000000004000400000004000000000004000400000004000400000004000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x4800000020800000024000000820000000800000024800000020000000820000,
              0x0048000000208000000240000008200000008000000248000000200000008200
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x400000000000400000000000400000000000400000000000400000000,
              0x0004000000000004000000000004000000000004000000000004000000000004
            ]⟩,
        ⟨6,
          freelyPackedNat%[
              0x400,
              0x0000020000020000000004800000804004004020040020000000040804000800,
              0x0400040200000200040000008400008040000040200000200000000008000408
            ]⟩,
        ⟨12,
          freelyPackedNat%[
              0x4000000000004,
              0x0000000000040000000000000000000000000000000000000000000000000000
            ]⟩,
        ⟨18,
          freelyPackedNat%[
              0x4000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000040000000000040000000000000000000000
            ]⟩,
        ⟨24,
          freelyPackedNat%[
              0x4000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000040000000000000000000000000000
            ]⟩,
        ⟨30, 0x40000000000⟩,
        ⟨66,
          freelyPackedNat%[
              0x4000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩]⟩,
    ⟨⟨-1, 0, 0, 0, 5, 0, 10⟩, 10,
      ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]], 43560,
      [(0, 0), (1, 0), (0, 1), (-1, 1), (2, 0), (-2, 1), (0, 2), (3, 0), (-1, 2), (-3, 1),
        (-2, 2), (4, 0), (-3, 2), (-4, 1), (0, 3), (-1, 3), (-2, 3), (-4, 2), (5, 0),
        (0, 4), (-4, 3), (6, 0), (-2, 4), (-6, 1), (-4, 4), (0, 5), (8, 0), (-8, 1),
        (-4, 5), (-8, 2), (0, 6), (-8, 3), (-4, 6), (-8, 6)],
      [⟨0,
          freelyPackedNat%[
              0x68a6,
              0x8268a0ca4824ca6ca08a6826c24c228a68268a4ca08248a6ca48a2c26824c268,
              0xa28268a4ca4820ca68a48a6c22c248268a68228a48a4824ca2ca48a6c26c20c2
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x8248,
              0x2082482082482082482082482082482082482082482082482082482082482082,
              0x4820824820824820824820824820824820824820824820824820824820824820
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x400040000000400040000000400040000000400000000000400000000000400,
              0x0000000004000400000004000000000004000400000004000400000004000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x4800000020800000024000000820000000800000024800000020000000820000,
              0x0048000000208000000240000008200000008000000248000000200000008200
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x400000000000400000000000400000000000400000000000400000000,
              0x0004000000000004000000000004000000000004000000000004000000000004
            ]⟩,
        ⟨6,
          freelyPackedNat%[
              0x400,
              0x0000020000020000000004800000804004004020040020000000040804000800,
              0x0400040200000200040000008400008040000040200000200000000008000408
            ]⟩,
        ⟨12,
          freelyPackedNat%[
              0x4000000000004,
              0x0000000000040000000000000000000000000000000000000000000000000000
            ]⟩,
        ⟨18,
          freelyPackedNat%[
              0x4000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000040000000000040000000000000000000000
            ]⟩,
        ⟨24,
          freelyPackedNat%[
              0x4000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000040000000000000000000000000000
            ]⟩,
        ⟨30, 0x40000000000⟩,
        ⟨66,
          freelyPackedNat%[
              0x4000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩]⟩]

private def splitPrime28Depth16D33AllMaskWindowR256Group00Index : Fin 2 → Fin 259 :=
  ![65, 258]

private theorem splitPrime28Depth16D33AllMaskWindowR256Group00Valid :
    ∀ i,
      (splitPrime28Depth16D33AllMaskWindowR256Group00Rows i).check
          (candidate28FullUpgradeQuadTarget
            (splitPrime28Depth16D33AllMaskWindowR256Group00Index i))
          candidate28FullSeedMatrix 528 splitPrime28Depth16D33AllMaskRequired
          splitPrime28Depth16D33AllMaskDoubled sharedBinaryWindowBasisR256Via512 false =
        true :=
  by decide +kernel

private theorem splitPrime28Depth16D33AllMaskWindowR256Group00Guard (n : ℕ)
    (hs : Squarefree n) (_ : false = true → n % 16 = 14) :
    splitPrime28Depth16D33AllMaskRequired.testBit (n % 528) = true :=
  by
  let r : Fin 528 := ⟨n % 528, Nat.mod_lt _ (by decide)⟩
  have hsf : Squarefree (Nat.gcd r.val 528) :=
    by
    dsimp [r]
    rw [← Nat.gcd_rec]
    exact hs.squarefree_of_dvd (Nat.gcd_dvd_right 528 n)
  exact
    (splitPrime28Depth16D33AllMaskGuardValid r).trans
      (splitPrime28Depth16D33AllMaskGuard_of_squarefree r hsf)

private theorem splitPrime28Depth16D33AllMaskWindowR256Group00Rep (i : Fin 2) (n : ℕ)
    (hs : Squarefree n) (hz : false = true → n % 16 = 14) (he : n ∉ critical) :
    Represents
      (candidate28FullUpgradeQuadTarget
          (splitPrime28Depth16D33AllMaskWindowR256Group00Index i)).toQuadraticForm'
      n :=
  SplitPrimeWindowRow.represents splitPrime28Depth16D33
    splitPrime28Depth16D33AllMaskRequired splitPrime28Depth16D33AllMaskDoubled false
    splitPrime28Depth16D33AllMaskWindowR256Group00Guard
    splitPrime28Depth16D33AllMaskValues sharedBinaryWindowBasisR256Via512
    (splitPrime28Depth16D33AllMaskWindowR256Group00Rows i)
    (splitPrime28Depth16D33AllMaskWindowR256Group00Valid i) hs hz he

theorem splitPrime28Depth16D33AllMaskWindowR256Group00At065 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 65).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D33AllMaskWindowR256Group00Rep 0 n hs (by simp) he)
    hc f hf

theorem splitPrime28Depth16D33AllMaskWindowR256Group00At258 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 258).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D33AllMaskWindowR256Group00Rep 1 n hs (by simp) he)
    hc f hf

end Freely290
