/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27KernelGrouped17794Genus1Classes
public import LeanPool.Freely290.Candidate27KernelGrouped17794Genus1FrameData
public import LeanPool.Freely290.GroupedFrameKernels
public import LeanPool.Freely290.CompactGroupedCosetTransfer
public import LeanPool.Freely290.GroupedKernelLabelPlanes
public import LeanPool.Freely290.TiledFiniteBool

/-! # Candidate 27 kernel grouped 17794 genus 1 q31 data

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 n
genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31N (i : Fin 33) : Fin 3 → ℤ :=
  (#[![0, 1, 9], ![1, 0, 10], ![1, 23, 2], ![1, 24, 6], ![1, 30, 7], ![1, 14, 30],
          ![1, 25, 6], ![1, 11, 10], ![1, 25, 7], ![1, 16, 12], ![0, 0, 0], ![1, 0, 20],
          ![1, 5, 17], ![0, 1, 30], ![1, 11, 15], ![1, 17, 17], ![1, 20, 16],
          ![1, 22, 25], ![1, 23, 26], ![1, 2, 13], ![1, 5, 22], ![1, 14, 19], ![1, 2, 2],
          ![1, 22, 26], ![1, 27, 16], ![1, 7, 12], ![1, 17, 25], ![1, 24, 30],
          ![1, 30, 15], ![1, 20, 19], ![1, 27, 13], ![1, 9, 20], ![1, 16, 22]] :
        Array (Fin 3 → ℤ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 w
genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31W (i : Fin 328) : Fin 3 → ℤ :=
  (#[![4, 23, 16], ![1, 17, 6], ![5, 17, 17], ![17, 13, 15], ![17, 20, 23], ![2, 27, 8],
          ![25, 2, 18], ![1, 17, 10], ![15, 18, 27], ![16, 18, 15], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![17, 28, 6],
          ![8, 12, 17], ![4, 21, 2], ![29, 21, 2], ![2, 13, 13], ![3, 10, 27],
          ![1, 15, 5], ![28, 1, 9], ![24, 18, 28], ![8, 6, 10], ![1, 22, 26],
          ![4, 18, 28], ![2, 27, 8], ![5, 20, 20], ![14, 27, 7], ![25, 4, 23],
          ![23, 7, 22], ![12, 20, 28], ![21, 5, 12], ![11, 8, 5], ![24, 4, 12],
          ![16, 12, 29], ![28, 23, 21], ![2, 27, 8], ![1, 19, 10], ![2, 8, 8],
          ![11, 19, 21], ![5, 27, 11], ![2, 18, 16], ![16, 22, 12], ![17, 29, 22],
          ![15, 11, 27], ![1, 22, 22], ![10, 7, 1], ![20, 14, 2], ![5, 21, 20],
          ![19, 15, 29], ![17, 8, 24], ![11, 1, 17], ![28, 4, 18], ![24, 2, 12],
          ![11, 6, 26], ![26, 20, 17], ![23, 7, 22], ![10, 23, 22], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![22, 18, 26], ![30, 27, 27], ![29, 4, 23], ![11, 13, 13],
          ![17, 20, 23], ![30, 2, 27], ![24, 3, 3], ![4, 26, 26], ![14, 21, 16],
          ![30, 16, 26], ![13, 7, 28], ![10, 19, 21], ![8, 28, 18], ![21, 1, 12],
          ![19, 13, 21], ![21, 16, 2], ![2, 26, 17], ![22, 1, 5], ![2, 7, 20],
          ![22, 4, 17], ![30, 22, 6], ![22, 2, 8], ![26, 16, 6], ![22, 2, 3],
          ![5, 20, 20], ![16, 22, 12], ![21, 28, 28], ![10, 3, 12], ![30, 14, 25],
          ![24, 23, 7], ![13, 30, 6], ![13, 7, 7], ![26, 17, 22], ![11, 8, 5],
          ![6, 27, 11], ![30, 12, 21], ![4, 6, 24], ![0, 0, 0], ![0, 0, 0], ![9, 28, 4],
          ![8, 21, 21], ![14, 21, 16], ![21, 24, 30], ![19, 22, 17], ![9, 17, 20],
          ![30, 18, 15], ![26, 10, 11], ![0, 0, 0], ![0, 0, 0], ![6, 23, 17], ![0, 0, 0],
          ![9, 19, 10], ![18, 24, 3], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![14, 26, 2], ![1, 24, 27], ![29, 10, 30], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![17, 2, 2], ![7, 17, 28], ![16, 30, 2], ![0, 0, 0], ![23, 9, 27],
          ![24, 19, 27], ![12, 9, 14], ![25, 10, 2], ![7, 17, 28], ![19, 4, 12],
          ![30, 14, 25], ![13, 12, 29], ![5, 11, 14], ![25, 4, 23], ![15, 26, 16],
          ![23, 7, 22], ![14, 21, 16], ![7, 13, 1], ![29, 10, 30], ![17, 2, 2],
          ![24, 14, 3], ![9, 16, 28], ![19, 22, 17], ![3, 20, 18], ![22, 2, 3],
          ![23, 1, 21], ![9, 27, 14], ![18, 26, 10], ![5, 21, 20], ![30, 27, 27],
          ![6, 28, 30], ![17, 10, 15], ![28, 21, 12], ![10, 6, 5], ![28, 22, 16],
          ![29, 1, 21], ![30, 14, 21], ![29, 10, 30], ![22, 18, 26], ![10, 30, 19],
          ![29, 28, 11], ![4, 6, 9], ![19, 15, 29], ![16, 22, 12], ![17, 7, 23],
          ![27, 13, 5], ![26, 14, 14], ![21, 1, 12], ![24, 2, 12], ![29, 5, 30],
          ![24, 23, 21], ![7, 21, 4], ![16, 5, 15], ![21, 1, 12], ![24, 2, 12],
          ![1, 17, 6], ![6, 27, 11], ![27, 13, 3], ![19, 26, 2], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![2, 7, 20], ![20, 14, 11], ![8, 11, 4], ![3, 30, 28],
          ![19, 26, 2], ![18, 19, 24], ![10, 11, 9], ![4, 15, 5], ![25, 12, 7],
          ![26, 28, 13], ![25, 12, 7], ![27, 19, 11], ![23, 20, 27], ![2, 7, 20],
          ![18, 17, 9], ![21, 5, 12], ![21, 20, 22], ![28, 5, 1], ![0, 0, 0],
          ![17, 29, 22], ![20, 23, 26], ![14, 6, 2], ![26, 17, 22], ![7, 21, 4],
          ![24, 23, 21], ![16, 5, 15], ![17, 7, 23], ![27, 13, 3], ![20, 21, 7],
          ![29, 5, 30], ![19, 26, 2], ![26, 24, 14], ![20, 21, 7], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![29, 28, 19], ![18, 17, 9], ![25, 7, 7],
          ![5, 3, 18], ![27, 19, 11], ![6, 19, 24], ![27, 28, 26], ![11, 17, 29],
          ![21, 24, 10], ![3, 30, 28], ![12, 5, 29], ![2, 3, 20], ![20, 14, 11],
          ![28, 5, 1], ![10, 30, 19], ![13, 14, 2], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]] :
        Array (Fin 3 → ℤ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 labels
part 0 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31LabelsPart0 : Array ℕ :=
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10,
    10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10,
    10, 11, 12, 13, 13, 11, 12, 12, 11, 13, 11, 12, 13, 13, 11, 12, 13, 11, 12]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 labels
part 1 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31LabelsPart1 : Array ℕ :=
  #[14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 5, 6, 25, 26, 8, 13, 11, 12, 27, 28, 22,
    25, 26, 29, 30, 24, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 31, 32,
    31, 32, 27, 32, 23, 31, 29, 23, 27, 31, 32, 23, 27, 29, 23, 27, 32, 23, 27, 31, 31]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 labels
part 2 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31LabelsPart2 : Array ℕ :=
  #[32, 29, 31, 29, 32, 32, 27, 31, 23, 8, 13, 30, 1, 4, 10, 10, 26, 8, 26, 22, 24, 13,
    12, 11, 10, 10, 23, 10, 31, 27, 10, 10, 10, 10, 10, 32, 23, 31, 10, 10, 10, 10, 10,
    10, 10, 10, 29, 25, 25, 10, 25, 24, 22, 29, 25, 22, 25, 27, 29, 24, 12, 11, 24, 11]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 labels
part 3 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31LabelsPart3 : Array ℕ :=
  #[22, 25, 29, 25, 22, 32, 27, 11, 12, 24, 11, 22, 25, 29, 12, 27, 24, 25, 29, 22, 27,
    24, 32, 11, 12, 22, 26, 9, 18, 14, 16, 31, 15, 17, 11, 12, 24, 32, 29, 25, 27, 10, 10,
    10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 2]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 labels
part 4 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31LabelsPart4 : Array ℕ :=
  #[3, 0, 3, 0, 2, 2, 0, 3, 0, 2, 3, 0, 2, 3, 3, 2, 0, 10, 23, 13, 1, 17, 8, 28, 9, 4, 31,
    15, 25, 2, 3, 28, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10,
    27, 18, 27, 0, 18, 18, 0, 27, 27, 18, 0, 27, 18, 0, 18]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 labels
part 5 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31LabelsPart5 : Array ℕ :=
  #[27, 10, 10, 10, 10, 10, 10, 10]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 labels
genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31Labels (j : ℕ) : ℕ :=
  let part :=
    match j / 64 with
    | 0 => candidate27KernelGrouped17794Genus1Q31LabelsPart0
    | 1 => candidate27KernelGrouped17794Genus1Q31LabelsPart1
    | 2 => candidate27KernelGrouped17794Genus1Q31LabelsPart2
    | 3 => candidate27KernelGrouped17794Genus1Q31LabelsPart3
    | 4 => candidate27KernelGrouped17794Genus1Q31LabelsPart4
    | 5 => candidate27KernelGrouped17794Genus1Q31LabelsPart5
    | _ => #[]
  part.getD (j % 64) 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 kind
genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31Kind (i : Fin 328) : Fin 33 :=
  ⟨candidate27KernelGrouped17794Genus1Q31Labels i.val % 33, Nat.mod_lt _ (by decide)⟩

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 cols
genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31Cols (i : Fin 33) : ℕ :=
  (#[freelyPackedNat%[
      0x489000000001094a,
      0x0000000000000000000000000000000000000000000000000000000000000001
    ],
          0x1000000000000000000000000000000000100000000000000000000000000000000002,
          0x200092308000000000000000000000000000000000000000000000000000000000000004,
          0x400064850000000000000000000000000000000000000000000000000000000000000008,
          0x20000000000000000000000000000000000200000000000000000000000000000000010,
          0x8000000000000000020, 0x10000000000000000040, 0x80,
          0x4000000000000000000000000000000002020000000000000080000000000000000100,
          0x10000000000000008000000000000000000000000000000000000000000000000000200,
          freelyPackedNat%[
              0xfe0001ffff00020000,
              0x7ffffe000000000000023fc7cb00c000000001fff800000000003ffffffffc00
            ],
          0x400800480a000000000800000000000000002000048a4400000000000,
          0x801004100100000000040000000000000000400009118800000000000,
          0x800000000000000000000000000000020040000000000000100002643000000000000,
          0x20000000000000000000000000000000000000010000000000000000,
          0x80000000000000100000000000000000000000000000000000000020000000000000000,
          0x40000000000000000000000000000000000000040000000000000000,
          0x2000000000000200000000000000000000000000000000000000080000000000000000,
          freelyPackedNat%[
              0xa464000000000000,
              0x0000000010000000000000000000000000000000000000100000000000000000
            ],
          0x200000000000000000, 0x400000000000000000, 0x800000000000000000,
          0x2080811009000000008000000000000002001000000000000000000,
          0x400000000000000000000000000100400010012448000000002000000000000000000,
          0x1000210200480800000010000000000000040004000000000000000000,
          0x10000000000000800002100a014580000000000000000000004020000000000000000000,
          0x4000000000000000005000000000000008040000000000000000000,
          freelyPackedNat%[
              0x1130a000000000000,
              0x0000010000108040020000002000004024882000000800000000000000000000
            ],
          0x808000000000000000000000000000000000000000000000001000000000000000000000,
          0x4000042004042040000000000a01020000010000000000000000000000,
          0x80000000000020000000000000000000000,
          0x400000000000000800000000000002010000084c0110a00000000000000000000000000,
          0x2000400020000000080000003108205400000000000000000000000000] :
        Array (ℕ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 tag
planes genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31TagPlanes : BitPlane.Words :=
  [freelyPackedNat%[
      0x1130a00005d3c6485,
      0x000001c78896b4cea765c03034a015cef7dfaa00014b2aaa6ee74000000002aa
    ],
    freelyPackedNat%[
        0xffb76fffff6c06f6b5,
        0xffffff05b6988cd1a2923ff7ff8dc9c4f6ddabfffaaa533348a47ffffffffccc
      ],
    0x8e8c000000000049a30c691514b0403014682d8ed3578a0003351bc3b75b8000000000f0,
    freelyPackedNat%[
        0xff130bffff9dca0000,
        0x7fffffddadb7f7ceff6fffe7fbf7cecee59b2bffffdfe403ffffffffffffff00
      ],
    freelyPackedNat%[
        0x1b76e000094a40000,
        0x000001d2d63fba5f4ffdc030341d09cef7dfaa0007f867fc0000000000000000
      ],
    0x2000400020000000080000003108205400000000000000000000000000]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 factor
check genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31FactorCheck (i : Fin 328) : Bool :=
  decide
    (∀ a b : Fin 3,
      candidate27KernelGrouped17794Genus1Frames i a b % (31 : ℤ) =
        (candidate27KernelGrouped17794Genus1Q31W i a *
            candidate27KernelGrouped17794Genus1Q31N
              (candidate27KernelGrouped17794Genus1Q31Kind i) b) %
          (31 : ℤ))
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile0 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 0 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile1 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 8 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile2 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 16 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile3 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 24 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile4 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 32 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile5 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 40 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile6 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 48 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile7 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 56 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile8 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 64 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile9 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 72 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile10 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 80 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile11 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 88 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile12 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 96 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile13 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 104 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile14 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 112 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile15 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 120 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile16 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 128 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile17 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 136 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile18 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 144 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile19 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 152 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile20 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 160 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile21 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 168 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile22 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 176 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile23 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 184 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile24 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 192 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile25 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 200 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile26 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 208 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile27 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 216 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile28 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 224 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile29 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 232 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile30 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 240 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile31 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 248 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile32 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 256 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile33 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 264 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile34 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 272 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile35 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 280 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile36 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 288 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile37 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 296 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile38 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 304 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile39 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 312 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31FactorTile40 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31FactorCheck 3 320 = true := by
  decide +kernel
theorem candidate27KernelGrouped17794Genus1Q31FactorAll (i : Fin 328) :
    candidate27KernelGrouped17794Genus1Q31FactorCheck i = true :=
  by
  apply
    forall_fin_of_bool_tiles (p := candidate27KernelGrouped17794Genus1Q31FactorCheck)
      (depth := 3) (count := 41) (by decide)
  intro t
  fin_cases t
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile0
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile1
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile2
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile3
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile4
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile5
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile6
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile7
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile8
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile9
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile10
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile11
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile12
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile13
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile14
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile15
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile16
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile17
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile18
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile19
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile20
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile21
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile22
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile23
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile24
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile25
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile26
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile27
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile28
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile29
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile30
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile31
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile32
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile33
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile34
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile35
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile36
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile37
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile38
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile39
  · exact candidate27KernelGrouped17794Genus1Q31FactorTile40

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 k
genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31K :
    GroupedFrameKernels 31 33 candidate27KernelGrouped17794Genus1Frames
    where
  normal := candidate27KernelGrouped17794Genus1Q31N
  weight := candidate27KernelGrouped17794Genus1Q31W
  kind := candidate27KernelGrouped17794Genus1Q31Kind
  column := candidate27KernelGrouped17794Genus1Q31Cols
  member :=
    groupedKernelMembers_of_label_planes candidate27KernelGrouped17794Genus1Q31TagPlanes
      candidate27KernelGrouped17794Genus1Q31Kind
      candidate27KernelGrouped17794Genus1Q31Cols (by decide +kernel) (by decide +kernel)
  factor i a
    b := of_decide_eq_true (candidate27KernelGrouped17794Genus1Q31FactorAll i) a b

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 val
part 000 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ValPart000 : Array (ℕ) :=
  #[0x0,
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000000000000023fc7cb00c000000001fff800000000003ffffffffc80
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000000000000023fc7cb00c000000001fff800002000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000000000000023fc7cb00c000000001fff800002000003ffffffffc80
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000000000000023fc7cb00c000000001fff800004000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000000000000023fc7cb00c000000001fff800004000003ffffffffc80
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000000000000023fc7cb00c000000001fff800006000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000000000000023fc7cb00c000000001fff800008000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000000000000023fc7cb00c000000001fff800008000003ffffffffc80
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000000000000023fc7cb00c000000001fff80000a000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000000000000023fc7cb00c000000001fff80000c000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000000000000023fc7cb00c000000001fff800080000003ffffffffc20
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000000000000023fc7cb00c000000001fff800080000003ffffffffca0
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000000000000023fc7cb00c000000001fff800082000003ffffffffc20
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000000000000023fc7cb00c000000001fff800084000003ffffffffc20
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000000000000023fc7cb00c000000001fff800088000003ffffffffc20
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000000000000023fc7cb00c000000001fff800100000003ffffffffc40
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000000000000023fc7cb00c000000001fff800100000003ffffffffcc0
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000000000000023fc7cb00c000000001fff800102000003ffffffffc40
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000000000000023fc7cb00c000000001fff800104000003ffffffffc40
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000000000000023fc7cb00c000000001fff800108000003ffffffffc40
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000000000000023fc7cb00c000000001fff800180000003ffffffffc60
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000000000000023fc7cb00c800000001fffa00000000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000000000000023fc7cb00c800000001fffa00000000003ffffffffc80
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000000000000023fc7cb00c800000001fffa00002000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000000000000023fc7cb00c800000001fffa00004000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000000000000023fc7cb00c800000001fffa00008000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000000000000023fc7cb00c800000001fffa00080000003ffffffffc20
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000000000000023fc7cb00c800000001fffa00100000003ffffffffc40
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000208081100923fc7cb08c000000001fff820010000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000208081100923fc7cb08c000000001fff820010000003ffffffffc80
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000208081100923fc7cb08c000000001fff820012000003ffffffffc00
      ]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 val
part 001 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ValPart001 : Array (ℕ) :=
  #[freelyPackedNat%[
      0xfe0001ffff00020000,
      0x7ffffe000208081100923fc7cb08c000000001fff820014000003ffffffffc00
    ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000208081100923fc7cb08c000000001fff820018000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000208081100923fc7cb08c000000001fff820090000003ffffffffc20
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000208081100923fc7cb08c000000001fff820110000003ffffffffc40
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000208081100923fc7cb08c800000001fffa20010000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000400000000023fc7cb05c000000001fff880400000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000400000000023fc7cb05c000000001fff880400000003ffffffffc80
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000400000000023fc7cb05c000000001fff880402000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000400000000023fc7cb05c000000001fff880404000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000400000000023fc7cb05c000000001fff880408000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000400000000023fc7cb05c000000001fff880480000003ffffffffc20
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000400000000023fc7cb05c000000001fff880500000003ffffffffc40
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000400000000023fc7cb05c800000001fffa80400000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000608081100923fc7cb0dc000000001fff8a0410000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe002000000000023fc7cb00c000000001fff800000100003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe002000000000023fc7cb00c000000001fff800000100003ffffffffc80
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe002000000000023fc7cb00c000000001fff800002100003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe002000000000023fc7cb00c000000001fff800004100003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe002000000000023fc7cb00c000000001fff800008100003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe002000000000023fc7cb00c000000001fff800080100003ffffffffc20
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe002000000000023fc7cb00c000000001fff800100100003ffffffffc40
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe002000000000023fc7cb00c800000001fffa00000100003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe002208081100923fc7cb08c000000001fff820010100003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe002400000000023fc7cb05c000000001fff880400100003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe004000000000023fc7cb00c000000001fff800000400003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe004000000000023fc7cb00c000000001fff800000400003ffffffffc80
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe004000000000023fc7cb00c000000001fff800002400003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe004000000000023fc7cb00c000000001fff800004400003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe004000000000023fc7cb00c000000001fff800008400003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe004000000000023fc7cb00c000000001fff800080400003ffffffffc20
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe004000000000023fc7cb00c000000001fff800100400003ffffffffc40
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe004000000000023fc7cb00c800000001fffa00000400003ffffffffc00
      ]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 val
part 002 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ValPart002 : Array (ℕ) :=
  #[freelyPackedNat%[
      0xfe0001ffff00020000,
      0x7ffffe004208081100923fc7cb08c000000001fff820010400003ffffffffc00
    ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe004400000000023fc7cb05c000000001fff880400400003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe006000000000023fc7cb00c000000001fff800000500003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe0400800480a0023fc7cb80c000000001fff802000048a47ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe0400800480a0023fc7cb80c000000001fff802000048a47ffffffffc80
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe0400800480a0023fc7cb80c000000001fff802002048a47ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe0400800480a0023fc7cb80c000000001fff802004048a47ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe0400800480a0023fc7cb80c000000001fff802008048a47ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe0400800480a0023fc7cb80c000000001fff802080048a47ffffffffc20
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe0400800480a0023fc7cb80c000000001fff802100048a47ffffffffc40
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe0400800480a0023fc7cb80c800000001fffa02000048a47ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe0402880c91a0923fc7cb88c000000001fff822010048a47ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe0404800480a0023fc7cb85c000000001fff882400048a47ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe0420800480a0023fc7cb80c000000001fff802000148a47ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe0440800480a0023fc7cb80c000000001fff802000448a47ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe080100410010023fc7cb40c000000001fff80400009118bffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe080100410010023fc7cb40c000000001fff80400009118bffffffffc80
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe080100410010023fc7cb40c000000001fff80400209118bffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe080100410010023fc7cb40c000000001fff80400409118bffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe080100410010023fc7cb40c000000001fff80400809118bffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe080100410010023fc7cb40c000000001fff80408009118bffffffffc20
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe080100410010023fc7cb40c000000001fff80410009118bffffffffc40
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe080100410010023fc7cb40c800000001fffa0400009118bffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe080308491110923fc7cb48c000000001fff82401009118bffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe080500410010023fc7cb45c000000001fff88440009118bffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe082100410010023fc7cb40c000000001fff80400019118bffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe084100410010023fc7cb40c000000001fff80400049118bffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe0c01804580b0023fc7cbc0c000000001fff8060000d9bcfffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe1000210200480a3fc7cb10c000000001fffc00040000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe1000210200480a3fc7cb10c000000001fffc00040000003ffffffffc80
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe1000210200480a3fc7cb10c000000001fffc00042000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe1000210200480a3fc7cb10c000000001fffc00044000003ffffffffc00
      ]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 val
part 003 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ValPart003 : Array (ℕ) :=
  #[freelyPackedNat%[
      0xfe0001ffff00020000,
      0x7ffffe1000210200480a3fc7cb10c000000001fffc00048000003ffffffffc00
    ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe1000210200480a3fc7cb10c000000001fffc000c0000003ffffffffc20
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe1000210200480a3fc7cb10c000000001fffc00140000003ffffffffc40
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe1000210200480a3fc7cb10c800000001fffe00040000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe1002290a11489a3fc7cb18c000000001fffc20050000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe1004210200480a3fc7cb15c000000001fffc80440000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe1020210200480a3fc7cb10c000000001fffc00040100003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe1040210200480a3fc7cb10c000000001fffc00040400003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe1400a10680e80a3fc7cb90c000000001fffc02040048a47ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe1801214300580a3fc7cb50c000000001fffc0404009118bffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe200040002000023fcfcb00c031082055fff800000000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe200040002000023fcfcb00c031082055fff800000000003ffffffffc80
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe200040002000023fcfcb00c031082055fff800002000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe200040002000023fcfcb00c031082055fff800004000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe200040002000023fcfcb00c031082055fff800008000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe200040002000023fcfcb00c031082055fff800080000003ffffffffc20
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe200040002000023fcfcb00c031082055fff800100000003ffffffffc40
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe200040002000023fcfcb00c831082055fffa00000000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe200248083100923fcfcb08c031082055fff820010000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe200440002000023fcfcb05c031082055fff880400000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe202040002000023fcfcb00c031082055fff800000100003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe204040002000023fcfcb00c031082055fff800000400003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe2400c004a0a0023fcfcb80c031082055fff802000048a47ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe280140412010023fcfcb40c031082055fff80400009118bffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe3000610220480a3fcfcb10c031082055fffc00040000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe400004200404227fc7cb00c00a010201fff900000000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe400004200404227fc7cb00c00a010201fff900000000003ffffffffc80
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe400004200404227fc7cb00c00a010201fff900002000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe400004200404227fc7cb00c00a010201fff900004000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe400004200404227fc7cb00c00a010201fff900008000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe400004200404227fc7cb00c00a010201fff900080000003ffffffffc20
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe400004200404227fc7cb00c00a010201fff900100000003ffffffffc40
      ]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 val
part 004 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ValPart004 : Array (ℕ) :=
  #[freelyPackedNat%[
      0xfe0001ffff00020000,
      0x7ffffe400004200404227fc7cb00c80a010201fffb00000000003ffffffffc00
    ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe40020c281504b27fc7cb08c00a010201fff920010000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe400404200404227fc7cb05c00a010201fff980400000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe402004200404227fc7cb00c00a010201fff900000100003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe404004200404227fc7cb00c00a010201fff900000400003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe4400842484a4227fc7cb80c00a010201fff902000048a47ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe480104610414227fc7cb40c00a010201fff90400009118bffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe50002522044c2a7fc7cb10c00a010201fffd00040000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe600044202404227fcfcb00c03b092255fff900000000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00060000,
        0x7ffffe000000000000023fd7cf00c100124481fff800020000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00060000,
        0x7ffffe000000000000023fd7cf00c100124481fff800020000003ffffffffc80
      ],
    freelyPackedNat%[
        0xfe0001ffff00060000,
        0x7ffffe000000000000023fd7cf00c100124481fff800022000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00060000,
        0x7ffffe000000000000023fd7cf00c100124481fff800024000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00060000,
        0x7ffffe000000000000023fd7cf00c100124481fff800028000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00060000,
        0x7ffffe000000000000023fd7cf00c100124481fff8000a0000003ffffffffc20
      ],
    freelyPackedNat%[
        0xfe0001ffff00060000,
        0x7ffffe000000000000023fd7cf00c100124481fff800120000003ffffffffc40
      ],
    freelyPackedNat%[
        0xfe0001ffff00060000,
        0x7ffffe000000000000023fd7cf00c900124481fffa00020000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00060000,
        0x7ffffe000208081100923fd7cf08c100124481fff820030000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00060000,
        0x7ffffe000400000000023fd7cf05c100124481fff880420000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00060000,
        0x7ffffe002000000000023fd7cf00c100124481fff800020100003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00060000,
        0x7ffffe004000000000023fd7cf00c100124481fff800020400003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00060000,
        0x7ffffe0400800480a0023fd7cf80c100124481fff802020048a47ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00060000,
        0x7ffffe080100410010023fd7cf40c100124481fff80402009118bffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00060000,
        0x7ffffe1000210200480a3fd7cf10c100124481fffc00060000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00060000,
        0x7ffffe200040002000023fdfcf00c1311a64d5fff800020000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00060000,
        0x7ffffe400004200404227fd7cf00c10a134681fff900020000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff000a0000,
        0x7ffffe000000000000023fc7cb20c400000001fff801000026433ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff000a0000,
        0x7ffffe000000000000023fc7cb20c400000001fff801000026433ffffffffc80
      ],
    freelyPackedNat%[
        0xfe0001ffff000a0000,
        0x7ffffe000000000000023fc7cb20c400000001fff801002026433ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff000a0000,
        0x7ffffe000000000000023fc7cb20c400000001fff801004026433ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff000a0000,
        0x7ffffe000000000000023fc7cb20c400000001fff801008026433ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff000a0000,
        0x7ffffe000000000000023fc7cb20c400000001fff801080026433ffffffffc20
      ]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 val
part 005 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ValPart005 : Array (ℕ) :=
  #[freelyPackedNat%[
      0xfe0001ffff000a0000,
      0x7ffffe000000000000023fc7cb20c400000001fff801100026433ffffffffc40
    ],
    freelyPackedNat%[
        0xfe0001ffff000a0000,
        0x7ffffe000000000000023fc7cb20cc00000001fffa01000026433ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff000a0000,
        0x7ffffe000208081100923fc7cb28c400000001fff821010026433ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff000a0000,
        0x7ffffe000400000000023fc7cb25c400000001fff881400026433ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff000a0000,
        0x7ffffe002000000000023fc7cb20c400000001fff801000126433ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff000a0000,
        0x7ffffe004000000000023fc7cb20c400000001fff801000426433ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff000a0000,
        0x7ffffe0400800480a0023fc7cba0c400000001fff80300006ee77ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff000a0000,
        0x7ffffe080100410010023fc7cb60c400000001fff8050000b75bbffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff000a0000,
        0x7ffffe1000210200480a3fc7cb30c400000001fffc01040026433ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff000a0000,
        0x7ffffe200040002000023fcfcb20c431082055fff801000026433ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff000a0000,
        0x7ffffe400004200404227fc7cb20c40a010201fff901000026433ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff000e0000,
        0x7ffffe000000000000023fd7cf20c500124481fff801020026433ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00120000,
        0x7ffffe000000000000023fc7cb00d000000001fff800000000003ffffffffc02
      ],
    freelyPackedNat%[
        0xfe0001ffff00120000,
        0x7ffffe000000000000023fc7cb00d000000001fff800000000003ffffffffc82
      ],
    freelyPackedNat%[
        0xfe0001ffff00120000,
        0x7ffffe000000000000023fc7cb00d000000001fff800002000003ffffffffc02
      ],
    freelyPackedNat%[
        0xfe0001ffff00120000,
        0x7ffffe000000000000023fc7cb00d000000001fff800004000003ffffffffc02
      ],
    freelyPackedNat%[
        0xfe0001ffff00120000,
        0x7ffffe000000000000023fc7cb00d000000001fff800008000003ffffffffc02
      ],
    freelyPackedNat%[
        0xfe0001ffff00120000,
        0x7ffffe000000000000023fc7cb00d000000001fff800080000003ffffffffc22
      ],
    freelyPackedNat%[
        0xfe0001ffff00120000,
        0x7ffffe000000000000023fc7cb00d000000001fff800100000003ffffffffc42
      ],
    freelyPackedNat%[
        0xfe0001ffff00120000,
        0x7ffffe000000000000023fc7cb00d800000001fffa00000000003ffffffffc02
      ],
    freelyPackedNat%[
        0xfe0001ffff00120000,
        0x7ffffe000208081100923fc7cb08d000000001fff820010000003ffffffffc02
      ],
    freelyPackedNat%[
        0xfe0001ffff00120000,
        0x7ffffe000400000000023fc7cb05d000000001fff880400000003ffffffffc02
      ],
    freelyPackedNat%[
        0xfe0001ffff00120000,
        0x7ffffe002000000000023fc7cb00d000000001fff800000100003ffffffffc02
      ],
    freelyPackedNat%[
        0xfe0001ffff00120000,
        0x7ffffe004000000000023fc7cb00d000000001fff800000400003ffffffffc02
      ],
    freelyPackedNat%[
        0xfe0001ffff00120000,
        0x7ffffe0400800480a0023fc7cb80d000000001fff802000048a47ffffffffc02
      ],
    freelyPackedNat%[
        0xfe0001ffff00120000,
        0x7ffffe080100410010023fc7cb40d000000001fff80400009118bffffffffc02
      ],
    freelyPackedNat%[
        0xfe0001ffff00120000,
        0x7ffffe1000210200480a3fc7cb10d000000001fffc00040000003ffffffffc02
      ],
    freelyPackedNat%[
        0xfe0001ffff00120000,
        0x7ffffe200040002000023fcfcb00d031082055fff800000000003ffffffffc02
      ],
    freelyPackedNat%[
        0xfe0001ffff00120000,
        0x7ffffe400004200404227fc7cb00d00a010201fff900000000003ffffffffc02
      ],
    freelyPackedNat%[
        0xfe0001ffff00160000,
        0x7ffffe000000000000023fd7cf00d100124481fff800020000003ffffffffc02
      ],
    freelyPackedNat%[
        0xfe0001ffff001a0000,
        0x7ffffe000000000000023fc7cb20d400000001fff801000026433ffffffffc02
      ],
    freelyPackedNat%[
        0xfe0001ffff00220000,
        0x7ffffe020000000000023fc7cb00c000000001fff800000800003ffffffffc00
      ]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 val
part 006 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ValPart006 : Array (ℕ) :=
  #[freelyPackedNat%[
      0xfe0001ffff00220000,
      0x7ffffe020000000000023fc7cb00c000000001fff800000800003ffffffffc80
    ],
    freelyPackedNat%[
        0xfe0001ffff00220000,
        0x7ffffe020000000000023fc7cb00c000000001fff800002800003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00220000,
        0x7ffffe020000000000023fc7cb00c000000001fff800004800003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00220000,
        0x7ffffe020000000000023fc7cb00c000000001fff800008800003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00220000,
        0x7ffffe020000000000023fc7cb00c000000001fff800080800003ffffffffc20
      ],
    freelyPackedNat%[
        0xfe0001ffff00220000,
        0x7ffffe020000000000023fc7cb00c000000001fff800100800003ffffffffc40
      ],
    freelyPackedNat%[
        0xfe0001ffff00220000,
        0x7ffffe020000000000023fc7cb00c800000001fffa00000800003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00220000,
        0x7ffffe020208081100923fc7cb08c000000001fff820010800003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00220000,
        0x7ffffe020400000000023fc7cb05c000000001fff880400800003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00220000,
        0x7ffffe022000000000023fc7cb00c000000001fff800000900003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00220000,
        0x7ffffe024000000000023fc7cb00c000000001fff800000c00003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00220000,
        0x7ffffe0600800480a0023fc7cb80c000000001fff802000848a47ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00220000,
        0x7ffffe0a0100410010023fc7cb40c000000001fff80400089118bffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00220000,
        0x7ffffe1200210200480a3fc7cb10c000000001fffc00040800003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00220000,
        0x7ffffe220040002000023fcfcb00c031082055fff800000800003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00220000,
        0x7ffffe420004200404227fc7cb00c00a010201fff900000800003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00260000,
        0x7ffffe020000000000023fd7cf00c100124481fff800020800003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff002a0000,
        0x7ffffe020000000000023fc7cb20c400000001fff801000826433ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00320000,
        0x7ffffe020000000000023fc7cb00d000000001fff800000800003ffffffffc02
      ],
    freelyPackedNat%[
        0xfe0001ffff00420000,
        0x7ffffe000000000000023fc7cb02c200000001fff800800000003ffffffffd00
      ],
    freelyPackedNat%[
        0xfe0001ffff00420000,
        0x7ffffe000000000000023fc7cb02c200000001fff800800000003ffffffffd80
      ],
    freelyPackedNat%[
        0xfe0001ffff00420000,
        0x7ffffe000000000000023fc7cb02c200000001fff800802000003ffffffffd00
      ],
    freelyPackedNat%[
        0xfe0001ffff00420000,
        0x7ffffe000000000000023fc7cb02c200000001fff800804000003ffffffffd00
      ],
    freelyPackedNat%[
        0xfe0001ffff00420000,
        0x7ffffe000000000000023fc7cb02c200000001fff800808000003ffffffffd00
      ],
    freelyPackedNat%[
        0xfe0001ffff00420000,
        0x7ffffe000000000000023fc7cb02c200000001fff800880000003ffffffffd20
      ],
    freelyPackedNat%[
        0xfe0001ffff00420000,
        0x7ffffe000000000000023fc7cb02c200000001fff800900000003ffffffffd40
      ],
    freelyPackedNat%[
        0xfe0001ffff00420000,
        0x7ffffe000000000000023fc7cb02ca00000001fffa00800000003ffffffffd00
      ],
    freelyPackedNat%[
        0xfe0001ffff00420000,
        0x7ffffe000208081100923fc7cb0ac200000001fff820810000003ffffffffd00
      ],
    freelyPackedNat%[
        0xfe0001ffff00420000,
        0x7ffffe000400000000023fc7cb07c200000001fff880c00000003ffffffffd00
      ],
    freelyPackedNat%[
        0xfe0001ffff00420000,
        0x7ffffe002000000000023fc7cb02c200000001fff800800100003ffffffffd00
      ],
    freelyPackedNat%[
        0xfe0001ffff00420000,
        0x7ffffe004000000000023fc7cb02c200000001fff800800400003ffffffffd00
      ],
    freelyPackedNat%[
        0xfe0001ffff00420000,
        0x7ffffe0400800480a0023fc7cb82c200000001fff802800048a47ffffffffd00
      ]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 val
part 007 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ValPart007 : Array (ℕ) :=
  #[freelyPackedNat%[
      0xfe0001ffff00420000,
      0x7ffffe080100410010023fc7cb42c200000001fff80480009118bffffffffd00
    ],
    freelyPackedNat%[
        0xfe0001ffff00420000,
        0x7ffffe1000210200480a3fc7cb12c200000001fffc00840000003ffffffffd00
      ],
    freelyPackedNat%[
        0xfe0001ffff00420000,
        0x7ffffe200040002000023fcfcb02c231082055fff800800000003ffffffffd00
      ],
    freelyPackedNat%[
        0xfe0001ffff00420000,
        0x7ffffe400004200404227fc7cb02c20a010201fff900800000003ffffffffd00
      ],
    freelyPackedNat%[
        0xfe0001ffff00460000,
        0x7ffffe000000000000023fd7cf02c300124481fff800820000003ffffffffd00
      ],
    freelyPackedNat%[
        0xfe0001ffff004a0000,
        0x7ffffe000000000000023fc7cb22c600000001fff801800026433ffffffffd00
      ],
    freelyPackedNat%[
        0xfe0001ffff00520000,
        0x7ffffe000000000000023fc7cb02d200000001fff800800000003ffffffffd02
      ],
    freelyPackedNat%[
        0xfe0001ffff00620000,
        0x7ffffe020000000000023fc7cb02c200000001fff800800800003ffffffffd00
      ],
    freelyPackedNat%[
        0xfe0001ffff01020000,
        0x7ffffe000800000000023fc7cb00c000000001fff800000000003ffffffffe00
      ],
    freelyPackedNat%[
        0xfe0001ffff01020000,
        0x7ffffe000800000000023fc7cb00c000000001fff800000000003ffffffffe80
      ],
    freelyPackedNat%[
        0xfe0001ffff01020000,
        0x7ffffe000800000000023fc7cb00c000000001fff800002000003ffffffffe00
      ],
    freelyPackedNat%[
        0xfe0001ffff01020000,
        0x7ffffe000800000000023fc7cb00c000000001fff800004000003ffffffffe00
      ],
    freelyPackedNat%[
        0xfe0001ffff01020000,
        0x7ffffe000800000000023fc7cb00c000000001fff800008000003ffffffffe00
      ],
    freelyPackedNat%[
        0xfe0001ffff01020000,
        0x7ffffe000800000000023fc7cb00c000000001fff800080000003ffffffffe20
      ],
    freelyPackedNat%[
        0xfe0001ffff01020000,
        0x7ffffe000800000000023fc7cb00c000000001fff800100000003ffffffffe40
      ],
    freelyPackedNat%[
        0xfe0001ffff01020000,
        0x7ffffe000800000000023fc7cb00c800000001fffa00000000003ffffffffe00
      ],
    freelyPackedNat%[
        0xfe0001ffff01020000,
        0x7ffffe000a08081100923fc7cb08c000000001fff820010000003ffffffffe00
      ],
    freelyPackedNat%[
        0xfe0001ffff01020000,
        0x7ffffe000c00000000023fc7cb05c000000001fff880400000003ffffffffe00
      ],
    freelyPackedNat%[
        0xfe0001ffff01020000,
        0x7ffffe002800000000023fc7cb00c000000001fff800000100003ffffffffe00
      ],
    freelyPackedNat%[
        0xfe0001ffff01020000,
        0x7ffffe004800000000023fc7cb00c000000001fff800000400003ffffffffe00
      ],
    freelyPackedNat%[
        0xfe0001ffff01020000,
        0x7ffffe0408800480a0023fc7cb80c000000001fff802000048a47ffffffffe00
      ],
    freelyPackedNat%[
        0xfe0001ffff01020000,
        0x7ffffe080900410010023fc7cb40c000000001fff80400009118bffffffffe00
      ],
    freelyPackedNat%[
        0xfe0001ffff01020000,
        0x7ffffe1008210200480a3fc7cb10c000000001fffc00040000003ffffffffe00
      ],
    freelyPackedNat%[
        0xfe0001ffff01020000,
        0x7ffffe200840002000023fcfcb00c031082055fff800000000003ffffffffe00
      ],
    freelyPackedNat%[
        0xfe0001ffff01020000,
        0x7ffffe400804200404227fc7cb00c00a010201fff900000000003ffffffffe00
      ],
    freelyPackedNat%[
        0xfe0001ffff01060000,
        0x7ffffe000800000000023fd7cf00c100124481fff800020000003ffffffffe00
      ],
    freelyPackedNat%[
        0xfe0001ffff010a0000,
        0x7ffffe000800000000023fc7cb20c400000001fff801000026433ffffffffe00
      ],
    freelyPackedNat%[
        0xfe0001ffff01120000,
        0x7ffffe000800000000023fc7cb00d000000001fff800000000003ffffffffe02
      ],
    freelyPackedNat%[
        0xfe0001ffff01220000,
        0x7ffffe020800000000023fc7cb00c000000001fff800000800003ffffffffe00
      ],
    freelyPackedNat%[
        0xfe0001ffff01420000,
        0x7ffffe000800000000023fc7cb02c200000001fff800800000003fffffffff00
      ],
    freelyPackedNat%[
        0xfe0001ffff02020000,
        0x7ffffe000000000000023fc7cb00e000000001fff800000000003ffffffffc10
      ],
    freelyPackedNat%[
        0xfe0001ffff02020000,
        0x7ffffe000000000000023fc7cb00e000000001fff800000000003ffffffffc90
      ]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 val
part 008 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ValPart008 : Array (ℕ) :=
  #[freelyPackedNat%[
      0xfe0001ffff02020000,
      0x7ffffe000000000000023fc7cb00e000000001fff800002000003ffffffffc10
    ],
    freelyPackedNat%[
        0xfe0001ffff02020000,
        0x7ffffe000000000000023fc7cb00e000000001fff800004000003ffffffffc10
      ],
    freelyPackedNat%[
        0xfe0001ffff02020000,
        0x7ffffe000000000000023fc7cb00e000000001fff800008000003ffffffffc10
      ],
    freelyPackedNat%[
        0xfe0001ffff02020000,
        0x7ffffe000000000000023fc7cb00e000000001fff800080000003ffffffffc30
      ],
    freelyPackedNat%[
        0xfe0001ffff02020000,
        0x7ffffe000000000000023fc7cb00e000000001fff800100000003ffffffffc50
      ],
    freelyPackedNat%[
        0xfe0001ffff02020000,
        0x7ffffe000000000000023fc7cb00e800000001fffa00000000003ffffffffc10
      ],
    freelyPackedNat%[
        0xfe0001ffff02020000,
        0x7ffffe000208081100923fc7cb08e000000001fff820010000003ffffffffc10
      ],
    freelyPackedNat%[
        0xfe0001ffff02020000,
        0x7ffffe000400000000023fc7cb05e000000001fff880400000003ffffffffc10
      ],
    freelyPackedNat%[
        0xfe0001ffff02020000,
        0x7ffffe002000000000023fc7cb00e000000001fff800000100003ffffffffc10
      ],
    freelyPackedNat%[
        0xfe0001ffff02020000,
        0x7ffffe004000000000023fc7cb00e000000001fff800000400003ffffffffc10
      ],
    freelyPackedNat%[
        0xfe0001ffff02020000,
        0x7ffffe0400800480a0023fc7cb80e000000001fff802000048a47ffffffffc10
      ],
    freelyPackedNat%[
        0xfe0001ffff02020000,
        0x7ffffe080100410010023fc7cb40e000000001fff80400009118bffffffffc10
      ],
    freelyPackedNat%[
        0xfe0001ffff02020000,
        0x7ffffe1000210200480a3fc7cb10e000000001fffc00040000003ffffffffc10
      ],
    freelyPackedNat%[
        0xfe0001ffff02020000,
        0x7ffffe200040002000023fcfcb00e031082055fff800000000003ffffffffc10
      ],
    freelyPackedNat%[
        0xfe0001ffff02020000,
        0x7ffffe400004200404227fc7cb00e00a010201fff900000000003ffffffffc10
      ],
    freelyPackedNat%[
        0xfe0001ffff02060000,
        0x7ffffe000000000000023fd7cf00e100124481fff800020000003ffffffffc10
      ],
    freelyPackedNat%[
        0xfe0001ffff020a0000,
        0x7ffffe000000000000023fc7cb20e400000001fff801000026433ffffffffc10
      ],
    freelyPackedNat%[
        0xfe0001ffff02120000,
        0x7ffffe000000000000023fc7cb00f000000001fff800000000003ffffffffc12
      ],
    freelyPackedNat%[
        0xfe0001ffff02220000,
        0x7ffffe020000000000023fc7cb00e000000001fff800000800003ffffffffc10
      ],
    freelyPackedNat%[
        0xfe0001ffff02420000,
        0x7ffffe000000000000023fc7cb02e200000001fff800800000003ffffffffd10
      ],
    freelyPackedNat%[
        0xfe0001ffff03020000,
        0x7ffffe000800000000023fc7cb00e000000001fff800000000003ffffffffe10
      ],
    freelyPackedNat%[
        0xfe0001ffff04020000,
        0x7ffffe008000000000023fe7db00c084c0110bfff800000000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff04020000,
        0x7ffffe008000000000023fe7db00c084c0110bfff800000000003ffffffffc80
      ],
    freelyPackedNat%[
        0xfe0001ffff04020000,
        0x7ffffe008000000000023fe7db00c084c0110bfff800002000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff04020000,
        0x7ffffe008000000000023fe7db00c084c0110bfff800004000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff04020000,
        0x7ffffe008000000000023fe7db00c084c0110bfff800008000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff04020000,
        0x7ffffe008000000000023fe7db00c084c0110bfff800080000003ffffffffc20
      ],
    freelyPackedNat%[
        0xfe0001ffff04020000,
        0x7ffffe008000000000023fe7db00c084c0110bfff800100000003ffffffffc40
      ],
    freelyPackedNat%[
        0xfe0001ffff04020000,
        0x7ffffe008000000000023fe7db00c884c0110bfffa00000000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff04020000,
        0x7ffffe008208081100923fe7db08c084c0110bfff820010000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff04020000,
        0x7ffffe008400000000023fe7db05c084c0110bfff880400000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff04020000,
        0x7ffffe00a000000000023fe7db00c084c0110bfff800000100003ffffffffc00
      ]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 val
part 009 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ValPart009 : Array (ℕ) :=
  #[freelyPackedNat%[
      0xfe0001ffff04020000,
      0x7ffffe00c000000000023fe7db00c084c0110bfff800000400003ffffffffc00
    ],
    freelyPackedNat%[
        0xfe0001ffff04020000,
        0x7ffffe0480800480a0023fe7db80c084c0110bfff802000048a47ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff04020000,
        0x7ffffe088100410010023fe7db40c084c0110bfff80400009118bffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff04020000,
        0x7ffffe1080210200480a3fe7db10c084c0110bfffc00040000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff04020000,
        0x7ffffe208040002000023fefdb00c0b5c8315ffff800000000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff04020000,
        0x7ffffe408004200404227fe7db00c08ec1130bfff900000000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff04060000,
        0x7ffffe008000000000023ff7df00c184d2558bfff800020000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff040a0000,
        0x7ffffe008000000000023fe7db20c484c0110bfff801000026433ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff04120000,
        0x7ffffe008000000000023fe7db00d084c0110bfff800000000003ffffffffc02
      ],
    freelyPackedNat%[
        0xfe0001ffff04220000,
        0x7ffffe028000000000023fe7db00c084c0110bfff800000800003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff04420000,
        0x7ffffe008000000000023fe7db02c284c0110bfff800800000003ffffffffd00
      ],
    freelyPackedNat%[
        0xfe0001ffff05020000,
        0x7ffffe008800000000023fe7db00c084c0110bfff800000000003ffffffffe00
      ],
    freelyPackedNat%[
        0xfe0001ffff06020000,
        0x7ffffe008000000000023fe7db00e084c0110bfff800000000003ffffffffc10
      ],
    freelyPackedNat%[
        0xfe0001ffff08020000,
        0x7ffffe010000000000023fc7cb00c000000001fff800000200003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff08020000,
        0x7ffffe010000000000023fc7cb00c000000001fff800000200003ffffffffc80
      ],
    freelyPackedNat%[
        0xfe0001ffff08020000,
        0x7ffffe010000000000023fc7cb00c000000001fff800002200003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff08020000,
        0x7ffffe010000000000023fc7cb00c000000001fff800004200003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff08020000,
        0x7ffffe010000000000023fc7cb00c000000001fff800008200003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff08020000,
        0x7ffffe010000000000023fc7cb00c000000001fff800080200003ffffffffc20
      ],
    freelyPackedNat%[
        0xfe0001ffff08020000,
        0x7ffffe010000000000023fc7cb00c000000001fff800100200003ffffffffc40
      ],
    freelyPackedNat%[
        0xfe0001ffff08020000,
        0x7ffffe010000000000023fc7cb00c800000001fffa00000200003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff08020000,
        0x7ffffe010208081100923fc7cb08c000000001fff820010200003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff08020000,
        0x7ffffe010400000000023fc7cb05c000000001fff880400200003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff08020000,
        0x7ffffe012000000000023fc7cb00c000000001fff800000300003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff08020000,
        0x7ffffe014000000000023fc7cb00c000000001fff800000600003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff08020000,
        0x7ffffe0500800480a0023fc7cb80c000000001fff802000248a47ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff08020000,
        0x7ffffe090100410010023fc7cb40c000000001fff80400029118bffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff08020000,
        0x7ffffe1100210200480a3fc7cb10c000000001fffc00040200003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff08020000,
        0x7ffffe210040002000023fcfcb00c031082055fff800000200003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff08020000,
        0x7ffffe410004200404227fc7cb00c00a010201fff900000200003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff08060000,
        0x7ffffe010000000000023fd7cf00c100124481fff800020200003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff080a0000,
        0x7ffffe010000000000023fc7cb20c400000001fff801000226433ffffffffc00
      ]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 val
part 010 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ValPart010 : Array (ℕ) :=
  #[freelyPackedNat%[
      0xfe0001ffff08120000,
      0x7ffffe010000000000023fc7cb00d000000001fff800000200003ffffffffc02
    ],
    freelyPackedNat%[
        0xfe0001ffff08220000,
        0x7ffffe030000000000023fc7cb00c000000001fff800000a00003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff08420000,
        0x7ffffe010000000000023fc7cb02c200000001fff800800200003ffffffffd00
      ],
    freelyPackedNat%[
        0xfe0001ffff09020000,
        0x7ffffe010800000000023fc7cb00c000000001fff800000200003ffffffffe00
      ],
    freelyPackedNat%[
        0xfe0001ffff0a020000,
        0x7ffffe010000000000023fc7cb00e000000001fff800000200003ffffffffc10
      ],
    freelyPackedNat%[
        0xfe0001ffff0c020000,
        0x7ffffe018000000000023fe7db00c084c0110bfff800000200003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff10020000,
        0x7ffffe800002100a0147bfc7cb00c000000001fff840200000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff10020000,
        0x7ffffe800002100a0147bfc7cb00c000000001fff840200000003ffffffffc80
      ],
    freelyPackedNat%[
        0xfe0001ffff10020000,
        0x7ffffe800002100a0147bfc7cb00c000000001fff840202000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff10020000,
        0x7ffffe800002100a0147bfc7cb00c000000001fff840204000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff10020000,
        0x7ffffe800002100a0147bfc7cb00c000000001fff840208000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff10020000,
        0x7ffffe800002100a0147bfc7cb00c000000001fff840280000003ffffffffc20
      ],
    freelyPackedNat%[
        0xfe0001ffff10020000,
        0x7ffffe800002100a0147bfc7cb00c000000001fff840300000003ffffffffc40
      ],
    freelyPackedNat%[
        0xfe0001ffff10020000,
        0x7ffffe800002100a0147bfc7cb00c800000001fffa40200000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff10020000,
        0x7ffffe80020a181b01d7bfc7cb08c000000001fff860210000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff10020000,
        0x7ffffe800402100a0147bfc7cb05c000000001fff8c0600000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff10020000,
        0x7ffffe802002100a0147bfc7cb00c000000001fff840200100003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff10020000,
        0x7ffffe804002100a0147bfc7cb00c000000001fff840200400003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff10020000,
        0x7ffffe840082148aa147bfc7cb80c000000001fff842200048a47ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff10020000,
        0x7ffffe880102510a1147bfc7cb40c000000001fff84420009118bffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff10020000,
        0x7ffffe900023120a494fbfc7cb10c000000001fffc40240000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff10020000,
        0x7ffffea00042102a0147bfcfcb00c031082055fff840200000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff10020000,
        0x7ffffec00006300e0567ffc7cb00c00a010201fff940200000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff10060000,
        0x7ffffe800002100a0147bfd7cf00c100124481fff840220000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff100a0000,
        0x7ffffe800002100a0147bfc7cb20c400000001fff841200026433ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff10120000,
        0x7ffffe800002100a0147bfc7cb00d000000001fff840200000003ffffffffc02
      ],
    freelyPackedNat%[
        0xfe0001ffff10220000,
        0x7ffffe820002100a0147bfc7cb00c000000001fff840200800003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff10420000,
        0x7ffffe800002100a0147bfc7cb02c200000001fff840a00000003ffffffffd00
      ],
    freelyPackedNat%[
        0xfe0001ffff11020000,
        0x7ffffe800802100a0147bfc7cb00c000000001fff840200000003ffffffffe00
      ],
    freelyPackedNat%[
        0xfe0001ffff12020000,
        0x7ffffe800002100a0147bfc7cb00e000000001fff840200000003ffffffffc10
      ],
    freelyPackedNat%[
        0xfe0001ffff14020000,
        0x7ffffe808002100a0147bfe7db00c084c0110bfff840200000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff18020000,
        0x7ffffe810002100a0147bfc7cb00c000000001fff840200200003ffffffffc00
      ]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 val
part 011 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ValPart011 : Array (ℕ) :=
  #[freelyPackedNat%[
      0xfe0001ffff20029230,
      0xfffffe000000000000023fc7cb00c000000001fff800000000003ffffffffc04
    ],
    freelyPackedNat%[
        0xfe0001ffff20029230,
        0xfffffe000000000000023fc7cb00c000000001fff800000000003ffffffffc84
      ],
    freelyPackedNat%[
        0xfe0001ffff20029230,
        0xfffffe000000000000023fc7cb00c000000001fff800002000003ffffffffc04
      ],
    freelyPackedNat%[
        0xfe0001ffff20029230,
        0xfffffe000000000000023fc7cb00c000000001fff800004000003ffffffffc04
      ],
    freelyPackedNat%[
        0xfe0001ffff20029230,
        0xfffffe000000000000023fc7cb00c000000001fff800008000003ffffffffc04
      ],
    freelyPackedNat%[
        0xfe0001ffff20029230,
        0xfffffe000000000000023fc7cb00c000000001fff800080000003ffffffffc24
      ],
    freelyPackedNat%[
        0xfe0001ffff20029230,
        0xfffffe000000000000023fc7cb00c000000001fff800100000003ffffffffc44
      ],
    freelyPackedNat%[
        0xfe0001ffff20029230,
        0xfffffe000000000000023fc7cb00c800000001fffa00000000003ffffffffc04
      ],
    freelyPackedNat%[
        0xfe0001ffff20029230,
        0xfffffe000208081100923fc7cb08c000000001fff820010000003ffffffffc04
      ],
    freelyPackedNat%[
        0xfe0001ffff20029230,
        0xfffffe000400000000023fc7cb05c000000001fff880400000003ffffffffc04
      ],
    freelyPackedNat%[
        0xfe0001ffff20029230,
        0xfffffe002000000000023fc7cb00c000000001fff800000100003ffffffffc04
      ],
    freelyPackedNat%[
        0xfe0001ffff20029230,
        0xfffffe004000000000023fc7cb00c000000001fff800000400003ffffffffc04
      ],
    freelyPackedNat%[
        0xfe0001ffff20029230,
        0xfffffe0400800480a0023fc7cb80c000000001fff802000048a47ffffffffc04
      ],
    freelyPackedNat%[
        0xfe0001ffff20029230,
        0xfffffe080100410010023fc7cb40c000000001fff80400009118bffffffffc04
      ],
    freelyPackedNat%[
        0xfe0001ffff20029230,
        0xfffffe1000210200480a3fc7cb10c000000001fffc00040000003ffffffffc04
      ],
    freelyPackedNat%[
        0xfe0001ffff20029230,
        0xfffffe200040002000023fcfcb00c031082055fff800000000003ffffffffc04
      ],
    freelyPackedNat%[
        0xfe0001ffff20029230,
        0xfffffe400004200404227fc7cb00c00a010201fff900000000003ffffffffc04
      ],
    freelyPackedNat%[
        0xfe0001ffff20069230,
        0xfffffe000000000000023fd7cf00c100124481fff800020000003ffffffffc04
      ],
    freelyPackedNat%[
        0xfe0001ffff200a9230,
        0xfffffe000000000000023fc7cb20c400000001fff801000026433ffffffffc04
      ],
    freelyPackedNat%[
        0xfe0001ffff20129230,
        0xfffffe000000000000023fc7cb00d000000001fff800000000003ffffffffc06
      ],
    freelyPackedNat%[
        0xfe0001ffff20229230,
        0xfffffe020000000000023fc7cb00c000000001fff800000800003ffffffffc04
      ],
    freelyPackedNat%[
        0xfe0001ffff20429230,
        0xfffffe000000000000023fc7cb02c200000001fff800800000003ffffffffd04
      ],
    freelyPackedNat%[
        0xfe0001ffff21029230,
        0xfffffe000800000000023fc7cb00c000000001fff800000000003ffffffffe04
      ],
    freelyPackedNat%[
        0xfe0001ffff22029230,
        0xfffffe000000000000023fc7cb00e000000001fff800000000003ffffffffc14
      ],
    freelyPackedNat%[
        0xfe0001ffff24029230,
        0xfffffe008000000000023fe7db00c084c0110bfff800000000003ffffffffc04
      ],
    freelyPackedNat%[
        0xfe0001ffff28029230,
        0xfffffe010000000000023fc7cb00c000000001fff800000200003ffffffffc04
      ],
    freelyPackedNat%[
        0xfe0001ffff30029230,
        0xfffffe800002100a0147bfc7cb00c000000001fff840200000003ffffffffc04
      ],
    freelyPackedNat%[
        0xfe0001ffff40026485,
        0x7ffffe000000000000023fc7cb00c000000001fff800000000003ffffffffc08
      ],
    freelyPackedNat%[
        0xfe0001ffff40026485,
        0x7ffffe000000000000023fc7cb00c000000001fff800000000003ffffffffc88
      ],
    freelyPackedNat%[
        0xfe0001ffff40026485,
        0x7ffffe000000000000023fc7cb00c000000001fff800002000003ffffffffc08
      ],
    freelyPackedNat%[
        0xfe0001ffff40026485,
        0x7ffffe000000000000023fc7cb00c000000001fff800004000003ffffffffc08
      ],
    freelyPackedNat%[
        0xfe0001ffff40026485,
        0x7ffffe000000000000023fc7cb00c000000001fff800008000003ffffffffc08
      ]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 val
part 012 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ValPart012 : Array (ℕ) :=
  #[freelyPackedNat%[
      0xfe0001ffff40026485,
      0x7ffffe000000000000023fc7cb00c000000001fff800080000003ffffffffc28
    ],
    freelyPackedNat%[
        0xfe0001ffff40026485,
        0x7ffffe000000000000023fc7cb00c000000001fff800100000003ffffffffc48
      ],
    freelyPackedNat%[
        0xfe0001ffff40026485,
        0x7ffffe000000000000023fc7cb00c800000001fffa00000000003ffffffffc08
      ],
    freelyPackedNat%[
        0xfe0001ffff40026485,
        0x7ffffe000208081100923fc7cb08c000000001fff820010000003ffffffffc08
      ],
    freelyPackedNat%[
        0xfe0001ffff40026485,
        0x7ffffe000400000000023fc7cb05c000000001fff880400000003ffffffffc08
      ],
    freelyPackedNat%[
        0xfe0001ffff40026485,
        0x7ffffe002000000000023fc7cb00c000000001fff800000100003ffffffffc08
      ],
    freelyPackedNat%[
        0xfe0001ffff40026485,
        0x7ffffe004000000000023fc7cb00c000000001fff800000400003ffffffffc08
      ],
    freelyPackedNat%[
        0xfe0001ffff40026485,
        0x7ffffe0400800480a0023fc7cb80c000000001fff802000048a47ffffffffc08
      ],
    freelyPackedNat%[
        0xfe0001ffff40026485,
        0x7ffffe080100410010023fc7cb40c000000001fff80400009118bffffffffc08
      ],
    freelyPackedNat%[
        0xfe0001ffff40026485,
        0x7ffffe1000210200480a3fc7cb10c000000001fffc00040000003ffffffffc08
      ],
    freelyPackedNat%[
        0xfe0001ffff40026485,
        0x7ffffe200040002000023fcfcb00c031082055fff800000000003ffffffffc08
      ],
    freelyPackedNat%[
        0xfe0001ffff40026485,
        0x7ffffe400004200404227fc7cb00c00a010201fff900000000003ffffffffc08
      ],
    freelyPackedNat%[
        0xfe0001ffff40066485,
        0x7ffffe000000000000023fd7cf00c100124481fff800020000003ffffffffc08
      ],
    freelyPackedNat%[
        0xfe0001ffff400a6485,
        0x7ffffe000000000000023fc7cb20c400000001fff801000026433ffffffffc08
      ],
    freelyPackedNat%[
        0xfe0001ffff40126485,
        0x7ffffe000000000000023fc7cb00d000000001fff800000000003ffffffffc0a
      ],
    freelyPackedNat%[
        0xfe0001ffff40226485,
        0x7ffffe020000000000023fc7cb00c000000001fff800000800003ffffffffc08
      ],
    freelyPackedNat%[
        0xfe0001ffff40426485,
        0x7ffffe000000000000023fc7cb02c200000001fff800800000003ffffffffd08
      ],
    freelyPackedNat%[
        0xfe0001ffff41026485,
        0x7ffffe000800000000023fc7cb00c000000001fff800000000003ffffffffe08
      ],
    freelyPackedNat%[
        0xfe0001ffff42026485,
        0x7ffffe000000000000023fc7cb00e000000001fff800000000003ffffffffc18
      ],
    freelyPackedNat%[
        0xfe0001ffff44026485,
        0x7ffffe008000000000023fe7db00c084c0110bfff800000000003ffffffffc08
      ],
    freelyPackedNat%[
        0xfe0001ffff48026485,
        0x7ffffe010000000000023fc7cb00c000000001fff800000200003ffffffffc08
      ],
    freelyPackedNat%[
        0xfe0001ffff50026485,
        0x7ffffe800002100a0147bfc7cb00c000000001fff840200000003ffffffffc08
      ],
    freelyPackedNat%[
        0xfe0001ffff6002f6b5,
        0xfffffe000000000000023fc7cb00c000000001fff800000000003ffffffffc0c
      ],
    freelyPackedNat%[
        0xfe0001ffff80820000,
        0x7ffffe000000000000023fc7cb00c000000001fff810000000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff80820000,
        0x7ffffe000000000000023fc7cb00c000000001fff810000000003ffffffffc80
      ],
    freelyPackedNat%[
        0xfe0001ffff80820000,
        0x7ffffe000000000000023fc7cb00c000000001fff810002000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff80820000,
        0x7ffffe000000000000023fc7cb00c000000001fff810004000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff80820000,
        0x7ffffe000000000000023fc7cb00c000000001fff810008000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff80820000,
        0x7ffffe000000000000023fc7cb00c000000001fff810080000003ffffffffc20
      ],
    freelyPackedNat%[
        0xfe0001ffff80820000,
        0x7ffffe000000000000023fc7cb00c000000001fff810100000003ffffffffc40
      ],
    freelyPackedNat%[
        0xfe0001ffff80820000,
        0x7ffffe000000000000023fc7cb00c800000001fffa10000000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff80820000,
        0x7ffffe000208081100923fc7cb08c000000001fff830010000003ffffffffc00
      ]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 val
part 013 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ValPart013 : Array (ℕ) :=
  #[freelyPackedNat%[
      0xfe0001ffff80820000,
      0x7ffffe000400000000023fc7cb05c000000001fff890400000003ffffffffc00
    ],
    freelyPackedNat%[
        0xfe0001ffff80820000,
        0x7ffffe002000000000023fc7cb00c000000001fff810000100003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff80820000,
        0x7ffffe004000000000023fc7cb00c000000001fff810000400003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff80820000,
        0x7ffffe0400800480a0023fc7cb80c000000001fff812000048a47ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff80820000,
        0x7ffffe080100410010023fc7cb40c000000001fff81400009118bffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff80820000,
        0x7ffffe1000210200480a3fc7cb10c000000001fffc10040000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff80820000,
        0x7ffffe200040002000023fcfcb00c031082055fff810000000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff80820000,
        0x7ffffe400004200404227fc7cb00c00a010201fff910000000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff80860000,
        0x7ffffe000000000000023fd7cf00c100124481fff810020000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff808a0000,
        0x7ffffe000000000000023fc7cb20c400000001fff811000026433ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff80920000,
        0x7ffffe000000000000023fc7cb00d000000001fff810000000003ffffffffc02
      ],
    freelyPackedNat%[
        0xfe0001ffff80a20000,
        0x7ffffe020000000000023fc7cb00c000000001fff810000800003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff80c20000,
        0x7ffffe000000000000023fc7cb02c200000001fff810800000003ffffffffd00
      ],
    freelyPackedNat%[
        0xfe0001ffff81820000,
        0x7ffffe000800000000023fc7cb00c000000001fff810000000003ffffffffe00
      ],
    freelyPackedNat%[
        0xfe0001ffff82820000,
        0x7ffffe000000000000023fc7cb00e000000001fff810000000003ffffffffc10
      ],
    freelyPackedNat%[
        0xfe0001ffff84820000,
        0x7ffffe008000000000023fe7db00c084c0110bfff810000000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff88820000,
        0x7ffffe010000000000023fc7cb00c000000001fff810000200003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff90820000,
        0x7ffffe800002100a0147bfc7cb00c000000001fff850200000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffffa0829230,
        0xfffffe000000000000023fc7cb00c000000001fff810000000003ffffffffc04
      ],
    freelyPackedNat%[
        0xfe0001ffffc0826485,
        0x7ffffe000000000000023fc7cb00c000000001fff810000000003ffffffffc08
      ],
    freelyPackedNat%[
        0xfe4891ffff0003094a,
        0x7ffffe000000000000023fc7cb00c000000001fff800000000003ffffffffc01
      ],
    freelyPackedNat%[
        0xfe4891ffff0003094a,
        0x7ffffe000000000000023fc7cb00c000000001fff800000000003ffffffffc81
      ],
    freelyPackedNat%[
        0xfe4891ffff0003094a,
        0x7ffffe000000000000023fc7cb00c000000001fff800002000003ffffffffc01
      ],
    freelyPackedNat%[
        0xfe4891ffff0003094a,
        0x7ffffe000000000000023fc7cb00c000000001fff800004000003ffffffffc01
      ],
    freelyPackedNat%[
        0xfe4891ffff0003094a,
        0x7ffffe000000000000023fc7cb00c000000001fff800008000003ffffffffc01
      ],
    freelyPackedNat%[
        0xfe4891ffff0003094a,
        0x7ffffe000000000000023fc7cb00c000000001fff800080000003ffffffffc21
      ],
    freelyPackedNat%[
        0xfe4891ffff0003094a,
        0x7ffffe000000000000023fc7cb00c000000001fff800100000003ffffffffc41
      ],
    freelyPackedNat%[
        0xfe4891ffff0003094a,
        0x7ffffe000000000000023fc7cb00c800000001fffa00000000003ffffffffc01
      ],
    freelyPackedNat%[
        0xfe4891ffff0003094a,
        0x7ffffe000208081100923fc7cb08c000000001fff820010000003ffffffffc01
      ],
    freelyPackedNat%[
        0xfe4891ffff0003094a,
        0x7ffffe000400000000023fc7cb05c000000001fff880400000003ffffffffc01
      ],
    freelyPackedNat%[
        0xfe4891ffff0003094a,
        0x7ffffe002000000000023fc7cb00c000000001fff800000100003ffffffffc01
      ],
    freelyPackedNat%[
        0xfe4891ffff0003094a,
        0x7ffffe004000000000023fc7cb00c000000001fff800000400003ffffffffc01
      ]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 val
part 014 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ValPart014 : Array (ℕ) :=
  #[freelyPackedNat%[
      0xfe4891ffff0003094a,
      0x7ffffe0400800480a0023fc7cb80c000000001fff802000048a47ffffffffc01
    ],
    freelyPackedNat%[
        0xfe4891ffff0003094a,
        0x7ffffe080100410010023fc7cb40c000000001fff80400009118bffffffffc01
      ],
    freelyPackedNat%[
        0xfe4891ffff0003094a,
        0x7ffffe1000210200480a3fc7cb10c000000001fffc00040000003ffffffffc01
      ],
    freelyPackedNat%[
        0xfe4891ffff0003094a,
        0x7ffffe200040002000023fcfcb00c031082055fff800000000003ffffffffc01
      ],
    freelyPackedNat%[
        0xfe4891ffff0003094a,
        0x7ffffe400004200404227fc7cb00c00a010201fff900000000003ffffffffc01
      ],
    freelyPackedNat%[
        0xfe4891ffff0007094a,
        0x7ffffe000000000000023fd7cf00c100124481fff800020000003ffffffffc01
      ],
    freelyPackedNat%[
        0xfe4891ffff000b094a,
        0x7ffffe000000000000023fc7cb20c400000001fff801000026433ffffffffc01
      ],
    freelyPackedNat%[
        0xfe4891ffff0013094a,
        0x7ffffe000000000000023fc7cb00d000000001fff800000000003ffffffffc03
      ],
    freelyPackedNat%[
        0xfe4891ffff0023094a,
        0x7ffffe020000000000023fc7cb00c000000001fff800000800003ffffffffc01
      ],
    freelyPackedNat%[
        0xfe4891ffff0043094a,
        0x7ffffe000000000000023fc7cb02c200000001fff800800000003ffffffffd01
      ],
    freelyPackedNat%[
        0xfe4891ffff0103094a,
        0x7ffffe000800000000023fc7cb00c000000001fff800000000003ffffffffe01
      ],
    freelyPackedNat%[
        0xfe4891ffff0203094a,
        0x7ffffe000000000000023fc7cb00e000000001fff800000000003ffffffffc11
      ],
    freelyPackedNat%[
        0xfe4891ffff0403094a,
        0x7ffffe008000000000023fe7db00c084c0110bfff800000000003ffffffffc01
      ],
    freelyPackedNat%[
        0xfe4891ffff0803094a,
        0x7ffffe010000000000023fc7cb00c000000001fff800000200003ffffffffc01
      ],
    freelyPackedNat%[
        0xfe4891ffff1003094a,
        0x7ffffe800002100a0147bfc7cb00c000000001fff840200000003ffffffffc01
      ],
    freelyPackedNat%[
        0xfe4891ffff20039b7a,
        0xfffffe000000000000023fc7cb00c000000001fff800000000003ffffffffc05
      ],
    freelyPackedNat%[
        0xfe4891ffff40036dcf,
        0x7ffffe000000000000023fc7cb00c000000001fff800000000003ffffffffc09
      ],
    freelyPackedNat%[
        0xfe4891ffff8083094a,
        0x7ffffe000000000000023fc7cb00c000000001fff810000000003ffffffffc01
      ],
    freelyPackedNat%[
        0xfea465ffff00020000,
        0x7ffffe001000000000023fc7cb00c000000001fff800001000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfea465ffff00020000,
        0x7ffffe001000000000023fc7cb00c000000001fff800001000003ffffffffc80
      ],
    freelyPackedNat%[
        0xfea465ffff00020000,
        0x7ffffe001000000000023fc7cb00c000000001fff800003000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfea465ffff00020000,
        0x7ffffe001000000000023fc7cb00c000000001fff800005000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfea465ffff00020000,
        0x7ffffe001000000000023fc7cb00c000000001fff800009000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfea465ffff00020000,
        0x7ffffe001000000000023fc7cb00c000000001fff800081000003ffffffffc20
      ],
    freelyPackedNat%[
        0xfea465ffff00020000,
        0x7ffffe001000000000023fc7cb00c000000001fff800101000003ffffffffc40
      ],
    freelyPackedNat%[
        0xfea465ffff00020000,
        0x7ffffe001000000000023fc7cb00c800000001fffa00001000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfea465ffff00020000,
        0x7ffffe001208081100923fc7cb08c000000001fff820011000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfea465ffff00020000,
        0x7ffffe001400000000023fc7cb05c000000001fff880401000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfea465ffff00020000,
        0x7ffffe003000000000023fc7cb00c000000001fff800001100003ffffffffc00
      ],
    freelyPackedNat%[
        0xfea465ffff00020000,
        0x7ffffe005000000000023fc7cb00c000000001fff800001400003ffffffffc00
      ],
    freelyPackedNat%[
        0xfea465ffff00020000,
        0x7ffffe0410800480a0023fc7cb80c000000001fff802001048a47ffffffffc00
      ],
    freelyPackedNat%[
        0xfea465ffff00020000,
        0x7ffffe081100410010023fc7cb40c000000001fff80400109118bffffffffc00
      ]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 val
part 015 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ValPart015 : Array (ℕ) :=
  #[freelyPackedNat%[
      0xfea465ffff00020000,
      0x7ffffe1010210200480a3fc7cb10c000000001fffc00041000003ffffffffc00
    ],
    freelyPackedNat%[
        0xfea465ffff00020000,
        0x7ffffe201040002000023fcfcb00c031082055fff800001000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfea465ffff00020000,
        0x7ffffe401004200404227fc7cb00c00a010201fff900001000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfea465ffff00060000,
        0x7ffffe001000000000023fd7cf00c100124481fff800021000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfea465ffff000a0000,
        0x7ffffe001000000000023fc7cb20c400000001fff801001026433ffffffffc00
      ],
    freelyPackedNat%[
        0xfea465ffff00120000,
        0x7ffffe001000000000023fc7cb00d000000001fff800001000003ffffffffc02
      ],
    freelyPackedNat%[
        0xfea465ffff00220000,
        0x7ffffe021000000000023fc7cb00c000000001fff800001800003ffffffffc00
      ],
    freelyPackedNat%[
        0xfea465ffff00420000,
        0x7ffffe001000000000023fc7cb02c200000001fff800801000003ffffffffd00
      ],
    freelyPackedNat%[
        0xfea465ffff01020000,
        0x7ffffe001800000000023fc7cb00c000000001fff800001000003ffffffffe00
      ],
    freelyPackedNat%[
        0xfea465ffff02020000,
        0x7ffffe001000000000023fc7cb00e000000001fff800001000003ffffffffc10
      ],
    freelyPackedNat%[
        0xfea465ffff04020000,
        0x7ffffe009000000000023fe7db00c084c0110bfff800001000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfea465ffff08020000,
        0x7ffffe011000000000023fc7cb00c000000001fff800001200003ffffffffc00
      ],
    freelyPackedNat%[
        0xfea465ffff10020000,
        0x7ffffe801002100a0147bfc7cb00c000000001fff840201000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfea465ffff20029230,
        0xfffffe001000000000023fc7cb00c000000001fff800001000003ffffffffc04
      ],
    freelyPackedNat%[
        0xfea465ffff40026485,
        0x7ffffe001000000000023fc7cb00c000000001fff800001000003ffffffffc08
      ],
    freelyPackedNat%[
        0xfea465ffff80820000,
        0x7ffffe001000000000023fc7cb00c000000001fff810001000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfeecf5ffff0003094a,
        0x7ffffe001000000000023fc7cb00c000000001fff800001000003ffffffffc01
      ],
    freelyPackedNat%[
        0xff130bffff00020000,
        0x7fffff000010804002023fc7eb00c040248821fff808000000003ffffffffc00
      ],
    freelyPackedNat%[
        0xff130bffff00020000,
        0x7fffff000010804002023fc7eb00c040248821fff808000000003ffffffffc80
      ],
    freelyPackedNat%[
        0xff130bffff00020000,
        0x7fffff000010804002023fc7eb00c040248821fff808002000003ffffffffc00
      ],
    freelyPackedNat%[
        0xff130bffff00020000,
        0x7fffff000010804002023fc7eb00c040248821fff808004000003ffffffffc00
      ],
    freelyPackedNat%[
        0xff130bffff00020000,
        0x7fffff000010804002023fc7eb00c040248821fff808008000003ffffffffc00
      ],
    freelyPackedNat%[
        0xff130bffff00020000,
        0x7fffff000010804002023fc7eb00c040248821fff808080000003ffffffffc20
      ],
    freelyPackedNat%[
        0xff130bffff00020000,
        0x7fffff000010804002023fc7eb00c040248821fff808100000003ffffffffc40
      ],
    freelyPackedNat%[
        0xff130bffff00020000,
        0x7fffff000010804002023fc7eb00c840248821fffa08000000003ffffffffc00
      ],
    freelyPackedNat%[
        0xff130bffff00020000,
        0x7fffff000218885102923fc7eb08c040248821fff828010000003ffffffffc00
      ],
    freelyPackedNat%[
        0xff130bffff00020000,
        0x7fffff000410804002023fc7eb05c040248821fff888400000003ffffffffc00
      ],
    freelyPackedNat%[
        0xff130bffff00020000,
        0x7fffff002010804002023fc7eb00c040248821fff808000100003ffffffffc00
      ],
    freelyPackedNat%[
        0xff130bffff00020000,
        0x7fffff004010804002023fc7eb00c040248821fff808000400003ffffffffc00
      ],
    freelyPackedNat%[
        0xff130bffff00020000,
        0x7fffff04009084c0a2023fc7eb80c040248821fff80a000048a47ffffffffc00
      ],
    freelyPackedNat%[
        0xff130bffff00020000,
        0x7fffff080110c14012023fc7eb40c040248821fff80c00009118bffffffffc00
      ],
    freelyPackedNat%[
        0xff130bffff00020000,
        0x7fffff10003182404a0a3fc7eb10c040248821fffc08040000003ffffffffc00
      ]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 val
part 016 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ValPart016 : Array (ℕ) :=
  #[freelyPackedNat%[
      0xff130bffff00020000,
      0x7fffff200050806002023fcfeb00c0712ca875fff808000000003ffffffffc00
    ],
    freelyPackedNat%[
        0xff130bffff00020000,
        0x7fffff400014a04406227fc7eb00c04a258a21fff908000000003ffffffffc00
      ],
    freelyPackedNat%[
        0xff130bffff00060000,
        0x7fffff000010804002023fd7ef00c14036cca1fff808020000003ffffffffc00
      ],
    freelyPackedNat%[
        0xff130bffff000a0000,
        0x7fffff000010804002023fc7eb20c440248821fff809000026433ffffffffc00
      ],
    freelyPackedNat%[
        0xff130bffff00120000,
        0x7fffff000010804002023fc7eb00d040248821fff808000000003ffffffffc02
      ],
    freelyPackedNat%[
        0xff130bffff00220000,
        0x7fffff020010804002023fc7eb00c040248821fff808000800003ffffffffc00
      ],
    freelyPackedNat%[
        0xff130bffff00420000,
        0x7fffff000010804002023fc7eb02c240248821fff808800000003ffffffffd00
      ],
    freelyPackedNat%[
        0xff130bffff01020000,
        0x7fffff000810804002023fc7eb00c040248821fff808000000003ffffffffe00
      ],
    freelyPackedNat%[
        0xff130bffff02020000,
        0x7fffff000010804002023fc7eb00e040248821fff808000000003ffffffffc10
      ],
    freelyPackedNat%[
        0xff130bffff04020000,
        0x7fffff008010804002023fe7fb00c0c4e4992bfff808000000003ffffffffc00
      ],
    freelyPackedNat%[
        0xff130bffff08020000,
        0x7fffff010010804002023fc7eb00c040248821fff808000200003ffffffffc00
      ],
    freelyPackedNat%[
        0xff130bffff10020000,
        0x7fffff800012904a0347bfc7eb00c040248821fff848200000003ffffffffc00
      ],
    freelyPackedNat%[
        0xff130bffff20029230,
        0xffffff000010804002023fc7eb00c040248821fff808000000003ffffffffc04
      ],
    freelyPackedNat%[
        0xff130bffff40026485,
        0x7fffff000010804002023fc7eb00c040248821fff808000000003ffffffffc08
      ],
    freelyPackedNat%[
        0xff130bffff80820000,
        0x7fffff000010804002023fc7eb00c040248821fff818000000003ffffffffc00
      ],
    freelyPackedNat%[
        0xff5b9bffff0003094a,
        0x7fffff000010804002023fc7eb00c040248821fff808000000003ffffffffc01
      ],
    freelyPackedNat%[
        0xffb76fffff00020000,
        0x7fffff001010804002023fc7eb00c040248821fff808001000003ffffffffc00
      ]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 val
genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31Val (i : Fin 529) : ℕ :=
  let block : Array (ℕ) :=
    if i.val < 256 then
      if i.val < 128 then
        if i.val < 64 then
          if i.val < 32 then candidate27KernelGrouped17794Genus1Q31ValPart000
          else candidate27KernelGrouped17794Genus1Q31ValPart001
        else
          if i.val < 96 then candidate27KernelGrouped17794Genus1Q31ValPart002
          else candidate27KernelGrouped17794Genus1Q31ValPart003
      else
        if i.val < 192 then
          if i.val < 160 then candidate27KernelGrouped17794Genus1Q31ValPart004
          else candidate27KernelGrouped17794Genus1Q31ValPart005
        else
          if i.val < 224 then candidate27KernelGrouped17794Genus1Q31ValPart006
          else candidate27KernelGrouped17794Genus1Q31ValPart007
    else
      if i.val < 384 then
        if i.val < 320 then
          if i.val < 288 then candidate27KernelGrouped17794Genus1Q31ValPart008
          else candidate27KernelGrouped17794Genus1Q31ValPart009
        else
          if i.val < 352 then candidate27KernelGrouped17794Genus1Q31ValPart010
          else candidate27KernelGrouped17794Genus1Q31ValPart011
      else
        if i.val < 448 then
          if i.val < 416 then candidate27KernelGrouped17794Genus1Q31ValPart012
          else candidate27KernelGrouped17794Genus1Q31ValPart013
        else
          if i.val < 480 then candidate27KernelGrouped17794Genus1Q31ValPart014
          else
            if i.val < 512 then candidate27KernelGrouped17794Genus1Q31ValPart015
            else candidate27KernelGrouped17794Genus1Q31ValPart016
  block.getD (i.val % 32) 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 active
part 000 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ActivePart000 : Array (List (Fin 33)) :=
  #[[], [7, 10], [10, 19], [7, 10, 19], [10, 20], [7, 10, 20], [10, 19, 20], [10, 21],
    [7, 10, 21], [10, 19, 21], [10, 20, 21], [5, 10], [5, 7, 10], [5, 10, 19],
    [5, 10, 20], [5, 10, 21], [6, 10], [6, 7, 10], [6, 10, 19], [6, 10, 20], [6, 10, 21],
    [5, 6, 10], [10, 30], [7, 10, 30], [10, 19, 30], [10, 20, 30], [10, 21, 30],
    [5, 10, 30], [6, 10, 30], [10, 22], [7, 10, 22], [10, 19, 22]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 active
part 001 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ActivePart001 : Array (List (Fin 33)) :=
  #[[10, 20, 22], [10, 21, 22], [5, 10, 22], [6, 10, 22], [10, 22, 30], [10, 26],
    [7, 10, 26], [10, 19, 26], [10, 20, 26], [10, 21, 26], [5, 10, 26], [6, 10, 26],
    [10, 26, 30], [10, 22, 26], [10, 14], [7, 10, 14], [10, 14, 19], [10, 14, 20],
    [10, 14, 21], [5, 10, 14], [6, 10, 14], [10, 14, 30], [10, 14, 22], [10, 14, 26],
    [10, 16], [7, 10, 16], [10, 16, 19], [10, 16, 20], [10, 16, 21], [5, 10, 16],
    [6, 10, 16], [10, 16, 30]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 active
part 002 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ActivePart002 : Array (List (Fin 33)) :=
  #[[10, 16, 22], [10, 16, 26], [10, 14, 16], [10, 11], [7, 10, 11], [10, 11, 19],
    [10, 11, 20], [10, 11, 21], [5, 10, 11], [6, 10, 11], [10, 11, 30], [10, 11, 22],
    [10, 11, 26], [10, 11, 14], [10, 11, 16], [10, 12], [7, 10, 12], [10, 12, 19],
    [10, 12, 20], [10, 12, 21], [5, 10, 12], [6, 10, 12], [10, 12, 30], [10, 12, 22],
    [10, 12, 26], [10, 12, 14], [10, 12, 16], [10, 11, 12], [10, 24], [7, 10, 24],
    [10, 19, 24], [10, 20, 24]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 active
part 003 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ActivePart003 : Array (List (Fin 33)) :=
  #[[10, 21, 24], [5, 10, 24], [6, 10, 24], [10, 24, 30], [10, 22, 24], [10, 24, 26],
    [10, 14, 24], [10, 16, 24], [10, 11, 24], [10, 12, 24], [10, 32], [7, 10, 32],
    [10, 19, 32], [10, 20, 32], [10, 21, 32], [5, 10, 32], [6, 10, 32], [10, 30, 32],
    [10, 22, 32], [10, 26, 32], [10, 14, 32], [10, 16, 32], [10, 11, 32], [10, 12, 32],
    [10, 24, 32], [10, 29], [7, 10, 29], [10, 19, 29], [10, 20, 29], [10, 21, 29],
    [5, 10, 29], [6, 10, 29]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 active
part 004 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ActivePart004 : Array (List (Fin 33)) :=
  #[[10, 29, 30], [10, 22, 29], [10, 26, 29], [10, 14, 29], [10, 16, 29], [10, 11, 29],
    [10, 12, 29], [10, 24, 29], [10, 29, 32], [10, 23], [7, 10, 23], [10, 19, 23],
    [10, 20, 23], [10, 21, 23], [5, 10, 23], [6, 10, 23], [10, 23, 30], [10, 22, 23],
    [10, 23, 26], [10, 14, 23], [10, 16, 23], [10, 11, 23], [10, 12, 23], [10, 23, 24],
    [10, 23, 32], [10, 23, 29], [10, 13], [7, 10, 13], [10, 13, 19], [10, 13, 20],
    [10, 13, 21], [5, 10, 13]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 active
part 005 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ActivePart005 : Array (List (Fin 33)) :=
  #[[6, 10, 13], [10, 13, 30], [10, 13, 22], [10, 13, 26], [10, 13, 14], [10, 13, 16],
    [10, 11, 13], [10, 12, 13], [10, 13, 24], [10, 13, 32], [10, 13, 29], [10, 13, 23],
    [1, 10], [1, 7, 10], [1, 10, 19], [1, 10, 20], [1, 10, 21], [1, 5, 10], [1, 6, 10],
    [1, 10, 30], [1, 10, 22], [1, 10, 26], [1, 10, 14], [1, 10, 16], [1, 10, 11],
    [1, 10, 12], [1, 10, 24], [1, 10, 32], [1, 10, 29], [1, 10, 23], [1, 10, 13],
    [10, 17]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 active
part 006 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ActivePart006 : Array (List (Fin 33)) :=
  #[[7, 10, 17], [10, 17, 19], [10, 17, 20], [10, 17, 21], [5, 10, 17], [6, 10, 17],
    [10, 17, 30], [10, 17, 22], [10, 17, 26], [10, 14, 17], [10, 16, 17], [10, 11, 17],
    [10, 12, 17], [10, 17, 24], [10, 17, 32], [10, 17, 29], [10, 17, 23], [10, 13, 17],
    [1, 10, 17], [8, 10], [7, 8, 10], [8, 10, 19], [8, 10, 20], [8, 10, 21], [5, 8, 10],
    [6, 8, 10], [8, 10, 30], [8, 10, 22], [8, 10, 26], [8, 10, 14], [8, 10, 16],
    [8, 10, 11]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 active
part 007 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ActivePart007 : Array (List (Fin 33)) :=
  #[[8, 10, 12], [8, 10, 24], [8, 10, 32], [8, 10, 29], [8, 10, 23], [8, 10, 13],
    [1, 8, 10], [8, 10, 17], [9, 10], [7, 9, 10], [9, 10, 19], [9, 10, 20], [9, 10, 21],
    [5, 9, 10], [6, 9, 10], [9, 10, 30], [9, 10, 22], [9, 10, 26], [9, 10, 14],
    [9, 10, 16], [9, 10, 11], [9, 10, 12], [9, 10, 24], [9, 10, 32], [9, 10, 29],
    [9, 10, 23], [9, 10, 13], [1, 9, 10], [9, 10, 17], [8, 9, 10], [4, 10], [4, 7, 10]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 active
part 008 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ActivePart008 : Array (List (Fin 33)) :=
  #[[4, 10, 19], [4, 10, 20], [4, 10, 21], [4, 5, 10], [4, 6, 10], [4, 10, 30],
    [4, 10, 22], [4, 10, 26], [4, 10, 14], [4, 10, 16], [4, 10, 11], [4, 10, 12],
    [4, 10, 24], [4, 10, 32], [4, 10, 29], [4, 10, 23], [4, 10, 13], [1, 4, 10],
    [4, 10, 17], [4, 8, 10], [4, 9, 10], [10, 31], [7, 10, 31], [10, 19, 31],
    [10, 20, 31], [10, 21, 31], [5, 10, 31], [6, 10, 31], [10, 30, 31], [10, 22, 31],
    [10, 26, 31], [10, 14, 31]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 active
part 009 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ActivePart009 : Array (List (Fin 33)) :=
  #[[10, 16, 31], [10, 11, 31], [10, 12, 31], [10, 24, 31], [10, 31, 32], [10, 29, 31],
    [10, 23, 31], [10, 13, 31], [1, 10, 31], [10, 17, 31], [8, 10, 31], [9, 10, 31],
    [4, 10, 31], [10, 15], [7, 10, 15], [10, 15, 19], [10, 15, 20], [10, 15, 21],
    [5, 10, 15], [6, 10, 15], [10, 15, 30], [10, 15, 22], [10, 15, 26], [10, 14, 15],
    [10, 15, 16], [10, 11, 15], [10, 12, 15], [10, 15, 24], [10, 15, 32], [10, 15, 29],
    [10, 15, 23], [10, 13, 15]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 active
part 010 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ActivePart010 : Array (List (Fin 33)) :=
  #[[1, 10, 15], [10, 15, 17], [8, 10, 15], [9, 10, 15], [4, 10, 15], [10, 15, 31],
    [10, 25], [7, 10, 25], [10, 19, 25], [10, 20, 25], [10, 21, 25], [5, 10, 25],
    [6, 10, 25], [10, 25, 30], [10, 22, 25], [10, 25, 26], [10, 14, 25], [10, 16, 25],
    [10, 11, 25], [10, 12, 25], [10, 24, 25], [10, 25, 32], [10, 25, 29], [10, 23, 25],
    [10, 13, 25], [1, 10, 25], [10, 17, 25], [8, 10, 25], [9, 10, 25], [4, 10, 25],
    [10, 25, 31], [10, 15, 25]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 active
part 011 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ActivePart011 : Array (List (Fin 33)) :=
  #[[2, 10], [2, 7, 10], [2, 10, 19], [2, 10, 20], [2, 10, 21], [2, 5, 10], [2, 6, 10],
    [2, 10, 30], [2, 10, 22], [2, 10, 26], [2, 10, 14], [2, 10, 16], [2, 10, 11],
    [2, 10, 12], [2, 10, 24], [2, 10, 32], [2, 10, 29], [2, 10, 23], [2, 10, 13],
    [1, 2, 10], [2, 10, 17], [2, 8, 10], [2, 9, 10], [2, 4, 10], [2, 10, 31], [2, 10, 15],
    [2, 10, 25], [3, 10], [3, 7, 10], [3, 10, 19], [3, 10, 20], [3, 10, 21]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 active
part 012 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ActivePart012 : Array (List (Fin 33)) :=
  #[[3, 5, 10], [3, 6, 10], [3, 10, 30], [3, 10, 22], [3, 10, 26], [3, 10, 14],
    [3, 10, 16], [3, 10, 11], [3, 10, 12], [3, 10, 24], [3, 10, 32], [3, 10, 29],
    [3, 10, 23], [3, 10, 13], [1, 3, 10], [3, 10, 17], [3, 8, 10], [3, 9, 10], [3, 4, 10],
    [3, 10, 31], [3, 10, 15], [3, 10, 25], [2, 3, 10], [10, 28], [7, 10, 28],
    [10, 19, 28], [10, 20, 28], [10, 21, 28], [5, 10, 28], [6, 10, 28], [10, 28, 30],
    [10, 22, 28]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 active
part 013 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ActivePart013 : Array (List (Fin 33)) :=
  #[[10, 26, 28], [10, 14, 28], [10, 16, 28], [10, 11, 28], [10, 12, 28], [10, 24, 28],
    [10, 28, 32], [10, 28, 29], [10, 23, 28], [10, 13, 28], [1, 10, 28], [10, 17, 28],
    [8, 10, 28], [9, 10, 28], [4, 10, 28], [10, 28, 31], [10, 15, 28], [10, 25, 28],
    [2, 10, 28], [3, 10, 28], [0, 10], [0, 7, 10], [0, 10, 19], [0, 10, 20], [0, 10, 21],
    [0, 5, 10], [0, 6, 10], [0, 10, 30], [0, 10, 22], [0, 10, 26], [0, 10, 14],
    [0, 10, 16]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 active
part 014 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ActivePart014 : Array (List (Fin 33)) :=
  #[[0, 10, 11], [0, 10, 12], [0, 10, 24], [0, 10, 32], [0, 10, 29], [0, 10, 23],
    [0, 10, 13], [0, 1, 10], [0, 10, 17], [0, 8, 10], [0, 9, 10], [0, 4, 10], [0, 10, 31],
    [0, 10, 15], [0, 10, 25], [0, 2, 10], [0, 3, 10], [0, 10, 28], [10, 18], [7, 10, 18],
    [10, 18, 19], [10, 18, 20], [10, 18, 21], [5, 10, 18], [6, 10, 18], [10, 18, 30],
    [10, 18, 22], [10, 18, 26], [10, 14, 18], [10, 16, 18], [10, 11, 18], [10, 12, 18]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 active
part 015 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ActivePart015 : Array (List (Fin 33)) :=
  #[[10, 18, 24], [10, 18, 32], [10, 18, 29], [10, 18, 23], [10, 13, 18], [1, 10, 18],
    [10, 17, 18], [8, 10, 18], [9, 10, 18], [4, 10, 18], [10, 18, 31], [10, 15, 18],
    [10, 18, 25], [2, 10, 18], [3, 10, 18], [10, 18, 28], [0, 10, 18], [10, 27],
    [7, 10, 27], [10, 19, 27], [10, 20, 27], [10, 21, 27], [5, 10, 27], [6, 10, 27],
    [10, 27, 30], [10, 22, 27], [10, 26, 27], [10, 14, 27], [10, 16, 27], [10, 11, 27],
    [10, 12, 27], [10, 24, 27]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 active
part 016 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31ActivePart016 : Array (List (Fin 33)) :=
  #[[10, 27, 32], [10, 27, 29], [10, 23, 27], [10, 13, 27], [1, 10, 27], [10, 17, 27],
    [8, 10, 27], [9, 10, 27], [4, 10, 27], [10, 27, 31], [10, 15, 27], [10, 25, 27],
    [2, 10, 27], [3, 10, 27], [10, 27, 28], [0, 10, 27], [10, 18, 27]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 active
genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31Active (i : Fin 529) : List (Fin 33) :=
  let block : Array (List (Fin 33)) :=
    if i.val < 256 then
      if i.val < 128 then
        if i.val < 64 then
          if i.val < 32 then candidate27KernelGrouped17794Genus1Q31ActivePart000
          else candidate27KernelGrouped17794Genus1Q31ActivePart001
        else
          if i.val < 96 then candidate27KernelGrouped17794Genus1Q31ActivePart002
          else candidate27KernelGrouped17794Genus1Q31ActivePart003
      else
        if i.val < 192 then
          if i.val < 160 then candidate27KernelGrouped17794Genus1Q31ActivePart004
          else candidate27KernelGrouped17794Genus1Q31ActivePart005
        else
          if i.val < 224 then candidate27KernelGrouped17794Genus1Q31ActivePart006
          else candidate27KernelGrouped17794Genus1Q31ActivePart007
    else
      if i.val < 384 then
        if i.val < 320 then
          if i.val < 288 then candidate27KernelGrouped17794Genus1Q31ActivePart008
          else candidate27KernelGrouped17794Genus1Q31ActivePart009
        else
          if i.val < 352 then candidate27KernelGrouped17794Genus1Q31ActivePart010
          else candidate27KernelGrouped17794Genus1Q31ActivePart011
      else
        if i.val < 448 then
          if i.val < 416 then candidate27KernelGrouped17794Genus1Q31ActivePart012
          else candidate27KernelGrouped17794Genus1Q31ActivePart013
        else
          if i.val < 480 then candidate27KernelGrouped17794Genus1Q31ActivePart014
          else
            if i.val < 512 then candidate27KernelGrouped17794Genus1Q31ActivePart015
            else candidate27KernelGrouped17794Genus1Q31ActivePart016
  block.getD (i.val % 32) []

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31
coverage check genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31CoverageCheck (i : Fin 529) : Bool :=
  (candidate27KernelGrouped17794Genus1Q31Val i &&&
      groupedKernelUnion candidate27KernelGrouped17794Genus1Q31Cols
        (candidate27KernelGrouped17794Genus1Q31Active i)) ==
    candidate27KernelGrouped17794Genus1Q31Val i
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile0 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 0 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile1 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 16 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile2 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 32 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile3 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 48 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile4 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 64 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile5 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 80 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile6 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 96 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile7 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 112 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile8 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 128 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile9 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 144 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile10 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 160 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile11 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 176 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile12 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 192 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile13 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 208 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile14 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 224 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile15 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 240 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile16 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 256 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile17 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 272 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile18 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 288 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile19 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 304 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile20 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 320 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile21 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 336 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile22 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 352 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile23 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 368 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile24 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 384 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile25 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 400 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile26 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 416 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile27 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 432 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile28 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 448 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile29 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 464 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile30 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 480 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile31 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 496 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile32 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 512 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1Q31CoverageTile33 :
    finiteBoolTile candidate27KernelGrouped17794Genus1Q31CoverageCheck 4 528 = true := by
  decide +kernel
theorem candidate27KernelGrouped17794Genus1Q31CoverageAll (i : Fin 529) :
    candidate27KernelGrouped17794Genus1Q31CoverageCheck i = true :=
  by
  apply
    forall_fin_of_bool_tiles (p := candidate27KernelGrouped17794Genus1Q31CoverageCheck)
      (depth := 4) (count := 34) (by decide)
  intro t
  fin_cases t
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile0
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile1
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile2
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile3
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile4
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile5
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile6
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile7
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile8
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile9
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile10
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile11
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile12
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile13
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile14
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile15
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile16
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile17
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile18
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile19
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile20
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile21
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile22
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile23
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile24
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile25
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile26
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile27
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile28
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile29
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile30
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile31
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile32
  · exact candidate27KernelGrouped17794Genus1Q31CoverageTile33

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 m
genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31M :
    GroupedKernelMasks candidate27KernelGrouped17794Genus1Q31K 529
    where
  mask := candidate27KernelGrouped17794Genus1Q31Val
  active := candidate27KernelGrouped17794Genus1Q31Active
  covered i := beq_iff_eq.mp (candidate27KernelGrouped17794Genus1Q31CoverageAll i)

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 words
genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31Words (j : ℕ) : ℕ :=
  (#[freelyPackedNat%[0x6b80019c00000c87,
            0x8c00001130013a0615c484005a0001f40000000000001b400604002b5a17d9c6],
          freelyPackedNat%[0xf51,
            0xb2016f8000000054579000950011a36c00001d5000c30000018817000b50018d],
          freelyPackedNat%[0x1d48d00000671ee0,
            0x0000000005d14d000000020a700000c478474001040043c00044e33b0002e49c],
          freelyPackedNat%[0x71c00001ed000d30,
            0x01b20000065400170000002843939000007a00008a09704030700032400000be],
          freelyPackedNat%[0x5a4d2000e8000870,
            0x003241d4b678943ac003898f0000016d2f00000000000780046c000000000203],
          freelyPackedNat%[0x4a80079400000520,
            0x000082db70000014d99000000002e001de63138000d40008008c6f0012300110],
          freelyPackedNat%[0x34001f128001503,
            0x41480007100000000001f800839b80000032c001754400184040f207571000a5],
          freelyPackedNat%[0x7e5f00018a564004,
            0xb0630000037800000000010c0000076dad000441b8007e1cd598000000060ca7],
          freelyPackedNat%[0x180003c14f000b10,
            0x000083400000f1000000000024c00000d80e40068d70000cc04931000000009d],
          freelyPackedNat%[0x7880055c000d8d72,
            0xcc000e0007300033c0000000001e100050588000004a001a80d0003592d4249a],
          freelyPackedNat%[0x15f00000000001,
            0x5cae0000003c00001225f4000020c6d400000003f8001205f3b800680003393f],
          freelyPackedNat%[0x54df374541001050,
            0x00002d0f85b800260005dcdd7a8c03d9860008206400001fd6e80000000001a9],
          freelyPackedNat%[0xfd00066001b01,
            0xcd6b002046f00000000094000200000118000890000064074124000003d001e4],
          freelyPackedNat%[0x6000059c000,
            0x013e6ac00398000802f001d303800000000001a4a40000000154450019226558],
          freelyPackedNat%[0x16f00000000000,
            0x018b00130001aa3fddf07c00000007f1c41dd00000000012b050001a0007b0a3],
          freelyPackedNat%[0x7edbb408000,
            0xec543a8000012e638cd69800000f90000036861000000dc007ddc8481520009e],
          freelyPackedNat%[0x3f04f45c8c000003,
            0x8400000297c9b477140000002102d0000000000000000000023c00559e75b127],
          freelyPackedNat%[0x118000b000001250,
            0x00000006b00000238002c142000006cc240000000000000000557a43400000a6],
          freelyPackedNat%[0x4d00000000ca0,
            0x000045800001e900000000fb001340020572d9f001855d8005305a75000000a8],
          freelyPackedNat%[0x18237e0870c000,
            0x00e9000000011f000002183a2e9650013601d6d22c726955b1fdfa740040009f],
          freelyPackedNat%[0x8502c005,
            0xf0002585e79a066f4005e000058bb0000000000000005682104def00000000ab],
          freelyPackedNat%[0xd5971a409138260,
            0x00000000000196000000000000126445f4725464dd49000000f9060000066cfa],
          freelyPackedNat%[0x660430,
            0x0000591d742000220003ccc65f800000ac57800000ed4f40076000000c7000a9],
          freelyPackedNat%[0x8144801809cf3,
            0xd1ac00000000000000a0000000000001542d98809d15000004cc977f9b6370a2],
          freelyPackedNat%[0x58440000000,
            0x007674800668007fdc506c5835400528002fcbc00000001dd1c0004c800000a1],
          freelyPackedNat%[0x6500c00000000640,
            0x00c2130591ec00001a2000000015d00000801ca2f5d6000d9411930000050ca4],
          freelyPackedNat%[0x2291e4f0e00197b0,
            0x01da0010a00000000ef000006c4000003300000000b7000c5000000000047172],
          freelyPackedNat%[0x1010f000516076,
            0xe4000009161c0039c000015500000001a700000780005cc2b00000581f5708aa],
          888839144674930890772765609733168772449480978584841682057171366477066682810523,
          543513005364690964320843069113145666792433156151834800344763443867292881,
          freelyPackedNat%[0x4d5af0017f000008,
            0x3ce4108000006a001d900000310001e40000114194510000058c0051ca02e0e5],
          1024] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 at
genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31At (n : ℕ) : Fin 529 :=
  ⟨(((candidate27KernelGrouped17794Genus1Q31Words (n / 32)) >>> (10 * (n % 32))) % 1024) %
      529,
    Nat.mod_lt _ (by decide)⟩

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31 id
genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31Id : SplitPrimeChart 31 → Fin 529
  | .inl (a, b) => candidate27KernelGrouped17794Genus1Q31At (31 * a.val + b.val)
  | .inr (.inl z) => candidate27KernelGrouped17794Genus1Q31At (961 + z.val)
  | .inr (.inr b) => candidate27KernelGrouped17794Genus1Q31At (if b then 992 else 993)

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31
position part 0 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31PositionPart0 : Array ℕ :=
  #[0, 0, 1, 0, 2, 1, 2, 3, 3, 4, 5, 4, 6, 7, 8, 9, 5, 10, 11, 12, 13, 26, 6, 14, 15, 16,
    17, 27, 28, 20, 163, 164, 165, 166, 197, 198, 199, 15, 90, 91, 92, 93, 113, 114, 115,
    297, 7, 18, 19, 20, 21, 29, 30, 31, 200, 116, 8, 22, 23, 24, 25, 32, 33, 34]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31
position part 1 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31PositionPart1 : Array ℕ :=
  #[201, 117, 35, 30, 298, 299, 300, 301, 337, 338, 339, 458, 387, 340, 341, 28, 268, 269,
    270, 271, 302, 303, 304, 447, 371, 305, 306, 480, 21, 167, 168, 169, 170, 202, 203,
    204, 392, 307, 205, 206, 459, 448, 25, 221, 222, 223, 224, 272, 273, 274, 426, 359,
    275, 276, 476, 469, 427, 26, 225, 226, 227, 228, 277, 278]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31
position part 2 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31PositionPart2 : Array ℕ :=
  #[279, 428, 360, 280, 281, 477, 470, 429, 460, 22, 171, 172, 173, 174, 207, 208, 209,
    393, 308, 210, 211, 461, 449, 394, 430, 431, 23, 175, 176, 177, 178, 212, 213, 214,
    395, 309, 215, 216, 462, 450, 396, 432, 433, 397, 9, 36, 37, 38, 39, 60, 61, 62, 229,
    123, 63, 64, 361, 342, 230, 310, 311, 231, 232, 10]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31
position part 3 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31PositionPart3 : Array ℕ :=
  #[40, 41, 42, 43, 65, 66, 67, 233, 124, 68, 69, 362, 343, 234, 312, 313, 235, 236, 94,
    16, 95, 96, 97, 98, 118, 119, 120, 314, 147, 121, 122, 388, 372, 315, 363, 364, 316,
    317, 125, 126, 11, 44, 45, 46, 47, 70, 71, 72, 237, 127, 73, 74, 365, 344, 238, 318,
    319, 239, 240, 99, 100, 128, 12, 48]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31
position part 4 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31PositionPart4 : Array ℕ :=
  #[49, 50, 51, 75, 76, 77, 241, 129, 78, 79, 366, 345, 242, 320, 321, 243, 244, 101, 102,
    130, 103, 27, 245, 246, 247, 248, 282, 283, 284, 434, 367, 285, 286, 478, 471, 435,
    463, 464, 436, 437, 322, 323, 368, 324, 325, 13, 52, 53, 54, 55, 80, 81, 82, 249, 131,
    83, 84, 369, 346, 250, 326, 327, 251, 252]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31
position part 5 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31PositionPart5 : Array ℕ :=
  #[104, 105, 132, 106, 107, 328, 29, 287, 288, 289, 290, 329, 330, 331, 451, 373, 332,
    333, 481, 479, 452, 472, 473, 453, 454, 347, 348, 374, 349, 350, 474, 351, 17, 135,
    136, 137, 138, 148, 149, 150, 375, 253, 151, 152, 438, 411, 376, 398, 399, 377, 378,
    179, 180, 254, 181, 182, 400, 183, 412, 18, 139, 140, 141, 142]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31
position part 6 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31PositionPart6 : Array ℕ :=
  #[153, 154, 155, 379, 255, 156, 157, 439, 413, 380, 401, 402, 381, 382, 184, 185, 256,
    186, 187, 403, 188, 414, 352, 14, 56, 57, 58, 59, 85, 86, 87, 257, 133, 88, 89, 370,
    353, 258, 334, 335, 259, 260, 108, 109, 134, 110, 111, 336, 112, 354, 189, 190, 24,
    217, 218, 219, 220, 261, 262, 263, 415, 355, 264, 265]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31
position part 7 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31PositionPart7 : Array ℕ :=
  #[475, 465, 416, 455, 456, 417, 418, 291, 292, 356, 293, 294, 457, 295, 466, 389, 390,
    296, 19, 143, 144, 145, 146, 158, 159, 160, 383, 266, 161, 162, 440, 419, 384, 404,
    405, 385, 386, 191, 192, 267, 193, 194, 406, 195, 420, 357, 358, 196, 391, 31, 407,
    408, 409, 410, 421, 422, 423, 485, 467, 424, 425, 495, 493, 486]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31
position part 8 genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31PositionPart8 : Array ℕ :=
  #[490, 491, 487, 488, 441, 442, 468, 443, 444, 492, 445, 494, 482, 483, 446, 489, 484]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 q 31
position genus certificate.
-/
def candidate27KernelGrouped17794Genus1Q31Position (j : ℕ) : ℕ :=
  let part :=
    match j / 64 with
    | 0 => candidate27KernelGrouped17794Genus1Q31PositionPart0
    | 1 => candidate27KernelGrouped17794Genus1Q31PositionPart1
    | 2 => candidate27KernelGrouped17794Genus1Q31PositionPart2
    | 3 => candidate27KernelGrouped17794Genus1Q31PositionPart3
    | 4 => candidate27KernelGrouped17794Genus1Q31PositionPart4
    | 5 => candidate27KernelGrouped17794Genus1Q31PositionPart5
    | 6 => candidate27KernelGrouped17794Genus1Q31PositionPart6
    | 7 => candidate27KernelGrouped17794Genus1Q31PositionPart7
    | 8 => candidate27KernelGrouped17794Genus1Q31PositionPart8
    | _ => #[]
  part.getD (j % 64) 0

end Freely290
