/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27KernelGrouped20254Genus1Classes
public import LeanPool.Freely290.Candidate27KernelGrouped20254Genus1FrameData
public import LeanPool.Freely290.GroupedFrameKernels
public import LeanPool.Freely290.CompactGroupedCosetTransfer
public import LeanPool.Freely290.GroupedResidueOrbits026
public import LeanPool.Freely290.TiledFiniteBool
public import LeanPool.Freely290.GroupedKernelLabelPlanes
public import LeanPool.Freely290.TiledFiniteBool

/-! # Candidate 27 kernel grouped 20254 genus 1 q26 data

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 n
genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26N (i : Fin 40) : Fin 3 → ℤ :=
  (#[![13, 13, 0], ![0, 1, 14], ![13, 0, 0], ![14, 15, 6], ![14, 5, 8], ![14, 13, 2],
          ![14, 13, 6], ![14, 20, 8], ![14, 7, 12], ![14, 25, 24], ![14, 8, 16],
          ![14, 15, 24], ![14, 21, 2], ![14, 25, 12], ![0, 13, 0], ![0, 1, 10],
          ![14, 5, 16], ![0, 14, 10], ![14, 20, 12], ![13, 14, 14], ![13, 14, 10],
          ![1, 2, 6], ![1, 2, 24], ![1, 8, 2], ![14, 18, 8], ![1, 12, 12], ![1, 0, 6],
          ![0, 14, 14], ![1, 12, 24], ![1, 18, 16], ![1, 0, 2], ![14, 2, 6], ![14, 0, 2],
          ![0, 0, 0], ![14, 12, 24], ![14, 12, 12], ![14, 18, 16], ![14, 2, 24],
          ![14, 0, 6], ![14, 8, 2]] :
        Array (Fin 3 → ℤ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 w
genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26W (i : Fin 450) : Fin 3 → ℤ :=
  (#[![0, 13, 13], ![14, 23, 14], ![0, 13, 13], ![14, 21, 8], ![14, 9, 8], ![6, 1, 23],
          ![11, 21, 25], ![24, 8, 12], ![2, 7, 2], ![11, 3, 1], ![24, 16, 14],
          ![14, 1, 9], ![12, 5, 18], ![6, 9, 7], ![0, 13, 0], ![4, 25, 25], ![13, 13, 13],
          ![12, 17, 6], ![0, 13, 0], ![22, 1, 1], ![0, 13, 0], ![0, 13, 0], ![0, 13, 0],
          ![13, 13, 13], ![0, 13, 0], ![12, 17, 6], ![0, 13, 0], ![0, 13, 0], ![2, 7, 5],
          ![0, 13, 0], ![24, 11, 21], ![0, 13, 13], ![0, 13, 13], ![0, 13, 13],
          ![0, 13, 13], ![0, 13, 13], ![21, 1, 9], ![23, 11, 21], ![0, 13, 13],
          ![1, 9, 7], ![16, 15, 18], ![0, 13, 0], ![0, 13, 13], ![0, 13, 0], ![15, 3, 11],
          ![0, 13, 0], ![22, 20, 4], ![16, 17, 14], ![22, 21, 15], ![0, 13, 13],
          ![0, 13, 13], ![1, 11, 19], ![13, 13, 13], ![25, 17, 19], ![4, 5, 24],
          ![0, 13, 0], ![13, 13, 13], ![6, 14, 10], ![12, 3, 4], ![22, 9, 16],
          ![18, 25, 15], ![1, 5, 3], ![14, 3, 3], ![13, 13, 13], ![0, 13, 0],
          ![13, 13, 13], ![25, 21, 23], ![24, 21, 12], ![13, 13, 13], ![10, 15, 2],
          ![13, 13, 13], ![6, 9, 22], ![0, 13, 0], ![18, 11, 5], ![18, 11, 5],
          ![21, 1, 11], ![11, 21, 23], ![13, 13, 13], ![13, 13, 13], ![18, 19, 9],
          ![20, 17, 6], ![3, 17, 1], ![10, 15, 2], ![13, 13, 13], ![10, 11, 8],
          ![12, 3, 17], ![1, 5, 19], ![11, 21, 23], ![22, 19, 14], ![20, 5, 7],
          ![18, 19, 9], ![14, 8, 8], ![18, 1, 1], ![0, 13, 13], ![8, 25, 5],
          ![12, 16, 12], ![21, 15, 7], ![0, 13, 0], ![9, 9, 3], ![0, 13, 0], ![25, 3, 25],
          ![9, 25, 9], ![0, 13, 0], ![16, 1, 8], ![0, 13, 0], ![1, 1, 9], ![0, 13, 0],
          ![19, 17, 5], ![0, 13, 0], ![0, 13, 13], ![3, 3, 1], ![0, 13, 0], ![4, 23, 2],
          ![0, 13, 0], ![16, 1, 24], ![0, 13, 0], ![13, 13, 13], ![17, 23, 15],
          ![0, 13, 0], ![0, 13, 13], ![0, 13, 13], ![8, 1, 22], ![0, 13, 13],
          ![0, 13, 13], ![0, 13, 0], ![19, 17, 23], ![0, 13, 13], ![0, 13, 13],
          ![0, 13, 13], ![2, 5, 16], ![6, 21, 2], ![0, 13, 13], ![20, 5, 11], ![12, 5, 5],
          ![0, 13, 13], ![0, 13, 13], ![0, 13, 13], ![0, 13, 0], ![0, 13, 13],
          ![14, 22, 8], ![25, 21, 7], ![14, 23, 1], ![14, 21, 25], ![13, 13, 13],
          ![16, 4, 16], ![20, 17, 4], ![13, 17, 3], ![0, 0, 0], ![0, 0, 0], ![13, 13, 13],
          ![6, 15, 16], ![13, 13, 13], ![0, 13, 0], ![5, 11, 19], ![0, 13, 13],
          ![5, 11, 5], ![12, 23, 23], ![18, 19, 22], ![14, 3, 3], ![0, 13, 0],
          ![0, 13, 0], ![20, 25, 16], ![0, 13, 0], ![13, 13, 13], ![20, 9, 16],
          ![10, 25, 2], ![13, 13, 13], ![0, 13, 0], ![17, 5, 11], ![14, 21, 8],
          ![16, 17, 14], ![14, 9, 8], ![13, 13, 13], ![22, 3, 20], ![4, 25, 25],
          ![13, 13, 13], ![0, 13, 13], ![0, 13, 0], ![4, 1, 10], ![0, 13, 0],
          ![24, 19, 11], ![6, 5, 18], ![18, 6, 22], ![17, 25, 25], ![16, 4, 14],
          ![8, 2, 8], ![12, 5, 1], ![22, 25, 16], ![24, 10, 10], ![1, 21, 25], ![0, 0, 0],
          ![0, 0, 0], ![0, 13, 13], ![13, 13, 13], ![0, 13, 0], ![0, 13, 13],
          ![0, 13, 13], ![0, 0, 0], ![0, 13, 0], ![0, 0, 0], ![0, 13, 0], ![23, 25, 5],
          ![24, 10, 10], ![13, 13, 13], ![6, 14, 10], ![0, 13, 13], ![24, 19, 24],
          ![15, 23, 25], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![12, 3, 12], ![13, 13, 13],
          ![23, 11, 21], ![8, 7, 4], ![18, 11, 19], ![7, 17, 19], ![0, 13, 0],
          ![15, 23, 19], ![13, 13, 13], ![2, 23, 19], ![7, 11, 17], ![20, 7, 24],
          ![11, 21, 23], ![14, 23, 14], ![6, 15, 22], ![4, 23, 15], ![5, 19, 9],
          ![24, 23, 23], ![9, 3, 11], ![10, 19, 8], ![0, 13, 13], ![6, 1, 23],
          ![12, 15, 20], ![6, 1, 23], ![13, 13, 13], ![6, 9, 22], ![13, 13, 13],
          ![0, 13, 0], ![24, 17, 1], ![18, 6, 22], ![13, 13, 13], ![0, 13, 0],
          ![0, 13, 0], ![0, 13, 0], ![16, 3, 14], ![21, 15, 7], ![15, 7, 15],
          ![14, 5, 16], ![4, 10, 2], ![24, 6, 24], ![13, 13, 13], ![0, 13, 13],
          ![14, 14, 22], ![13, 13, 13], ![8, 1, 22], ![2, 3, 3], ![22, 19, 14],
          ![13, 13, 13], ![12, 17, 18], ![12, 18, 14], ![24, 6, 24], ![6, 22, 20],
          ![4, 12, 12], ![0, 13, 0], ![13, 13, 13], ![0, 0, 0], ![14, 21, 21],
          ![24, 8, 10], ![14, 8, 8], ![19, 17, 23], ![0, 13, 0], ![0, 0, 0], ![14, 3, 3],
          ![6, 17, 18], ![0, 13, 0], ![13, 13, 13], ![2, 7, 2], ![0, 13, 13], ![12, 4, 6],
          ![10, 11, 4], ![13, 13, 13], ![2, 3, 16], ![10, 19, 8], ![13, 13, 13],
          ![10, 25, 2], ![16, 3, 14], ![24, 7, 7], ![8, 25, 12], ![4, 19, 9], ![0, 13, 0],
          ![10, 17, 4], ![16, 17, 3], ![16, 9, 9], ![0, 0, 0], ![0, 0, 0], ![12, 8, 20],
          ![12, 16, 4], ![8, 20, 12], ![6, 15, 22], ![8, 14, 24], ![3, 17, 1],
          ![4, 17, 10], ![16, 14, 8], ![22, 25, 16], ![14, 8, 12], ![0, 0, 0], ![0, 0, 0],
          ![6, 15, 22], ![1, 5, 19], ![10, 19, 8], ![0, 0, 0], ![0, 0, 0], ![4, 23, 6],
          ![16, 15, 18], ![18, 6, 22], ![16, 11, 24], ![14, 9, 7], ![6, 1, 23],
          ![10, 25, 2], ![24, 19, 11], ![12, 17, 6], ![12, 17, 18], ![22, 21, 2],
          ![19, 15, 9], ![14, 9, 7], ![14, 18, 6], ![12, 3, 4], ![0, 11, 5], ![0, 13, 13],
          ![18, 19, 14], ![0, 13, 0], ![21, 1, 11], ![2, 7, 2], ![8, 7, 12],
          ![13, 13, 13], ![0, 13, 0], ![14, 21, 25], ![0, 1, 17], ![13, 13, 13],
          ![10, 9, 10], ![25, 21, 7], ![17, 1, 17], ![22, 3, 24], ![0, 25, 9],
          ![0, 13, 0], ![6, 9, 22], ![18, 12, 4], ![6, 9, 20], ![24, 7, 7], ![22, 19, 2],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![25, 17, 5], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![18, 24, 18], ![2, 10, 12], ![18, 24, 18],
          ![8, 25, 12], ![6, 14, 10], ![2, 18, 16], ![10, 11, 8], ![14, 5, 6], ![0, 0, 0],
          ![12, 15, 20], ![20, 24, 10], ![4, 19, 6], ![8, 23, 22], ![2, 7, 2],
          ![6, 2, 22], ![6, 4, 10], ![16, 2, 18], ![15, 23, 25], ![10, 9, 10],
          ![23, 9, 25], ![12, 18, 18], ![14, 23, 1], ![0, 13, 13], ![0, 13, 0],
          ![0, 13, 0], ![16, 17, 16], ![12, 17, 18], ![12, 15, 7], ![20, 11, 23],
          ![0, 1, 17], ![0, 0, 0], ![0, 0, 0], ![0, 13, 13], ![0, 0, 0], ![24, 10, 2],
          ![12, 5, 18], ![0, 1, 17], ![12, 21, 20], ![0, 13, 13], ![22, 25, 16],
          ![0, 13, 13], ![14, 11, 6], ![22, 9, 16], ![6, 9, 7], ![6, 4, 10], ![20, 5, 20],
          ![12, 8, 20], ![0, 13, 0], ![16, 9, 22], ![0, 0, 0], ![13, 13, 13],
          ![10, 22, 12], ![0, 0, 0], ![0, 17, 3], ![20, 7, 11], ![0, 15, 21], ![0, 13, 0],
          ![12, 5, 1], ![12, 18, 14], ![12, 18, 14], ![0, 13, 0], ![13, 13, 13],
          ![6, 9, 20], ![6, 5, 5], ![0, 13, 0], ![0, 13, 0], ![6, 19, 2], ![0, 0, 0],
          ![16, 15, 9], ![12, 3, 17], ![0, 13, 0], ![18, 24, 6], ![0, 13, 13],
          ![6, 21, 15], ![0, 13, 13], ![0, 0, 0], ![0, 13, 13], ![5, 25, 15], ![0, 13, 0],
          ![14, 3, 16], ![10, 15, 2], ![0, 13, 0], ![16, 1, 8], ![1, 23, 1], ![16, 2, 22],
          ![11, 19, 11], ![6, 22, 20], ![13, 13, 13], ![0, 0, 0], ![0, 0, 0]] :
        Array (Fin 3 → ℤ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 labels
part 0 genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26LabelsPart0 : Array ℕ :=
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 14, 15, 14, 15, 14, 14, 14, 14,
    14, 15, 14, 14, 16, 14, 15, 14, 14, 14, 14, 14, 15, 15, 14, 15, 15, 14, 14, 14, 15,
    14, 17, 15, 15, 14, 14, 15, 14, 16, 15, 14, 2, 18, 11, 16, 15, 12, 13, 14]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 labels
part 1 genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26LabelsPart1 : Array ℕ :=
  #[14, 14, 12, 12, 14, 12, 14, 12, 14, 12, 12, 12, 12, 14, 14, 12, 13, 12, 12, 14, 12,
    12, 19, 20, 21, 22, 23, 24, 25, 14, 26, 27, 28, 2, 29, 2, 30, 30, 2, 30, 2, 30, 2, 29,
    2, 2, 30, 2, 30, 2, 30, 2, 2, 30, 2, 2, 2, 29, 2, 2, 2, 30, 2, 2]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 labels
part 2 genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26LabelsPart2 : Array ℕ :=
  #[2, 30, 30, 2, 30, 30, 2, 2, 2, 2, 2, 31, 11, 28, 16, 14, 32, 15, 30, 33, 33, 2, 26,
    14, 2, 26, 2, 12, 26, 26, 26, 14, 2, 26, 2, 2, 26, 13, 14, 2, 26, 13, 26, 12, 2, 12,
    29, 2, 14, 14, 29, 14, 16, 28, 34, 13, 35, 36, 26, 26, 17, 30, 33, 33]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 labels
part 3 genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26LabelsPart3 : Array ℕ :=
  #[14, 14, 14, 14, 14, 33, 14, 33, 14, 11, 36, 14, 36, 14, 11, 11, 33, 33, 33, 11, 2, 26,
    26, 29, 15, 2, 30, 2, 30, 26, 28, 30, 16, 11, 26, 11, 11, 28, 15, 2, 11, 28, 15, 2,
    30, 14, 2, 29, 36, 2, 2, 2, 14, 16, 15, 26, 11, 32, 37, 14, 14, 36, 2, 28]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 labels
part 4 genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26LabelsPart4 : Array ℕ :=
  #[15, 29, 2, 13, 38, 37, 39, 39, 2, 2, 33, 30, 32, 32, 30, 2, 33, 15, 30, 14, 2, 26, 2,
    37, 30, 2, 29, 11, 2, 28, 15, 30, 26, 15, 2, 26, 15, 29, 33, 33, 36, 36, 34, 15, 17,
    12, 26, 38, 11, 37, 33, 33, 13, 13, 13, 33, 33, 13, 16, 35, 28, 28, 13, 13]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 labels
part 5 genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26LabelsPart5 : Array ℕ :=
  #[16, 28, 28, 28, 16, 29, 39, 11, 26, 2, 16, 14, 16, 15, 26, 14, 2, 15, 15, 2, 11, 26,
    30, 16, 26, 2, 16, 17, 26, 11, 15, 33, 33, 33, 33, 29, 33, 33, 33, 33, 35, 36, 35, 29,
    39, 35, 28, 29, 33, 13, 36, 12, 28, 16, 37, 32, 36, 28, 15, 12, 32, 28, 14, 2]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 labels
part 6 genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26LabelsPart6 : Array ℕ :=
  #[14, 16, 12, 29, 11, 28, 33, 33, 2, 33, 17, 13, 16, 12, 14, 11, 2, 29, 16, 13, 32, 28,
    38, 2, 30, 33, 14, 35, 33, 12, 16, 15, 14, 13, 39, 32, 14, 14, 13, 30, 14, 2, 30, 33,
    13, 13, 2, 17, 2, 28, 14, 33, 14, 13, 14, 16, 30, 2, 28, 30, 39, 13, 39, 14]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 labels
part 7 genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26LabelsPart7 : Array ℕ :=
  #[33, 33]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 labels
genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26Labels (j : ℕ) : ℕ :=
  let part :=
    match j / 64 with
    | 0 => candidate27KernelGrouped20254Genus1Q26LabelsPart0
    | 1 => candidate27KernelGrouped20254Genus1Q26LabelsPart1
    | 2 => candidate27KernelGrouped20254Genus1Q26LabelsPart2
    | 3 => candidate27KernelGrouped20254Genus1Q26LabelsPart3
    | 4 => candidate27KernelGrouped20254Genus1Q26LabelsPart4
    | 5 => candidate27KernelGrouped20254Genus1Q26LabelsPart5
    | 6 => candidate27KernelGrouped20254Genus1Q26LabelsPart6
    | 7 => candidate27KernelGrouped20254Genus1Q26LabelsPart7
    | _ => #[]
  part.getD (j % 64) 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 kind
genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26Kind (i : Fin 450) : Fin 40 :=
  ⟨candidate27KernelGrouped20254Genus1Q26Labels i.val % 40, Nat.mod_lt _ (by decide)⟩

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 cols
genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26Cols (i : Fin 40) : ℕ :=
  (#[0x1, 0x2,
          freelyPackedNat%[
              0x20142000081010080000000020902000000000412508304,
              0x400e48800a1000000000908d052007c9dddab54a000000000100000000000004
            ],
          0x8, 0x10, 0x20, 0x40, 0x80, 0x100, 0x200, 0x400,
          freelyPackedNat%[
              0x801000000000201000800001000008000000,
              0x0100011a0008c200000000000000100000000000000000000400000000000800
            ],
          freelyPackedNat%[
              0x2000200408080000000000000000200000000000,
              0x000000000000000000002800080000000000000000369eac2000000000001000
            ],
          freelyPackedNat%[
              0x20203042000808000002000000000000c270000000000008,
              0x0000000000000000008002200000000000000000000100004000000000002000
            ],
          freelyPackedNat%[
              0x805401310400400140000000000088000000000000080000,
              0x181020000000295f000b004080808000000000002008615380962e4fadf54000
            ],
          freelyPackedNat%[
              0x8000000004000000400620000000081240020001,
              0x004004400100000000000000000200000000000000000000104991b0420a8000
            ],
          freelyPackedNat%[
              0x8000004004100200200000048014110400000000000000,
              0x0020000100000000001000000000400000000000000000000820000010000000
            ],
          freelyPackedNat%[
              0x80000000040000000000080000000000100000000000,
              0x0000000000000000100000000000000000000000000000000000400000000000
            ],
          0x200000000000000, 0x4000000000000000000000, 0x8000000000000000000000,
          0x10000000000000000000000, 0x20000000000000000000000, 0x40000000000000000000000,
          0x80000000000000000000000, 0x100000000000000000000000,
          freelyPackedNat%[
              0x112041000000400900200000,
              0x00800004206000000c0005127240000000000000400000000000000000000000
            ],
          0x800000000000000000000000,
          freelyPackedNat%[
              0x402000000200020221040000000000e3000000020000000,
              0x8000022040000000002000000000200000000001000000000000000000000000
            ],
          freelyPackedNat%[
              0x2000800008808000000200000002004000002,
              0x0000800000800000000440000000000002000804000000000000000000000000
            ],
          freelyPackedNat%[
              0x90004800100000000000000004000000000000081044800,
              0x00001000940000002000000000040036202542b0000000000000000000000000
            ],
          0x80000000000000000000000000000000000,
          freelyPackedNat%[
              0x80010000010800000000000000000000000003000,
              0x0200000000000000000000000001000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x300080800120002c0000100f780000000018c00c000010400,
              0x00000000000700a0c00000000018000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x40000000000,
              0x0000000000000000004000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x800000000002500000000000800000000000000,
              0x0000000000000000010000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x1040200000000000000030000000000,
              0x2001000000001400020000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x400000000000000002000000800020,
              0x0400000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x40000000000000000000000000800000000010,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x5000000400000000000010000000004000000000000000c0,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 tag
planes genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26TagPlanes : BitPlane.Words :=
  [freelyPackedNat%[
      0x37028b8469a0a8ed80443bdffe81620e0cbff18f24c8304eb,
      0x0540855a018fc2a0d1844220001a180002000804954100005449d1b0420aaaaa
    ],
    freelyPackedNat%[
        0xdb5547b58dc1c111c4003500737febc00801cc1fdb7ecbd5,
        0x59de7ddebf78eb5f2d4b95dff7e69ffffdfff7fae648615397dfbfffefffcccc
      ],
    freelyPackedNat%[
        0xfd7635f7a56a682d6f5eda084046a86ef272ab32e58e48fb,
        0xbc51b660d5803d5f22af6a608886a83622254ab527bffffff0dfbfffeffff0f0
      ],
    freelyPackedNat%[
        0xad7635f3a52ae83d6e1ac8087176e9aef271683bed2e480b,
        0x99d0b77ef5e8eb5f2caf6f72fac6b83622254ab5f83ffffff4dfbfffefffff00
      ],
    freelyPackedNat%[
        0xd8284804126142a2230c8081de0553f34005029a5244802,
        0x80a09225f4e000003c3445127244683622254ab5dfc000000a20400010000000
      ],
    freelyPackedNat%[
        0x35008080c1a5002c011c537f780000040098e87c0008134f0,
        0x26010000000714a0c34000000019000000000000000000000000000000000000
      ]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 factor
check genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26FactorCheck (i : Fin 450) : Bool :=
  decide
    (∀ a b : Fin 3,
      candidate27KernelGrouped20254Genus1Frames i a b % (26 : ℤ) =
        (candidate27KernelGrouped20254Genus1Q26W i a *
            candidate27KernelGrouped20254Genus1Q26N
              (candidate27KernelGrouped20254Genus1Q26Kind i) b) %
          (26 : ℤ))
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile0 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 0 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile1 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 8 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile2 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 16 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile3 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 24 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile4 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 32 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile5 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 40 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile6 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 48 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile7 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 56 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile8 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 64 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile9 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 72 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile10 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 80 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile11 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 88 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile12 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 96 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile13 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 104 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile14 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 112 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile15 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 120 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile16 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 128 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile17 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 136 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile18 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 144 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile19 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 152 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile20 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 160 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile21 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 168 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile22 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 176 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile23 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 184 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile24 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 192 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile25 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 200 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile26 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 208 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile27 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 216 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile28 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 224 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile29 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 232 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile30 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 240 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile31 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 248 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile32 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 256 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile33 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 264 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile34 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 272 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile35 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 280 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile36 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 288 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile37 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 296 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile38 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 304 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile39 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 312 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile40 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 320 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile41 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 328 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile42 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 336 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile43 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 344 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile44 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 352 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile45 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 360 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile46 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 368 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile47 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 376 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile48 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 384 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile49 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 392 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile50 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 400 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile51 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 408 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile52 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 416 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile53 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 424 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile54 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 432 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile55 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 440 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26FactorTile56 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26FactorCheck 3 448 = true := by
  decide +kernel
theorem candidate27KernelGrouped20254Genus1Q26FactorAll (i : Fin 450) :
    candidate27KernelGrouped20254Genus1Q26FactorCheck i = true :=
  by
  apply
    forall_fin_of_bool_tiles (p := candidate27KernelGrouped20254Genus1Q26FactorCheck)
      (depth := 3) (count := 57) (by decide)
  intro t
  fin_cases t
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile0
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile1
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile2
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile3
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile4
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile5
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile6
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile7
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile8
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile9
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile10
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile11
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile12
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile13
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile14
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile15
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile16
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile17
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile18
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile19
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile20
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile21
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile22
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile23
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile24
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile25
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile26
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile27
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile28
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile29
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile30
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile31
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile32
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile33
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile34
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile35
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile36
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile37
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile38
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile39
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile40
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile41
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile42
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile43
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile44
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile45
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile46
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile47
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile48
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile49
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile50
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile51
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile52
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile53
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile54
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile55
  · exact candidate27KernelGrouped20254Genus1Q26FactorTile56

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 k
genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26K :
    GroupedFrameKernels 26 40 candidate27KernelGrouped20254Genus1Frames
    where
  normal := candidate27KernelGrouped20254Genus1Q26N
  weight := candidate27KernelGrouped20254Genus1Q26W
  kind := candidate27KernelGrouped20254Genus1Q26Kind
  column := candidate27KernelGrouped20254Genus1Q26Cols
  member :=
    groupedKernelMembers_of_label_planes candidate27KernelGrouped20254Genus1Q26TagPlanes
      candidate27KernelGrouped20254Genus1Q26Kind
      candidate27KernelGrouped20254Genus1Q26Cols (by decide +kernel) (by decide +kernel)
  factor i a
    b := of_decide_eq_true (candidate27KernelGrouped20254Genus1Q26FactorAll i) a b

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 val
part 000 genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26ValPart000 : Array (ℕ) :=
  #[0x0,
    freelyPackedNat%[
        0x300080800120002c0000100f780000000018c00c000010400,
        0x00000000000700a0c00000000018000000000000000000000000000000000081
      ],
    freelyPackedNat%[
        0x300080800120002c0000100f780000000018c00c000010400,
        0x00000000000700a0c00000000018000000000000000000000000000000000401
      ],
    freelyPackedNat%[
        0x300080800120002c0000100f780000000018c00c000010400,
        0x00000000000700a0c00000000018000000000000000000000000000000000481
      ],
    freelyPackedNat%[
        0x300080800120002c0000100f780000000018c00c000010400,
        0x00000000000700a0c00000000018000000000000000000000200000000000001
      ],
    freelyPackedNat%[
        0x300080800120002c0000100f780000000018c00c000010400,
        0x00000000000700a0c00000000018000000000000000000000200000000000081
      ],
    freelyPackedNat%[
        0x300080800120002c0000100f780000000018c00c000010400,
        0x00000000000700a0c00000000018000000000000000000000200000000000401
      ],
    freelyPackedNat%[
        0x300080800120002c0000100f780000000018c00c000010400,
        0x00000000000700a0c00000000018000000000000080000000000000000000001
      ],
    freelyPackedNat%[
        0x300080800120002c0000100f780000000018c00c000010400,
        0x00000000000700a0c00000000018000000000000080000000000000000000081
      ],
    freelyPackedNat%[
        0x300080800120002c0000100f780000000018c00c000010400,
        0x00000000000700a0c00000000018000000000000080000000000000000000401
      ],
    freelyPackedNat%[
        0x300080800120002c0000100f780000000018c00c000010400,
        0x00000000000700a0c00000000018000000000000080000000200000000000001
      ],
    freelyPackedNat%[
        0x300080800120002c0000100f780000000018c00c000010400,
        0x00000000000700a0c00000000018000000000000800000000000000000000001
      ],
    freelyPackedNat%[
        0x300080800120002c0000100f780000000018c00c000010400,
        0x00000000000700a0c00000000018000000000000800000000000000000000081
      ],
    freelyPackedNat%[
        0x300080800120002c0000100f780000000018c00c000010400,
        0x00000000000700a0c00000000018000000000000800000000000000000000401
      ],
    freelyPackedNat%[
        0x300080800120002c0000100f780000000018c00c000010400,
        0x00000000000700a0c00000000018000000000000800000000200000000000001
      ],
    freelyPackedNat%[
        0x300080800120002c0000100f780000000018c00c000010400,
        0x00000000000700a0c00000000018000000000000880000000000000000000001
      ],
    freelyPackedNat%[
        0x300080800120002c0000100f780000000018c00c000010400,
        0x00000000000700a0c00000000018080000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x300080800120002c0000100f780000000018c00c000010400,
        0x00000000000700a0c00000000018080000000000000000000000000000000081
      ],
    freelyPackedNat%[
        0x300080800120002c0000100f780000000018c00c000010400,
        0x00000000000700a0c00000000018080000000000000000000000000000000401
      ],
    freelyPackedNat%[
        0x300080800120002c0000100f780000000018c00c000010400,
        0x00000000000700a0c00000000018080000000000000000000200000000000001
      ],
    freelyPackedNat%[
        0x300080800120002c0000100f780000000018c00c000010400,
        0x00000000000700a0c00000000018080000000000080000000000000000000001
      ],
    freelyPackedNat%[
        0x300080800120002c0000100f780000000018c00c000010400,
        0x00000000000700a0c00000000018080000000000800000000000000000000001
      ],
    freelyPackedNat%[
        0x300080800120002c0000100f780000000018c04c000010400,
        0x00000000000700a0c04000000018000000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x300080800120002c0000100f780000000018c04c000010400,
        0x00000000000700a0c04000000018000000000000000000000000000000000081
      ],
    freelyPackedNat%[
        0x300080800120002c0000100f780000000018c04c000010400,
        0x00000000000700a0c04000000018000000000000000000000000000000000401
      ],
    freelyPackedNat%[
        0x300080800120002c0000100f780000000018c04c000010400,
        0x00000000000700a0c04000000018000000000000000000000200000000000001
      ],
    freelyPackedNat%[
        0x300080800120002c0000100f780000000018c04c000010400,
        0x00000000000700a0c04000000018000000000000080000000000000000000001
      ],
    freelyPackedNat%[
        0x300080800120002c0000100f780000000018c04c000010400,
        0x00000000000700a0c04000000018000000000000800000000000000000000001
      ],
    freelyPackedNat%[
        0x300080800120002c0000100f780000000018c04c000010400,
        0x00000000000700a0c04000000018080000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x300080800120002c0004100f780000000018e00c000810420,
        0x04000000000700a0c00000000018000000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x300080800120002c0004100f780000000018e00c000810420,
        0x04000000000700a0c00000000018000000000000000000000000000000000081
      ],
    freelyPackedNat%[
        0x300080800120002c0004100f780000000018e00c000810420,
        0x04000000000700a0c00000000018000000000000000000000000000000000401
      ]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 val
part 001 genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26ValPart001 : Array (ℕ) :=
  #[freelyPackedNat%[
      0x300080800120002c0004100f780000000018e00c000810420,
      0x04000000000700a0c00000000018000000000000000000000200000000000001
    ],
    freelyPackedNat%[
        0x300080800120002c0004100f780000000018e00c000810420,
        0x04000000000700a0c00000000018000000000000080000000000000000000001
      ],
    freelyPackedNat%[
        0x300080800120002c0004100f780000000018e00c000810420,
        0x04000000000700a0c00000000018000000000000800000000000000000000001
      ],
    freelyPackedNat%[
        0x300080800120002c0004100f780000000018e00c000810420,
        0x04000000000700a0c00000000018080000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x300080800120002c0004100f780000000018e04c000810420,
        0x04000000000700a0c04000000018000000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x300080800120002c0010502f780000000018c03c000010400,
        0x20010000000714a0c20000000018000000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x300080800120002c0010502f780000000018c03c000010400,
        0x20010000000714a0c20000000018000000000000000000000000000000000081
      ],
    freelyPackedNat%[
        0x300080800120002c0010502f780000000018c03c000010400,
        0x20010000000714a0c20000000018000000000000000000000000000000000401
      ],
    freelyPackedNat%[
        0x300080800120002c0010502f780000000018c03c000010400,
        0x20010000000714a0c20000000018000000000000000000000200000000000001
      ],
    freelyPackedNat%[
        0x300080800120002c0010502f780000000018c03c000010400,
        0x20010000000714a0c20000000018000000000000080000000000000000000001
      ],
    freelyPackedNat%[
        0x300080800120002c0010502f780000000018c03c000010400,
        0x20010000000714a0c20000000018000000000000800000000000000000000001
      ],
    freelyPackedNat%[
        0x300080800120002c0010502f780000000018c03c000010400,
        0x20010000000714a0c20000000018080000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x300080800120002c0010502f780000000018c07c000010400,
        0x20010000000714a0c24000000018000000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x300080800120002c0014502f780000000018e03c000810420,
        0x24010000000714a0c20000000018000000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x300080800124002c0000100f780000000018c80c000010410,
        0x00000000000700a0c00000000018000000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x300080800124002c0000100f780000000018c80c000010410,
        0x00000000000700a0c00000000018000000000000000000000000000000000081
      ],
    freelyPackedNat%[
        0x300080800124002c0000100f780000000018c80c000010410,
        0x00000000000700a0c00000000018000000000000000000000000000000000401
      ],
    freelyPackedNat%[
        0x300080800124002c0000100f780000000018c80c000010410,
        0x00000000000700a0c00000000018000000000000000000000200000000000001
      ],
    freelyPackedNat%[
        0x300080800124002c0000100f780000000018c80c000010410,
        0x00000000000700a0c00000000018000000000000080000000000000000000001
      ],
    freelyPackedNat%[
        0x300080800124002c0000100f780000000018c80c000010410,
        0x00000000000700a0c00000000018000000000000800000000000000000000001
      ],
    freelyPackedNat%[
        0x300080800124002c0000100f780000000018c80c000010410,
        0x00000000000700a0c00000000018080000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x300080800124002c0000100f780000000018c84c000010410,
        0x00000000000700a0c04000000018000000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x300080800124002c0004100f780000000018e80c000810430,
        0x04000000000700a0c00000000018000000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x300080800124002c0010502f780000000018c83c000010410,
        0x20010000000714a0c20000000018000000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x3000808001a0002c0000125f780000000098c00c000010400,
        0x00000000000700a0c10000000018000000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x3000808001a0002c0000125f780000000098c00c000010400,
        0x00000000000700a0c10000000018000000000000000000000000000000000081
      ],
    freelyPackedNat%[
        0x3000808001a0002c0000125f780000000098c00c000010400,
        0x00000000000700a0c10000000018000000000000000000000000000000000401
      ],
    freelyPackedNat%[
        0x3000808001a0002c0000125f780000000098c00c000010400,
        0x00000000000700a0c10000000018000000000000000000000200000000000001
      ],
    freelyPackedNat%[
        0x3000808001a0002c0000125f780000000098c00c000010400,
        0x00000000000700a0c10000000018000000000000080000000000000000000001
      ],
    freelyPackedNat%[
        0x3000808001a0002c0000125f780000000098c00c000010400,
        0x00000000000700a0c10000000018000000000000800000000000000000000001
      ],
    freelyPackedNat%[
        0x3000808001a0002c0000125f780000000098c00c000010400,
        0x00000000000700a0c10000000018080000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x3000808001a0002c0000125f780000000098c04c000010400,
        0x00000000000700a0c14000000018000000000000000000000000000000000001
      ]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 val
part 002 genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26ValPart002 : Array (ℕ) :=
  #[freelyPackedNat%[
      0x3000808001a0002c0004125f780000000098e00c000810420,
      0x04000000000700a0c10000000018000000000000000000000000000000000001
    ],
    freelyPackedNat%[
        0x3000808001a0002c0010527f780000000098c03c000010400,
        0x20010000000714a0c30000000018000000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x3000808001a4002c0000125f780000000098c80c000010410,
        0x00000000000700a0c10000000018000000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x300080808121002c0108100f780000000018c00c000013400,
        0x02000000000700a0c00000000019000000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x300080808121002c0108100f780000000018c00c000013400,
        0x02000000000700a0c00000000019000000000000000000000000000000000081
      ],
    freelyPackedNat%[
        0x300080808121002c0108100f780000000018c00c000013400,
        0x02000000000700a0c00000000019000000000000000000000000000000000401
      ],
    freelyPackedNat%[
        0x300080808121002c0108100f780000000018c00c000013400,
        0x02000000000700a0c00000000019000000000000000000000200000000000001
      ],
    freelyPackedNat%[
        0x300080808121002c0108100f780000000018c00c000013400,
        0x02000000000700a0c00000000019000000000000080000000000000000000001
      ],
    freelyPackedNat%[
        0x300080808121002c0108100f780000000018c00c000013400,
        0x02000000000700a0c00000000019000000000000800000000000000000000001
      ],
    freelyPackedNat%[
        0x300080808121002c0108100f780000000018c00c000013400,
        0x02000000000700a0c00000000019080000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x300080808121002c0108100f780000000018c04c000013400,
        0x02000000000700a0c04000000019000000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x300080808121002c010c100f780000000018e00c000813420,
        0x06000000000700a0c00000000019000000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x300080808121002c0118502f780000000018c03c000013400,
        0x22010000000714a0c20000000019000000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x300080808125002c0108100f780000000018c80c000013410,
        0x02000000000700a0c00000000019000000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x3000808081a1002c0108125f780000000098c00c000013400,
        0x02000000000700a0c10000000019000000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x300088800120006c0000100f788000000018c10c000010400,
        0x00000000000700a0d00000000018000000000000000000000000400000000001
      ],
    freelyPackedNat%[
        0x300088800120006c0000100f788000000018c10c000010400,
        0x00000000000700a0d00000000018000000000000000000000000400000000081
      ],
    freelyPackedNat%[
        0x300088800120006c0000100f788000000018c10c000010400,
        0x00000000000700a0d00000000018000000000000000000000000400000000401
      ],
    freelyPackedNat%[
        0x300088800120006c0000100f788000000018c10c000010400,
        0x00000000000700a0d00000000018000000000000000000000200400000000001
      ],
    freelyPackedNat%[
        0x300088800120006c0000100f788000000018c10c000010400,
        0x00000000000700a0d00000000018000000000000080000000000400000000001
      ],
    freelyPackedNat%[
        0x300088800120006c0000100f788000000018c10c000010400,
        0x00000000000700a0d00000000018000000000000800000000000400000000001
      ],
    freelyPackedNat%[
        0x300088800120006c0000100f788000000018c10c000010400,
        0x00000000000700a0d00000000018080000000000000000000000400000000001
      ],
    freelyPackedNat%[
        0x300088800120006c0000100f788000000018c14c000010400,
        0x00000000000700a0d04000000018000000000000000000000000400000000001
      ],
    freelyPackedNat%[
        0x300088800120006c0004100f788000000018e10c000810420,
        0x04000000000700a0d00000000018000000000000000000000000400000000001
      ],
    freelyPackedNat%[
        0x300088800120006c0010502f788000000018c13c000010400,
        0x20010000000714a0d20000000018000000000000000000000000400000000001
      ],
    freelyPackedNat%[
        0x300088800124006c0000100f788000000018c90c000010410,
        0x00000000000700a0d00000000018000000000000000000000000400000000001
      ],
    freelyPackedNat%[
        0x3000888001a0006c0000125f788000000098c10c000010400,
        0x00000000000700a0d10000000018000000000000000000000000400000000001
      ],
    freelyPackedNat%[
        0x300088808121006c0108100f788000000018c10c000013400,
        0x02000000000700a0d00000000019000000000000000000000000400000000001
      ],
    freelyPackedNat%[
        0x302094a00128103c0800100f782090200018c00c412518704,
        0x400e48800a1700a0c000908d053807c9dddab54a000000000100000000000084
      ],
    freelyPackedNat%[
        0x302094a00128103c0800100f782090200018c00c412518704,
        0x400e48800a1700a0c000908d053807c9dddab54a000000000100000000000404
      ],
    freelyPackedNat%[
        0x302094a00128103c0800100f782090200018c00c412518704,
        0x400e48800a1700a0c000908d053807c9dddab54a000000000100000000000484
      ],
    freelyPackedNat%[
        0x302094a00128103c0800100f782090200018c00c412518704,
        0x400e48800a1700a0c000908d053807c9dddab54a000000000300000000000004
      ]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 val
part 003 genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26ValPart003 : Array (ℕ) :=
  #[freelyPackedNat%[
      0x302094a00128103c0800100f782090200018c00c412518704,
      0x400e48800a1700a0c000908d053807c9dddab54a000000000300000000000084
    ],
    freelyPackedNat%[
        0x302094a00128103c0800100f782090200018c00c412518704,
        0x400e48800a1700a0c000908d053807c9dddab54a000000000300000000000404
      ],
    freelyPackedNat%[
        0x302094a00128103c0800100f782090200018c00c412518704,
        0x400e48800a1700a0c000908d053807c9dddab54a080000000100000000000004
      ],
    freelyPackedNat%[
        0x302094a00128103c0800100f782090200018c00c412518704,
        0x400e48800a1700a0c000908d053807c9dddab54a080000000100000000000084
      ],
    freelyPackedNat%[
        0x302094a00128103c0800100f782090200018c00c412518704,
        0x400e48800a1700a0c000908d053807c9dddab54a080000000100000000000404
      ],
    freelyPackedNat%[
        0x302094a00128103c0800100f782090200018c00c412518704,
        0x400e48800a1700a0c000908d053807c9dddab54a080000000300000000000004
      ],
    freelyPackedNat%[
        0x302094a00128103c0800100f782090200018c00c412518704,
        0x400e48800a1700a0c000908d053807c9dddab54a804000000100000000000004
      ],
    freelyPackedNat%[
        0x302094a00128103c0800100f782090200018c00c412518704,
        0x400e48800a1700a0c000908d053807c9dddab54a804000000100000000000084
      ],
    freelyPackedNat%[
        0x302094a00128103c0800100f782090200018c00c412518704,
        0x400e48800a1700a0c000908d053807c9dddab54a804000000100000000000404
      ],
    freelyPackedNat%[
        0x302094a00128103c0800100f782090200018c00c412518704,
        0x400e48800a1700a0c000908d053807c9dddab54a804000000300000000000004
      ],
    freelyPackedNat%[
        0x302094a00128103c0800100f782090200018c00c412518704,
        0x400e48800a1700a0c000908d053807c9dddab54a884000000100000000000004
      ],
    freelyPackedNat%[
        0x302094a00128103c0800100f782090200018c00c412518704,
        0x400e48800a1700a0c000908d05380fc9dddab54a010000000100000000000004
      ],
    freelyPackedNat%[
        0x302094a00128103c0800100f782090200018c00c412518704,
        0x400e48800a1700a0c000908d05380fc9dddab54a010000000100000000000084
      ],
    freelyPackedNat%[
        0x302094a00128103c0800100f782090200018c00c412518704,
        0x400e48800a1700a0c000908d05380fc9dddab54a010000000100000000000404
      ],
    freelyPackedNat%[
        0x302094a00128103c0800100f782090200018c00c412518704,
        0x400e48800a1700a0c000908d05380fc9dddab54a010000000300000000000004
      ],
    freelyPackedNat%[
        0x302094a00128103c0800100f782090200018c00c412518704,
        0x400e48800a1700a0c000908d05380fc9dddab54a090000000100000000000004
      ],
    freelyPackedNat%[
        0x302094a00128103c0800100f782090200018c00c412518704,
        0x400e48800a1700a0c000908d05380fc9dddab54a814000000100000000000004
      ],
    freelyPackedNat%[
        0x302094a00128103c0804100f782090200018e00c412d18724,
        0x440e48800a1700a0c000908d053807c9dddab54a020000000100000000000004
      ],
    freelyPackedNat%[
        0x302094a00128103c0804100f782090200018e00c412d18724,
        0x440e48800a1700a0c000908d053807c9dddab54a020000000100000000000084
      ],
    freelyPackedNat%[
        0x302094a00128103c0804100f782090200018e00c412d18724,
        0x440e48800a1700a0c000908d053807c9dddab54a020000000100000000000404
      ],
    freelyPackedNat%[
        0x302094a00128103c0804100f782090200018e00c412d18724,
        0x440e48800a1700a0c000908d053807c9dddab54a020000000300000000000004
      ],
    freelyPackedNat%[
        0x302094a00128103c0804100f782090200018e00c412d18724,
        0x440e48800a1700a0c000908d053807c9dddab54a0a0000000100000000000004
      ],
    freelyPackedNat%[
        0x302094a00128103c0804100f782090200018e00c412d18724,
        0x440e48800a1700a0c000908d053807c9dddab54a824000000100000000000004
      ],
    freelyPackedNat%[
        0x302094a00128103c0804100f782090200018e00c412d18724,
        0x440e48800a1700a0c000908d05380fc9dddab54a030000000100000000000004
      ],
    freelyPackedNat%[
        0x302094a00128303c881058aff82090220018c03e416518706,
        0x600fc8800a9714a0c204d08d053807c9dfdabd4e000000000100000000000004
      ],
    freelyPackedNat%[
        0x302094a00128303c881058aff82090220018c03e416518706,
        0x600fc8800a9714a0c204d08d053807c9dfdabd4e000000000100000000000084
      ],
    freelyPackedNat%[
        0x302094a00128303c881058aff82090220018c03e416518706,
        0x600fc8800a9714a0c204d08d053807c9dfdabd4e000000000100000000000404
      ],
    freelyPackedNat%[
        0x302094a00128303c881058aff82090220018c03e416518706,
        0x600fc8800a9714a0c204d08d053807c9dfdabd4e000000000300000000000004
      ],
    freelyPackedNat%[
        0x302094a00128303c881058aff82090220018c03e416518706,
        0x600fc8800a9714a0c204d08d053807c9dfdabd4e080000000100000000000004
      ],
    freelyPackedNat%[
        0x302094a00128303c881058aff82090220018c03e416518706,
        0x600fc8800a9714a0c204d08d053807c9dfdabd4e804000000100000000000004
      ],
    freelyPackedNat%[
        0x302094a00128303c881058aff82090220018c03e416518706,
        0x600fc8800a9714a0c204d08d05380fc9dfdabd4e010000000100000000000004
      ],
    freelyPackedNat%[
        0x302094a00128303c881458aff82090220018e03e416d18726,
        0x640fc8800a9714a0c204d08d053807c9dfdabd4e020000000100000000000004
      ]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 val
part 004 genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26ValPart004 : Array (ℕ) :=
  #[freelyPackedNat%[
      0x302094a0012c103c0800100f793294300018cc0cd12718714,
      0x408e48842a7700a0cc00959f777807c9dddab54a400000000100000000000004
    ],
    freelyPackedNat%[
        0x302094a0012c103c0800100f793294300018cc0cd12718714,
        0x408e48842a7700a0cc00959f777807c9dddab54a400000000100000000000084
      ],
    freelyPackedNat%[
        0x302094a0012c103c0800100f793294300018cc0cd12718714,
        0x408e48842a7700a0cc00959f777807c9dddab54a400000000100000000000404
      ],
    freelyPackedNat%[
        0x302094a0012c103c0800100f793294300018cc0cd12718714,
        0x408e48842a7700a0cc00959f777807c9dddab54a400000000300000000000004
      ],
    freelyPackedNat%[
        0x302094a0012c103c0800100f793294300018cc0cd12718714,
        0x408e48842a7700a0cc00959f777807c9dddab54a480000000100000000000004
      ],
    freelyPackedNat%[
        0x302094a0012c103c0800100f793294300018cc0cd12718714,
        0x408e48842a7700a0cc00959f777807c9dddab54ac04000000100000000000004
      ],
    freelyPackedNat%[
        0x302094a0012c103c0800100f793294300018cc0cd12718714,
        0x408e48842a7700a0cc00959f77780fc9dddab54a410000000100000000000004
      ],
    freelyPackedNat%[
        0x302094a0012c103c0804100f793294300018ec0cd12f18734,
        0x448e48842a7700a0cc00959f777807c9dddab54a420000000100000000000004
      ],
    freelyPackedNat%[
        0x302094a0012c303c881058aff93294320018cc3ed16718716,
        0x608fc8842af714a0ce04d59f777807c9dfdabd4e400000000100000000000004
      ],
    freelyPackedNat%[
        0x302094a001a8103c0800125f782090200098c00c412518704,
        0x400e48800a1700a0c100908d053807c9dddab54a100000000100000000000004
      ],
    freelyPackedNat%[
        0x302094a001a8103c0800125f782090200098c00c412518704,
        0x400e48800a1700a0c100908d053807c9dddab54a100000000100000000000084
      ],
    freelyPackedNat%[
        0x302094a001a8103c0800125f782090200098c00c412518704,
        0x400e48800a1700a0c100908d053807c9dddab54a100000000100000000000404
      ],
    freelyPackedNat%[
        0x302094a001a8103c0800125f782090200098c00c412518704,
        0x400e48800a1700a0c100908d053807c9dddab54a100000000300000000000004
      ],
    freelyPackedNat%[
        0x302094a001a8103c0800125f782090200098c00c412518704,
        0x400e48800a1700a0c100908d053807c9dddab54a180000000100000000000004
      ],
    freelyPackedNat%[
        0x302094a001a8103c0800125f782090200098c00c412518704,
        0x400e48800a1700a0c100908d053807c9dddab54a904000000100000000000004
      ],
    freelyPackedNat%[
        0x302094a001a8103c0800125f782090200098c00c412518704,
        0x400e48800a1700a0c100908d05380fc9dddab54a110000000100000000000004
      ],
    freelyPackedNat%[
        0x302094a001a8103c0804125f782090200098e00c412d18724,
        0x440e48800a1700a0c100908d053807c9dddab54a120000000100000000000004
      ],
    freelyPackedNat%[
        0x302094a001a8303c88105afff82090220098c03e416518706,
        0x600fc8800a9714a0c304d08d053807c9dfdabd4e100000000100000000000004
      ],
    freelyPackedNat%[
        0x302094a001ac103c0800125f793294300098cc0cd12718714,
        0x408e48842a7700a0cd00959f777807c9dddab54a500000000100000000000004
      ],
    freelyPackedNat%[
        0x30209ca00128107c0800100f78a090200018c10c412518704,
        0x400e48800a1700a0d000908d053807c9dddab54a008000000100400000000004
      ],
    freelyPackedNat%[
        0x30209ca00128107c0800100f78a090200018c10c412518704,
        0x400e48800a1700a0d000908d053807c9dddab54a008000000100400000000084
      ],
    freelyPackedNat%[
        0x30209ca00128107c0800100f78a090200018c10c412518704,
        0x400e48800a1700a0d000908d053807c9dddab54a008000000100400000000404
      ],
    freelyPackedNat%[
        0x30209ca00128107c0800100f78a090200018c10c412518704,
        0x400e48800a1700a0d000908d053807c9dddab54a008000000300400000000004
      ],
    freelyPackedNat%[
        0x30209ca00128107c0800100f78a090200018c10c412518704,
        0x400e48800a1700a0d000908d053807c9dddab54a088000000100400000000004
      ],
    freelyPackedNat%[
        0x30209ca00128107c0800100f78a090200018c10c412518704,
        0x400e48800a1700a0d000908d053807c9dddab54a80c000000100400000000004
      ],
    freelyPackedNat%[
        0x30209ca00128107c0800100f78a090200018c10c412518704,
        0x400e48800a1700a0d000908d05380fc9dddab54a018000000100400000000004
      ],
    freelyPackedNat%[
        0x30209ca00128107c0804100f78a090200018e10c412d18724,
        0x440e48800a1700a0d000908d053807c9dddab54a028000000100400000000004
      ],
    freelyPackedNat%[
        0x30209ca00128307c881058aff8a090220018c13e416518706,
        0x600fc8800a9714a0d204d08d053807c9dfdabd4e008000000100400000000004
      ],
    freelyPackedNat%[
        0x30209ca0012c107c0800100f79b294300018cd0cd12718714,
        0x408e48842a7700a0dc00959f777807c9dddab54a408000000100400000000004
      ],
    freelyPackedNat%[
        0x30209ca001a8107c0800125f78a090200098c10c412518704,
        0x400e48800a1700a0d100908d053807c9dddab54a108000000100400000000004
      ],
    freelyPackedNat%[
        0x3060b4a0012a103e0a21140f78209020e318c04c432518704,
        0xc00e4aa04a1700a0c060908d053827c9dddab54b000000000100000000000004
      ],
    freelyPackedNat%[
        0x3060b4a0012a103e0a21140f78209020e318c04c432518704,
        0xc00e4aa04a1700a0c060908d053827c9dddab54b000000000100000000000084
      ]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 val
part 005 genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26ValPart005 : Array (ℕ) :=
  #[freelyPackedNat%[
      0x3060b4a0012a103e0a21140f78209020e318c04c432518704,
      0xc00e4aa04a1700a0c060908d053827c9dddab54b000000000100000000000404
    ],
    freelyPackedNat%[
        0x3060b4a0012a103e0a21140f78209020e318c04c432518704,
        0xc00e4aa04a1700a0c060908d053827c9dddab54b000000000300000000000004
      ],
    freelyPackedNat%[
        0x3060b4a0012a103e0a21140f78209020e318c04c432518704,
        0xc00e4aa04a1700a0c060908d053827c9dddab54b080000000100000000000004
      ],
    freelyPackedNat%[
        0x3060b4a0012a103e0a21140f78209020e318c04c432518704,
        0xc00e4aa04a1700a0c060908d053827c9dddab54b804000000100000000000004
      ],
    freelyPackedNat%[
        0x3060b4a0012a103e0a21140f78209020e318c04c432518704,
        0xc00e4aa04a1700a0c060908d05382fc9dddab54b010000000100000000000004
      ],
    freelyPackedNat%[
        0x3060b4a0012a103e0a25140f78209020e318e04c432d18724,
        0xc40e4aa04a1700a0c060908d053827c9dddab54b020000000100000000000004
      ],
    freelyPackedNat%[
        0x3060b4a0012a303e8a315caff8209022e318c07e436518706,
        0xe00fcaa04a9714a0c264d08d053827c9dfdabd4f000000000100000000000004
      ],
    freelyPackedNat%[
        0x3060b4a0012e103e0a21140f79329430e318cc4cd32718714,
        0xc08e4aa46a7700a0cc60959f777827c9dddab54b400000000100000000000004
      ],
    freelyPackedNat%[
        0x3060b4a001aa103e0a21165f78209020e398c04c432518704,
        0xc00e4aa04a1700a0c160908d053827c9dddab54b100000000100000000000004
      ],
    freelyPackedNat%[
        0x3060bca0012a107e0a21140f78a09020e318c14c432518704,
        0xc00e4aa04a1700a0d060908d053827c9dddab54b008000000100400000000004
      ],
    freelyPackedNat%[
        0x30b094e88139103c0908100f782490200018c00c49355ff04,
        0x420e58809e1700a0e000908d053d07fffdfff7fa000000000100000000000004
      ],
    freelyPackedNat%[
        0x30b094e88139103c0908100f782490200018c00c49355ff04,
        0x420e58809e1700a0e000908d053d07fffdfff7fa000000000100000000000084
      ],
    freelyPackedNat%[
        0x30b094e88139103c0908100f782490200018c00c49355ff04,
        0x420e58809e1700a0e000908d053d07fffdfff7fa000000000100000000000404
      ],
    freelyPackedNat%[
        0x30b094e88139103c0908100f782490200018c00c49355ff04,
        0x420e58809e1700a0e000908d053d07fffdfff7fa000000000300000000000004
      ],
    freelyPackedNat%[
        0x30b094e88139103c0908100f782490200018c00c49355ff04,
        0x420e58809e1700a0e000908d053d07fffdfff7fa080000000100000000000004
      ],
    freelyPackedNat%[
        0x30b094e88139103c0908100f782490200018c00c49355ff04,
        0x420e58809e1700a0e000908d053d07fffdfff7fa804000000100000000000004
      ],
    freelyPackedNat%[
        0x30b094e88139103c0908100f782490200018c00c49355ff04,
        0x420e58809e1700a0e000908d053d0ffffdfff7fa010000000100000000000004
      ],
    freelyPackedNat%[
        0x30b094e88139103c090c100f782490200018e00c493d5ff24,
        0x460e58809e1700a0e000908d053d07fffdfff7fa020000000100000000000004
      ],
    freelyPackedNat%[
        0x30b094e88139303c891858aff82490220018c03e49755ff06,
        0x620fd8809e9714a0e204d08d053d07fffffffffe000000000100000000000004
      ],
    freelyPackedNat%[
        0x30b094e8813d103c0908100f793694300018cc0cd9375ff14,
        0x428e5884be7700a0ec00959f777d07fffdfff7fa400000000100000000000004
      ],
    freelyPackedNat%[
        0x30b094e881b9103c0908125f782490200098c00c49355ff04,
        0x420e58809e1700a0e100908d053d07fffdfff7fa100000000100000000000004
      ],
    freelyPackedNat%[
        0x30b09ce88139107c0908100f78a490200018c10c49355ff04,
        0x420e58809e1700a0f000908d053d07fffdfff7fa008000000100400000000004
      ],
    freelyPackedNat%[
        0x30f0b4e8813b103e0b29140f78249020e318c04c4b355ff04,
        0xc20e5aa0de1700a0e060908d053d27fffdfff7fb000000000100000000000004
      ],
    freelyPackedNat%[
        0x350080804120002c0000110f780000040018c00c0000104c0,
        0x00000000000700a0c00000000018000000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x350080804120002c0000110f780000040018c00c0000104c0,
        0x00000000000700a0c00000000018000000000000000000000000000000000081
      ],
    freelyPackedNat%[
        0x350080804120002c0000110f780000040018c00c0000104c0,
        0x00000000000700a0c00000000018000000000000000000000000000000000401
      ],
    freelyPackedNat%[
        0x350080804120002c0000110f780000040018c00c0000104c0,
        0x00000000000700a0c00000000018000000000000000000000200000000000001
      ],
    freelyPackedNat%[
        0x350080804120002c0000110f780000040018c00c0000104c0,
        0x00000000000700a0c00000000018000000000000080000000000000000000001
      ],
    freelyPackedNat%[
        0x350080804120002c0000110f780000040018c00c0000104c0,
        0x00000000000700a0c00000000018000000000000800000000000000000000001
      ],
    freelyPackedNat%[
        0x350080804120002c0000110f780000040018c00c0000104c0,
        0x00000000000700a0c00000000018080000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x350080804120002c0000110f780000040018c04c0000104c0,
        0x00000000000700a0c04000000018000000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x350080804120002c0004110f780000040018e00c0008104e0,
        0x04000000000700a0c00000000018000000000000000000000000000000000001
      ]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 val
part 006 genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26ValPart006 : Array (ℕ) :=
  #[freelyPackedNat%[
      0x350080804120002c0010512f780000040018c03c0000104c0,
      0x20010000000714a0c20000000018000000000000000000000000000000000001
    ],
    freelyPackedNat%[
        0x350080804124002c0000110f780000040018c80c0000104d0,
        0x00000000000700a0c00000000018000000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x3500808041a0002c0000135f780000040098c00c0000104c0,
        0x00000000000700a0c10000000018000000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x35008080c121002c0108110f780000040018c00c0000134c0,
        0x02000000000700a0c00000000019000000000000000000000000000000000001
      ],
    freelyPackedNat%[
        0x350088804120006c0000110f788000040018c10c0000104c0,
        0x00000000000700a0d00000000018000000000000000000000000400000000001
      ],
    freelyPackedNat%[
        0x352094a04128103c0800110f782090240018c00c4125187c4,
        0x400e48800a1700a0c000908d053807c9dddab54a040000000100000000000004
      ],
    freelyPackedNat%[
        0x352094a04128103c0800110f782090240018c00c4125187c4,
        0x400e48800a1700a0c000908d053807c9dddab54a040000000100000000000084
      ],
    freelyPackedNat%[
        0x352094a04128103c0800110f782090240018c00c4125187c4,
        0x400e48800a1700a0c000908d053807c9dddab54a040000000100000000000404
      ],
    freelyPackedNat%[
        0x352094a04128103c0800110f782090240018c00c4125187c4,
        0x400e48800a1700a0c000908d053807c9dddab54a040000000300000000000004
      ],
    freelyPackedNat%[
        0x352094a04128103c0800110f782090240018c00c4125187c4,
        0x400e48800a1700a0c000908d053807c9dddab54a0c0000000100000000000004
      ],
    freelyPackedNat%[
        0x352094a04128103c0800110f782090240018c00c4125187c4,
        0x400e48800a1700a0c000908d053807c9dddab54a844000000100000000000004
      ],
    freelyPackedNat%[
        0x352094a04128103c0800110f782090240018c00c4125187c4,
        0x400e48800a1700a0c000908d05380fc9dddab54a050000000100000000000004
      ],
    freelyPackedNat%[
        0x352094a04128103c0804110f782090240018e00c412d187e4,
        0x440e48800a1700a0c000908d053807c9dddab54a060000000100000000000004
      ],
    freelyPackedNat%[
        0x352094a04128303c881059aff82090260018c03e4165187c6,
        0x600fc8800a9714a0c204d08d053807c9dfdabd4e040000000100000000000004
      ],
    freelyPackedNat%[
        0x352094a0412c103c0800110f793294340018cc0cd127187d4,
        0x408e48842a7700a0cc00959f777807c9dddab54a440000000100000000000004
      ],
    freelyPackedNat%[
        0x352094a041a8103c0800135f782090240098c00c4125187c4,
        0x400e48800a1700a0c100908d053807c9dddab54a140000000100000000000004
      ],
    freelyPackedNat%[
        0x35209ca04128107c0800110f78a090240018c10c4125187c4,
        0x400e48800a1700a0d000908d053807c9dddab54a048000000100400000000004
      ],
    freelyPackedNat%[
        0x3560b4a0412a103e0a21150f78209024e318c04c4325187c4,
        0xc00e4aa04a1700a0c060908d053827c9dddab54b040000000100000000000004
      ],
    freelyPackedNat%[
        0x35b094e8c139103c0908110f782490240018c00c49355ffc4,
        0x420e58809e1700a0e000908d053d07fffdfff7fa040000000100000000000004
      ],
    freelyPackedNat%[
        0x3805c0931160042c1400100f780008800018c00c000090400,
        0x18102000000729ffc00b004080988000000000002008615380962e4fadf54080
      ],
    freelyPackedNat%[
        0x3805c0931160042c1400100f780008800018c00c000090400,
        0x18102000000729ffc00b004080988000000000002008615380962e4fadf54400
      ],
    freelyPackedNat%[
        0x3805c0931160042c1400100f780008800018c00c000090400,
        0x18102000000729ffc00b004080988000000000002008615380962e4fadf54480
      ],
    freelyPackedNat%[
        0x3805c0931160042c1400100f780008800018c00c000090400,
        0x18102000000729ffc00b004080988000000000002008615382962e4fadf54100
      ],
    freelyPackedNat%[
        0x3805c0931160042c1400100f780008800018c00c000090400,
        0x18102000000729ffc00b004080988000000000002008615382962e4fadf54180
      ],
    freelyPackedNat%[
        0x3805c0931160042c1400100f780008800018c00c000090400,
        0x18102000000729ffc00b004080988000000000002008615382962e4fadf54500
      ],
    freelyPackedNat%[
        0x3805c0931160042c1400100f780008800018c00c000090400,
        0x18102000000729ffc00b004080988000000000002808615380962e4fadf54010
      ],
    freelyPackedNat%[
        0x3805c0931160042c1400100f780008800018c00c000090400,
        0x18102000000729ffc00b004080988000000000002808615380962e4fadf54090
      ],
    freelyPackedNat%[
        0x3805c0931160042c1400100f780008800018c00c000090400,
        0x18102000000729ffc00b004080988000000000002808615380962e4fadf54410
      ],
    freelyPackedNat%[
        0x3805c0931160042c1400100f780008800018c00c000090400,
        0x18102000000729ffc00b004080988000000000002808615382962e4fadf54110
      ],
    freelyPackedNat%[
        0x3805c0931160042c1400100f780008800018c00c000090400,
        0x18102000000729ffc00b00408098800000000000a008615380962e4fadf54002
      ],
    freelyPackedNat%[
        0x3805c0931160042c1400100f780008800018c00c000090400,
        0x18102000000729ffc00b00408098800000000000a008615380962e4fadf54082
      ],
    freelyPackedNat%[
        0x3805c0931160042c1400100f780008800018c00c000090400,
        0x18102000000729ffc00b00408098800000000000a008615380962e4fadf54402
      ]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 val
part 007 genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26ValPart007 : Array (ℕ) :=
  #[freelyPackedNat%[
      0x3805c0931160042c1400100f780008800018c00c000090400,
      0x18102000000729ffc00b00408098800000000000a008615382962e4fadf54102
    ],
    freelyPackedNat%[
        0x3805c0931160042c1400100f780008800018c00c000090400,
        0x18102000000729ffc00b00408098800000000000a808615380962e4fadf54012
      ],
    freelyPackedNat%[
        0x3805c0931160042c1400100f780008800018c00c000090400,
        0x18102000000729ffc00b004080988800000000002008615380962e4fadf54008
      ],
    freelyPackedNat%[
        0x3805c0931160042c1400100f780008800018c00c000090400,
        0x18102000000729ffc00b004080988800000000002008615380962e4fadf54088
      ],
    freelyPackedNat%[
        0x3805c0931160042c1400100f780008800018c00c000090400,
        0x18102000000729ffc00b004080988800000000002008615380962e4fadf54408
      ],
    freelyPackedNat%[
        0x3805c0931160042c1400100f780008800018c00c000090400,
        0x18102000000729ffc00b004080988800000000002008615382962e4fadf54108
      ],
    freelyPackedNat%[
        0x3805c0931160042c1400100f780008800018c00c000090400,
        0x18102000000729ffc00b004080988800000000002808615380962e4fadf54018
      ],
    freelyPackedNat%[
        0x3805c0931160042c1400100f780008800018c00c000090400,
        0x18102000000729ffc00b00408098880000000000a008615380962e4fadf5400a
      ],
    freelyPackedNat%[
        0x3805c0931160042c1400100f780008800018c04c000090400,
        0x18102000000729ffc04b004080988000000000002008615380962e4fadf54200
      ],
    freelyPackedNat%[
        0x3805c0931160042c1400100f780008800018c04c000090400,
        0x18102000000729ffc04b004080988000000000002008615380962e4fadf54280
      ],
    freelyPackedNat%[
        0x3805c0931160042c1400100f780008800018c04c000090400,
        0x18102000000729ffc04b004080988000000000002008615380962e4fadf54600
      ],
    freelyPackedNat%[
        0x3805c0931160042c1400100f780008800018c04c000090400,
        0x18102000000729ffc04b004080988000000000002008615382962e4fadf54300
      ],
    freelyPackedNat%[
        0x3805c0931160042c1400100f780008800018c04c000090400,
        0x18102000000729ffc04b004080988000000000002808615380962e4fadf54210
      ],
    freelyPackedNat%[
        0x3805c0931160042c1400100f780008800018c04c000090400,
        0x18102000000729ffc04b00408098800000000000a008615380962e4fadf54202
      ],
    freelyPackedNat%[
        0x3805c0931160042c1400100f780008800018c04c000090400,
        0x18102000000729ffc04b004080988800000000002008615380962e4fadf54208
      ],
    freelyPackedNat%[
        0x3805c09311600c2d1404100f7a0108880018f00c008890420,
        0x1d10211a000febffc00b004080989000000000002008615384962e4fadf54800
      ],
    freelyPackedNat%[
        0x3805c09311600c2d1404100f7a0108880018f00c008890420,
        0x1d10211a000febffc00b004080989000000000002008615384962e4fadf54880
      ],
    freelyPackedNat%[
        0x3805c09311600c2d1404100f7a0108880018f00c008890420,
        0x1d10211a000febffc00b004080989000000000002008615384962e4fadf54c00
      ],
    freelyPackedNat%[
        0x3805c09311600c2d1404100f7a0108880018f00c008890420,
        0x1d10211a000febffc00b004080989000000000002008615386962e4fadf54900
      ],
    freelyPackedNat%[
        0x3805c09311600c2d1404100f7a0108880018f00c008890420,
        0x1d10211a000febffc00b004080989000000000002808615384962e4fadf54810
      ],
    freelyPackedNat%[
        0x3805c09311600c2d1404100f7a0108880018f00c008890420,
        0x1d10211a000febffc00b00408098900000000000a008615384962e4fadf54802
      ],
    freelyPackedNat%[
        0x3805c09311600c2d1404100f7a0108880018f00c008890420,
        0x1d10211a000febffc00b004080989800000000002008615384962e4fadf54808
      ],
    freelyPackedNat%[
        0x3805c09311600c2d1404100f7a0108880018f04c008890420,
        0x1d10211a000febffc04b004080989000000000002008615384962e4fadf54a00
      ],
    freelyPackedNat%[
        0x3805c0931164042c1400100f780008800018c80c000090410,
        0x18102000000729ffc00b004080988000000000002008615380962e4fadf54040
      ],
    freelyPackedNat%[
        0x3805c0931164042c1400100f780008800018c80c000090410,
        0x18102000000729ffc00b004080988000000000002008615380962e4fadf540c0
      ],
    freelyPackedNat%[
        0x3805c0931164042c1400100f780008800018c80c000090410,
        0x18102000000729ffc00b004080988000000000002008615380962e4fadf54440
      ],
    freelyPackedNat%[
        0x3805c0931164042c1400100f780008800018c80c000090410,
        0x18102000000729ffc00b004080988000000000002008615382962e4fadf54140
      ],
    freelyPackedNat%[
        0x3805c0931164042c1400100f780008800018c80c000090410,
        0x18102000000729ffc00b004080988000000000002808615380962e4fadf54050
      ],
    freelyPackedNat%[
        0x3805c0931164042c1400100f780008800018c80c000090410,
        0x18102000000729ffc00b00408098800000000000a008615380962e4fadf54042
      ],
    freelyPackedNat%[
        0x3805c0931164042c1400100f780008800018c80c000090410,
        0x18102000000729ffc00b004080988800000000002008615380962e4fadf54048
      ],
    freelyPackedNat%[
        0x3805c0931164042c1400100f780008800018c84c000090410,
        0x18102000000729ffc04b004080988000000000002008615380962e4fadf54240
      ],
    freelyPackedNat%[
        0x3805c09311640c2d1404100f7a0108880018f80c008890430,
        0x1d10211a000febffc00b004080989000000000002008615384962e4fadf54840
      ]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 val
part 008 genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26ValPart008 : Array (ℕ) :=
  #[freelyPackedNat%[
      0x3805c0939161042c1508100f780008800018c00c000093400,
      0x1a102000000729ffc00b004080998000000000002008615380962e4fadf54020
    ],
    freelyPackedNat%[
        0x3805c0939161042c1508100f780008800018c00c000093400,
        0x1a102000000729ffc00b004080998000000000002008615380962e4fadf540a0
      ],
    freelyPackedNat%[
        0x3805c0939161042c1508100f780008800018c00c000093400,
        0x1a102000000729ffc00b004080998000000000002008615380962e4fadf54420
      ],
    freelyPackedNat%[
        0x3805c0939161042c1508100f780008800018c00c000093400,
        0x1a102000000729ffc00b004080998000000000002008615382962e4fadf54120
      ],
    freelyPackedNat%[
        0x3805c0939161042c1508100f780008800018c00c000093400,
        0x1a102000000729ffc00b004080998000000000002808615380962e4fadf54030
      ],
    freelyPackedNat%[
        0x3805c0939161042c1508100f780008800018c00c000093400,
        0x1a102000000729ffc00b00408099800000000000a008615380962e4fadf54022
      ],
    freelyPackedNat%[
        0x3805c0939161042c1508100f780008800018c00c000093400,
        0x1a102000000729ffc00b004080998800000000002008615380962e4fadf54028
      ],
    freelyPackedNat%[
        0x3805c0939161042c1508100f780008800018c04c000093400,
        0x1a102000000729ffc04b004080998000000000002008615380962e4fadf54220
      ],
    freelyPackedNat%[
        0x3805c09391610c2d150c100f7a0108880018f00c008893420,
        0x1f10211a000febffc00b004080999000000000002008615384962e4fadf54820
      ],
    freelyPackedNat%[
        0x3805c0939165042c1508100f780008800018c80c000093410,
        0x1a102000000729ffc00b004080998000000000002008615380962e4fadf54060
      ],
    freelyPackedNat%[
        0x3805c8931960046c1440100f7c806a800018c18d2400b0401,
        0x18502440010729ffd00b0040809a8000000000002008615390dfffffefffc000
      ],
    freelyPackedNat%[
        0x3805c8931960046c1440100f7c806a800018c18d2400b0401,
        0x18502440010729ffd00b0040809a8000000000002008615390dfffffefffc080
      ],
    freelyPackedNat%[
        0x3805c8931960046c1440100f7c806a800018c18d2400b0401,
        0x18502440010729ffd00b0040809a8000000000002008615390dfffffefffc400
      ],
    freelyPackedNat%[
        0x3805c8931960046c1440100f7c806a800018c18d2400b0401,
        0x18502440010729ffd00b0040809a8000000000002008615392dfffffefffc100
      ],
    freelyPackedNat%[
        0x3805c8931960046c1440100f7c806a800018c18d2400b0401,
        0x18502440010729ffd00b0040809a8000000000002808615390dfffffefffc010
      ],
    freelyPackedNat%[
        0x3805c8931960046c1440100f7c806a800018c18d2400b0401,
        0x18502440010729ffd00b0040809a800000000000a008615390dfffffefffc002
      ],
    freelyPackedNat%[
        0x3805c8931960046c1440100f7c806a800018c18d2400b0401,
        0x18502440010729ffd00b0040809a8800000000002008615390dfffffefffc008
      ],
    freelyPackedNat%[
        0x3805c8931960046c1440100f7c806a800018c1cd2400b0401,
        0x18502440010729ffd04b0040809a8000000000002008615390dfffffefffc200
      ],
    freelyPackedNat%[
        0x3805c89319600c6d1444100f7e816a880018f18d2488b0421,
        0x1d50255a010febffd00b0040809a9000000000002008615394dfffffefffc800
      ],
    freelyPackedNat%[
        0x3805c8931964046c1440100f7c806a800018c98d2400b0411,
        0x18502440010729ffd00b0040809a8000000000002008615390dfffffefffc040
      ],
    freelyPackedNat%[
        0x3805c8939961046c1548100f7c806a800018c18d2400b3401,
        0x1a502440010729ffd00b0040809b8000000000002008615390dfffffefffc020
      ],
    freelyPackedNat%[
        0x380dc0931560452c3412502f784809c11058c03c000090400,
        0x3831200100073dffc21b00408098c000000000002008615388b62e4fbdf54000
      ],
    freelyPackedNat%[
        0x380dc0931560452c3412502f784809c11058c03c000090400,
        0x3831200100073dffc21b00408098c000000000002008615388b62e4fbdf54080
      ],
    freelyPackedNat%[
        0x380dc0931560452c3412502f784809c11058c03c000090400,
        0x3831200100073dffc21b00408098c000000000002008615388b62e4fbdf54400
      ],
    freelyPackedNat%[
        0x380dc0931560452c3412502f784809c11058c03c000090400,
        0x3831200100073dffc21b00408098c00000000000200861538ab62e4fbdf54100
      ],
    freelyPackedNat%[
        0x380dc0931560452c3412502f784809c11058c03c000090400,
        0x3831200100073dffc21b00408098c000000000002808615388b62e4fbdf54010
      ],
    freelyPackedNat%[
        0x380dc0931560452c3412502f784809c11058c03c000090400,
        0x3831200100073dffc21b00408098c00000000000a008615388b62e4fbdf54002
      ],
    freelyPackedNat%[
        0x380dc0931560452c3412502f784809c11058c03c000090400,
        0x3831200100073dffc21b00408098c800000000002008615388b62e4fbdf54008
      ],
    freelyPackedNat%[
        0x380dc0931560452c3412502f784809c11058c07c000090400,
        0x3831200100073dffc25b00408098c000000000002008615388b62e4fbdf54200
      ],
    freelyPackedNat%[
        0x380dc09315604d2d3416502f7a4909c91058f03c008890420,
        0x3d31211b000fffffc21b00408098d00000000000200861538cb62e4fbdf54800
      ],
    freelyPackedNat%[
        0x380dc0931564452c3412502f784809c11058c83c000090410,
        0x3831200100073dffc21b00408098c000000000002008615388b62e4fbdf54040
      ],
    freelyPackedNat%[
        0x380dc0939561452c351a502f784809c11058c03c000093400,
        0x3a31200100073dffc21b00408099c000000000002008615388b62e4fbdf54020
      ]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 val
part 009 genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26ValPart009 : Array (ℕ) :=
  #[freelyPackedNat%[
      0x380dc8931d60456c3452502f7cc86bc11058c1bd2400b0401,
      0x3871244101073dffd21b0040809ac000000000002008615398ffffffffffc000
    ],
    freelyPackedNat%[
        0x3a07c39731e084ac1400325f780008800cbfc00c000090408,
        0x18102000000729ffc18b0260809880000000000020096153c0962e4fadf56000
      ],
    freelyPackedNat%[
        0x3a07c39731e084ac1400325f780008800cbfc00c000090408,
        0x18102000000729ffc18b0260809880000000000020096153c0962e4fadf56080
      ],
    freelyPackedNat%[
        0x3a07c39731e084ac1400325f780008800cbfc00c000090408,
        0x18102000000729ffc18b0260809880000000000020096153c0962e4fadf56400
      ],
    freelyPackedNat%[
        0x3a07c39731e084ac1400325f780008800cbfc00c000090408,
        0x18102000000729ffc18b0260809880000000000020096153c2962e4fadf56100
      ],
    freelyPackedNat%[
        0x3a07c39731e084ac1400325f780008800cbfc00c000090408,
        0x18102000000729ffc18b0260809880000000000028096153c0962e4fadf56010
      ],
    freelyPackedNat%[
        0x3a07c39731e084ac1400325f780008800cbfc00c000090408,
        0x18102000000729ffc18b02608098800000000000a0096153c0962e4fadf56002
      ],
    freelyPackedNat%[
        0x3a07c39731e084ac1400325f780008800cbfc00c000090408,
        0x18102000000729ffc18b0260809888000000000020096153c0962e4fadf56008
      ],
    freelyPackedNat%[
        0x3a07c39731e084ac1400325f780008800cbfc04c000090408,
        0x18102000000729ffc1cb0260809880000000000020096153c0962e4fadf56200
      ],
    freelyPackedNat%[
        0x3a07c39731e08cad1404325f7a0108880cbff00c008890428,
        0x1d10211a000febffc18b0260809890000000000020096153c4962e4fadf56800
      ],
    freelyPackedNat%[
        0x3a07c39731e484ac1400325f780008800cbfc80c000090418,
        0x18102000000729ffc18b0260809880000000000020096153c0962e4fadf56040
      ],
    freelyPackedNat%[
        0x3a07c397b1e184ac1508325f780008800cbfc00c000093408,
        0x1a102000000729ffc18b0260809980000000000020096153c0962e4fadf56020
      ],
    freelyPackedNat%[
        0x3a07cb9739e084ec1440325f7c806a800cbfc18d2400b0409,
        0x18502440010729ffd18b0260809a80000000000020096153d0dfffffefffe000
      ],
    freelyPackedNat%[
        0x3a0fc39735e0c5ac3412727f784809c11cffc03c000090408,
        0x3831200100073dffc39b02608098c0000000000020096153c8b62e4fbdf56000
      ],
    freelyPackedNat%[
        0x3d05c0935360062c5480910f780008840018c20c0000904c0,
        0x18102000000729ffc00b28408898800000000000203effffa0962e4fadf55000
      ],
    freelyPackedNat%[
        0x3d05c0935360062c5480910f780008840018c20c0000904c0,
        0x18102000000729ffc00b28408898800000000000203effffa0962e4fadf55080
      ],
    freelyPackedNat%[
        0x3d05c0935360062c5480910f780008840018c20c0000904c0,
        0x18102000000729ffc00b28408898800000000000203effffa0962e4fadf55400
      ],
    freelyPackedNat%[
        0x3d05c0935360062c5480910f780008840018c20c0000904c0,
        0x18102000000729ffc00b28408898800000000000203effffa2962e4fadf55100
      ],
    freelyPackedNat%[
        0x3d05c0935360062c5480910f780008840018c20c0000904c0,
        0x18102000000729ffc00b28408898800000000000283effffa0962e4fadf55010
      ],
    freelyPackedNat%[
        0x3d05c0935360062c5480910f780008840018c20c0000904c0,
        0x18102000000729ffc00b28408898800000000000a03effffa0962e4fadf55002
      ],
    freelyPackedNat%[
        0x3d05c0935360062c5480910f780008840018c20c0000904c0,
        0x18102000000729ffc00b28408898880000000000203effffa0962e4fadf55008
      ],
    freelyPackedNat%[
        0x3d05c0935360062c5480910f780008840018c24c0000904c0,
        0x18102000000729ffc04b28408898800000000000203effffa0962e4fadf55200
      ],
    freelyPackedNat%[
        0x3d05c09353600e2d5484910f7a01088c0018f20c0088904e0,
        0x1d10211a000febffc00b28408898900000000000203effffa4962e4fadf55800
      ],
    freelyPackedNat%[
        0x3d05c0935364062c5480910f780008840018ca0c0000904d0,
        0x18102000000729ffc00b28408898800000000000203effffa0962e4fadf55040
      ],
    freelyPackedNat%[
        0x3d05c093d361062c5588910f780008840018c20c0000934c0,
        0x1a102000000729ffc00b28408899800000000000203effffa0962e4fadf55020
      ],
    freelyPackedNat%[
        0x3d05c8935b60066c54c0910f7c806a840018c38d2400b04c1,
        0x18502440010729ffd00b2840889a800000000000203effffb0dfffffefffd000
      ],
    freelyPackedNat%[
        0x3d0dc0935760472c7492d12f784809c51058c23c0000904c0,
        0x3831200100073dffc21b28408898c00000000000203effffa8b62e4fbdf55000
      ],
    freelyPackedNat%[
        0x3f07c39773e086ac5480b35f780008840cbfc20c0000904c8,
        0x18102000000729ffc18b2a608898800000000000203fffffe0962e4fadf57000
      ]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 val
genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26Val (i : Fin 316) : ℕ :=
  let block : Array (ℕ) :=
    if i.val < 160 then
      if i.val < 64 then
        if i.val < 32 then candidate27KernelGrouped20254Genus1Q26ValPart000
        else candidate27KernelGrouped20254Genus1Q26ValPart001
      else
        if i.val < 96 then candidate27KernelGrouped20254Genus1Q26ValPart002
        else
          if i.val < 128 then candidate27KernelGrouped20254Genus1Q26ValPart003
          else candidate27KernelGrouped20254Genus1Q26ValPart004
    else
      if i.val < 224 then
        if i.val < 192 then candidate27KernelGrouped20254Genus1Q26ValPart005
        else candidate27KernelGrouped20254Genus1Q26ValPart006
      else
        if i.val < 256 then candidate27KernelGrouped20254Genus1Q26ValPart007
        else
          if i.val < 288 then candidate27KernelGrouped20254Genus1Q26ValPart008
          else candidate27KernelGrouped20254Genus1Q26ValPart009
  block.getD (i.val % 32) 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 active
part 000 genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26ActivePart000 : Array (List (Fin 40)) :=
  #[[], [0, 7, 33], [0, 10, 33], [0, 7, 10, 33], [0, 18, 33], [0, 7, 18, 33],
    [0, 10, 18, 33], [0, 24, 33], [0, 7, 24, 33], [0, 10, 24, 33], [0, 18, 24, 33],
    [0, 27, 33], [0, 7, 27, 33], [0, 10, 27, 33], [0, 18, 27, 33], [0, 24, 27, 33],
    [0, 31, 33], [0, 7, 31, 33], [0, 10, 31, 33], [0, 18, 31, 33], [0, 24, 31, 33],
    [0, 27, 31, 33], [0, 33, 34], [0, 7, 33, 34], [0, 10, 33, 34], [0, 18, 33, 34],
    [0, 24, 33, 34], [0, 27, 33, 34], [0, 31, 33, 34], [0, 33, 37], [0, 7, 33, 37],
    [0, 10, 33, 37]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 active
part 001 genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26ActivePart001 : Array (List (Fin 40)) :=
  #[[0, 18, 33, 37], [0, 24, 33, 37], [0, 27, 33, 37], [0, 31, 33, 37], [0, 33, 34, 37],
    [0, 33, 36], [0, 7, 33, 36], [0, 10, 33, 36], [0, 18, 33, 36], [0, 24, 33, 36],
    [0, 27, 33, 36], [0, 31, 33, 36], [0, 33, 34, 36], [0, 33, 36, 37], [0, 33, 38],
    [0, 7, 33, 38], [0, 10, 33, 38], [0, 18, 33, 38], [0, 24, 33, 38], [0, 27, 33, 38],
    [0, 31, 33, 38], [0, 33, 34, 38], [0, 33, 37, 38], [0, 33, 36, 38], [0, 33, 35],
    [0, 7, 33, 35], [0, 10, 33, 35], [0, 18, 33, 35], [0, 24, 33, 35], [0, 27, 33, 35],
    [0, 31, 33, 35], [0, 33, 34, 35]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 active
part 002 genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26ActivePart002 : Array (List (Fin 40)) :=
  #[[0, 33, 35, 37], [0, 33, 35, 36], [0, 33, 35, 38], [0, 32, 33], [0, 7, 32, 33],
    [0, 10, 32, 33], [0, 18, 32, 33], [0, 24, 32, 33], [0, 27, 32, 33], [0, 31, 32, 33],
    [0, 32, 33, 34], [0, 32, 33, 37], [0, 32, 33, 36], [0, 32, 33, 38], [0, 32, 33, 35],
    [0, 17, 33], [0, 7, 17, 33], [0, 10, 17, 33], [0, 17, 18, 33], [0, 17, 24, 33],
    [0, 17, 27, 33], [0, 17, 31, 33], [0, 17, 33, 34], [0, 17, 33, 37], [0, 17, 33, 36],
    [0, 17, 33, 38], [0, 17, 33, 35], [0, 17, 32, 33], [2, 7, 33], [2, 10, 33],
    [2, 7, 10, 33], [2, 18, 33]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 active
part 003 genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26ActivePart003 : Array (List (Fin 40)) :=
  #[[2, 7, 18, 33], [2, 10, 18, 33], [2, 24, 33], [2, 7, 24, 33], [2, 10, 24, 33],
    [2, 18, 24, 33], [2, 19, 27, 33], [2, 7, 19, 27, 33], [2, 10, 19, 27, 33],
    [2, 18, 19, 27, 33], [2, 19, 24, 27, 33], [2, 21, 31, 33], [2, 7, 21, 31, 33],
    [2, 10, 21, 31, 33], [2, 18, 21, 31, 33], [2, 21, 24, 31, 33],
    [2, 19, 21, 27, 31, 33], [2, 22, 33, 37], [2, 7, 22, 33, 37], [2, 10, 22, 33, 37],
    [2, 18, 22, 33, 37], [2, 22, 24, 33, 37], [2, 19, 22, 27, 33, 37],
    [2, 21, 22, 31, 33, 37], [2, 29, 33, 36], [2, 7, 29, 33, 36], [2, 10, 29, 33, 36],
    [2, 18, 29, 33, 36], [2, 24, 29, 33, 36], [2, 19, 27, 29, 33, 36],
    [2, 21, 29, 31, 33, 36], [2, 22, 29, 33, 36, 37]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 active
part 004 genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26ActivePart004 : Array (List (Fin 40)) :=
  #[[2, 26, 33, 38], [2, 7, 26, 33, 38], [2, 10, 26, 33, 38], [2, 18, 26, 33, 38],
    [2, 24, 26, 33, 38], [2, 19, 26, 27, 33, 38], [2, 21, 26, 31, 33, 38],
    [2, 22, 26, 33, 37, 38], [2, 26, 29, 33, 36, 38], [2, 25, 33, 35], [2, 7, 25, 33, 35],
    [2, 10, 25, 33, 35], [2, 18, 25, 33, 35], [2, 24, 25, 33, 35],
    [2, 19, 25, 27, 33, 35], [2, 21, 25, 31, 33, 35], [2, 22, 25, 33, 35, 37],
    [2, 25, 29, 33, 35, 36], [2, 25, 26, 33, 35, 38], [2, 17, 20, 33], [2, 7, 17, 20, 33],
    [2, 10, 17, 20, 33], [2, 17, 18, 20, 33], [2, 17, 20, 24, 33],
    [2, 17, 19, 20, 27, 33], [2, 17, 20, 21, 31, 33], [2, 17, 20, 22, 33, 37],
    [2, 17, 20, 29, 33, 36], [2, 17, 20, 26, 33, 38], [2, 17, 20, 25, 33, 35],
    [2, 28, 33, 34], [2, 7, 28, 33, 34]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 active
part 005 genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26ActivePart005 : Array (List (Fin 40)) :=
  #[[2, 10, 28, 33, 34], [2, 18, 28, 33, 34], [2, 24, 28, 33, 34],
    [2, 19, 27, 28, 33, 34], [2, 21, 28, 31, 33, 34], [2, 22, 28, 33, 34, 37],
    [2, 28, 29, 33, 34, 36], [2, 26, 28, 33, 34, 38], [2, 25, 28, 33, 34, 35],
    [2, 17, 20, 28, 33, 34], [2, 30, 32, 33], [2, 7, 30, 32, 33], [2, 10, 30, 32, 33],
    [2, 18, 30, 32, 33], [2, 24, 30, 32, 33], [2, 19, 27, 30, 32, 33],
    [2, 21, 30, 31, 32, 33], [2, 22, 30, 32, 33, 37], [2, 29, 30, 32, 33, 36],
    [2, 26, 30, 32, 33, 38], [2, 25, 30, 32, 33, 35], [2, 17, 20, 30, 32, 33],
    [2, 28, 30, 32, 33, 34], [0, 33, 39], [0, 7, 33, 39], [0, 10, 33, 39],
    [0, 18, 33, 39], [0, 24, 33, 39], [0, 27, 33, 39], [0, 31, 33, 39], [0, 33, 34, 39],
    [0, 33, 37, 39]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 active
part 006 genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26ActivePart006 : Array (List (Fin 40)) :=
  #[[0, 33, 36, 39], [0, 33, 38, 39], [0, 33, 35, 39], [0, 32, 33, 39], [0, 17, 33, 39],
    [2, 23, 33, 39], [2, 7, 23, 33, 39], [2, 10, 23, 33, 39], [2, 18, 23, 33, 39],
    [2, 23, 24, 33, 39], [2, 19, 23, 27, 33, 39], [2, 21, 23, 31, 33, 39],
    [2, 22, 23, 33, 37, 39], [2, 23, 29, 33, 36, 39], [2, 23, 26, 33, 38, 39],
    [2, 23, 25, 33, 35, 39], [2, 17, 20, 23, 33, 39], [2, 23, 28, 33, 34, 39],
    [2, 23, 30, 32, 33, 39], [7, 14, 33], [10, 14, 33], [7, 10, 14, 33], [8, 14, 18, 33],
    [7, 8, 14, 18, 33], [8, 10, 14, 18, 33], [4, 14, 24, 33], [4, 7, 14, 24, 33],
    [4, 10, 14, 24, 33], [4, 8, 14, 18, 24, 33], [1, 14, 27, 33], [1, 7, 14, 27, 33],
    [1, 10, 14, 27, 33]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 active
part 007 genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26ActivePart007 : Array (List (Fin 40)) :=
  #[[1, 8, 14, 18, 27, 33], [1, 4, 14, 24, 27, 33], [3, 14, 31, 33], [3, 7, 14, 31, 33],
    [3, 10, 14, 31, 33], [3, 8, 14, 18, 31, 33], [3, 4, 14, 24, 31, 33],
    [1, 3, 14, 27, 31, 33], [9, 14, 33, 34], [7, 9, 14, 33, 34], [9, 10, 14, 33, 34],
    [8, 9, 14, 18, 33, 34], [4, 9, 14, 24, 33, 34], [1, 9, 14, 27, 33, 34],
    [3, 9, 14, 31, 33, 34], [11, 14, 33, 37], [7, 11, 14, 33, 37], [10, 11, 14, 33, 37],
    [8, 11, 14, 18, 33, 37], [4, 11, 14, 24, 33, 37], [1, 11, 14, 27, 33, 37],
    [3, 11, 14, 31, 33, 37], [9, 11, 14, 33, 34, 37], [6, 14, 33, 38], [6, 7, 14, 33, 38],
    [6, 10, 14, 33, 38], [6, 8, 14, 18, 33, 38], [4, 6, 14, 24, 33, 38],
    [1, 6, 14, 27, 33, 38], [3, 6, 14, 31, 33, 38], [6, 9, 14, 33, 34, 38],
    [6, 11, 14, 33, 37, 38]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 active
part 008 genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26ActivePart008 : Array (List (Fin 40)) :=
  #[[5, 14, 32, 33], [5, 7, 14, 32, 33], [5, 10, 14, 32, 33], [5, 8, 14, 18, 32, 33],
    [4, 5, 14, 24, 32, 33], [1, 5, 14, 27, 32, 33], [3, 5, 14, 31, 32, 33],
    [5, 9, 14, 32, 33, 34], [5, 11, 14, 32, 33, 37], [5, 6, 14, 32, 33, 38],
    [14, 15, 17, 33], [7, 14, 15, 17, 33], [10, 14, 15, 17, 33], [8, 14, 15, 17, 18, 33],
    [4, 14, 15, 17, 24, 33], [1, 14, 15, 17, 27, 33], [3, 14, 15, 17, 31, 33],
    [9, 14, 15, 17, 33, 34], [11, 14, 15, 17, 33, 37], [6, 14, 15, 17, 33, 38],
    [5, 14, 15, 17, 32, 33], [14, 16, 33, 36], [7, 14, 16, 33, 36], [10, 14, 16, 33, 36],
    [8, 14, 16, 18, 33, 36], [4, 14, 16, 24, 33, 36], [1, 14, 16, 27, 33, 36],
    [3, 14, 16, 31, 33, 36], [9, 14, 16, 33, 34, 36], [11, 14, 16, 33, 36, 37],
    [6, 14, 16, 33, 36, 38], [5, 14, 16, 32, 33, 36]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 active
part 009 genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26ActivePart009 : Array (List (Fin 40)) :=
  #[[14, 15, 16, 17, 33, 36], [13, 14, 33, 35], [7, 13, 14, 33, 35], [10, 13, 14, 33, 35],
    [8, 13, 14, 18, 33, 35], [4, 13, 14, 24, 33, 35], [1, 13, 14, 27, 33, 35],
    [3, 13, 14, 31, 33, 35], [9, 13, 14, 33, 34, 35], [11, 13, 14, 33, 35, 37],
    [6, 13, 14, 33, 35, 38], [5, 13, 14, 32, 33, 35], [13, 14, 15, 17, 33, 35],
    [13, 14, 16, 33, 35, 36], [12, 14, 33, 39], [7, 12, 14, 33, 39], [10, 12, 14, 33, 39],
    [8, 12, 14, 18, 33, 39], [4, 12, 14, 24, 33, 39], [1, 12, 14, 27, 33, 39],
    [3, 12, 14, 31, 33, 39], [9, 12, 14, 33, 34, 39], [11, 12, 14, 33, 37, 39],
    [6, 12, 14, 33, 38, 39], [5, 12, 14, 32, 33, 39], [12, 14, 15, 17, 33, 39],
    [12, 14, 16, 33, 36, 39], [12, 13, 14, 33, 35, 39]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 active
genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26Active (i : Fin 316) : List (Fin 40) :=
  let block : Array (List (Fin 40)) :=
    if i.val < 160 then
      if i.val < 64 then
        if i.val < 32 then candidate27KernelGrouped20254Genus1Q26ActivePart000
        else candidate27KernelGrouped20254Genus1Q26ActivePart001
      else
        if i.val < 96 then candidate27KernelGrouped20254Genus1Q26ActivePart002
        else
          if i.val < 128 then candidate27KernelGrouped20254Genus1Q26ActivePart003
          else candidate27KernelGrouped20254Genus1Q26ActivePart004
    else
      if i.val < 224 then
        if i.val < 192 then candidate27KernelGrouped20254Genus1Q26ActivePart005
        else candidate27KernelGrouped20254Genus1Q26ActivePart006
      else
        if i.val < 256 then candidate27KernelGrouped20254Genus1Q26ActivePart007
        else
          if i.val < 288 then candidate27KernelGrouped20254Genus1Q26ActivePart008
          else candidate27KernelGrouped20254Genus1Q26ActivePart009
  block.getD (i.val % 32) []

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26
coverage check genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26CoverageCheck (i : Fin 316) : Bool :=
  (candidate27KernelGrouped20254Genus1Q26Val i &&&
      groupedKernelUnion candidate27KernelGrouped20254Genus1Q26Cols
        (candidate27KernelGrouped20254Genus1Q26Active i)) ==
    candidate27KernelGrouped20254Genus1Q26Val i
private theorem candidate27KernelGrouped20254Genus1Q26CoverageTile0 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26CoverageCheck 4 0 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26CoverageTile1 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26CoverageCheck 4 16 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26CoverageTile2 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26CoverageCheck 4 32 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26CoverageTile3 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26CoverageCheck 4 48 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26CoverageTile4 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26CoverageCheck 4 64 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26CoverageTile5 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26CoverageCheck 4 80 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26CoverageTile6 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26CoverageCheck 4 96 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26CoverageTile7 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26CoverageCheck 4 112 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26CoverageTile8 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26CoverageCheck 4 128 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26CoverageTile9 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26CoverageCheck 4 144 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26CoverageTile10 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26CoverageCheck 4 160 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26CoverageTile11 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26CoverageCheck 4 176 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26CoverageTile12 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26CoverageCheck 4 192 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26CoverageTile13 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26CoverageCheck 4 208 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26CoverageTile14 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26CoverageCheck 4 224 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26CoverageTile15 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26CoverageCheck 4 240 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26CoverageTile16 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26CoverageCheck 4 256 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26CoverageTile17 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26CoverageCheck 4 272 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26CoverageTile18 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26CoverageCheck 4 288 = true := by
  decide +kernel
private theorem candidate27KernelGrouped20254Genus1Q26CoverageTile19 :
    finiteBoolTile candidate27KernelGrouped20254Genus1Q26CoverageCheck 4 304 = true := by
  decide +kernel
theorem candidate27KernelGrouped20254Genus1Q26CoverageAll (i : Fin 316) :
    candidate27KernelGrouped20254Genus1Q26CoverageCheck i = true :=
  by
  apply
    forall_fin_of_bool_tiles (p := candidate27KernelGrouped20254Genus1Q26CoverageCheck)
      (depth := 4) (count := 20) (by decide)
  intro t
  fin_cases t
  · exact candidate27KernelGrouped20254Genus1Q26CoverageTile0
  · exact candidate27KernelGrouped20254Genus1Q26CoverageTile1
  · exact candidate27KernelGrouped20254Genus1Q26CoverageTile2
  · exact candidate27KernelGrouped20254Genus1Q26CoverageTile3
  · exact candidate27KernelGrouped20254Genus1Q26CoverageTile4
  · exact candidate27KernelGrouped20254Genus1Q26CoverageTile5
  · exact candidate27KernelGrouped20254Genus1Q26CoverageTile6
  · exact candidate27KernelGrouped20254Genus1Q26CoverageTile7
  · exact candidate27KernelGrouped20254Genus1Q26CoverageTile8
  · exact candidate27KernelGrouped20254Genus1Q26CoverageTile9
  · exact candidate27KernelGrouped20254Genus1Q26CoverageTile10
  · exact candidate27KernelGrouped20254Genus1Q26CoverageTile11
  · exact candidate27KernelGrouped20254Genus1Q26CoverageTile12
  · exact candidate27KernelGrouped20254Genus1Q26CoverageTile13
  · exact candidate27KernelGrouped20254Genus1Q26CoverageTile14
  · exact candidate27KernelGrouped20254Genus1Q26CoverageTile15
  · exact candidate27KernelGrouped20254Genus1Q26CoverageTile16
  · exact candidate27KernelGrouped20254Genus1Q26CoverageTile17
  · exact candidate27KernelGrouped20254Genus1Q26CoverageTile18
  · exact candidate27KernelGrouped20254Genus1Q26CoverageTile19

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 m
genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26M :
    GroupedKernelMasks candidate27KernelGrouped20254Genus1Q26K 316
    where
  mask := candidate27KernelGrouped20254Genus1Q26Val
  active := candidate27KernelGrouped20254Genus1Q26Active
  covered i := beq_iff_eq.mp (candidate27KernelGrouped20254Genus1Q26CoverageAll i)

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 words
genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26Words (j : ℕ) : ℕ :=
  (#[freelyPackedNat%[0x141351c0,
            0x000340007b50000d800001d5668e00001a0003da80006c00000eab3008000001],
          freelyPackedNat%[0x3f6490,
            0xf2e000005c0c0f400000880000c4000004228268607a00000440000620000021],
          freelyPackedNat%[0x29880004,
            0x90000000c1000fc000000001b4f69c0022e007ec921e000000000da7b4e00117],
          freelyPackedNat%[0x7d000012,
            0x199b99de000041e40006abe800000609404531000092000000182001f8304a02],
          freelyPackedNat%[0x2e0860,
            0x0000005c55000b0782203001704300000002e2a8024333733bc000083c8000d5],
          freelyPackedNat%[0xa5b2f,
            0x09637400008fbb801317c80000d9784b1ba000047ddc0098be40000160f04406],
          freelyPackedNat%[0x8d40400e,
            0xb0044db6f55f858083e06800b600000005e0014afc2c041f034005b00000002f],
          freelyPackedNat%[0xa41,
            0x7000007448002f4003216800000000002771a80801d60089b6dea0000000013b],
          freelyPackedNat%[0x95b8000e,
            0xc7fb4e600000000011b854adc000763fda730001482e00000e890005e800642d],
          freelyPackedNat%[0x980000b,
            0xe000008a390795c6e000004c00005f00000451c83cae3700000000000002370a],
          freelyPackedNat%[0xf800823,
            0x35b816180000458000081cca52e77f000010c000022c000040e652973bf80000],
          freelyPackedNat%[0x724e8000,
            0x06e420010b004a9da000000000002b0408e1f0010466b7028000000001582047],
          freelyPackedNat%[0x13800683,
            0xb2a00000000002048c30009c00341d95000e49d00000dc840021600953b40000],
          freelyPackedNat%[0x6a439e40,
            0x08300000009b80250de8ab521cf2004180000004dc0128000000000040918600],
          freelyPackedNat%[0x3de200,
            0x01c2f0281d0000094580000c6200000e178140e800004a2c000063100001bd15],
          freelyPackedNat%[0x5800004,
            0xc0e00174300000239257a360012f8000000007bc40011c92bd1b00097c000000],
          freelyPackedNat%[0x7c002333,
            0x67435a4edf004500000003e0011903878b40b00000981c002e860000001c3c5a],
          freelyPackedNat%[0x610a8880,
            0x00c800b2091180000000030854440006400590488e6ce86b49dbe008a0000000],
          freelyPackedNat%[0xae4010,
            0xd7480001238280268007dc74000086ba4000091c140134003ee3a00000000000],
          freelyPackedNat%[0x40a44e,
            0x18947800000000000001593c9c0e000686c015c8000000000ac9e4e070003436],
          freelyPackedNat%[0x144000,
            0x01300000465d9002a3500001ca00004d4000081489c3128f00000e5000026a00],
          freelyPackedNat%[0x823c4012,
            0xd7e4b9ae0000000011171411e20096bf25cd7288000026000008cbb200546a00],
          freelyPackedNat%[0x49800,
            0x000028960028000841b0000024c000000144b0014000420d80000000000222e2],
          freelyPackedNat%[0x210007,
            0xf458018600000004e000000068081d890a8c3000000027000000034040ec4854],
          freelyPackedNat%[0x60004a0,
            0x001000a6c110000003f57800009665a7c000042000fe8b002bc00004b32d3e00],
          freelyPackedNat%[0x439f8b89,
            0x363ad000690000000a20021cfc5c49b1c920c0009400020014d8220000007e49],
          freelyPackedNat%[0x2c2f0001,
            0x401874620000000004a1c16178000a00c3a310000000005a000d200000014400],
          freelyPackedNat%[0x155700,
            0x0561b914003500134d1440000000002b0dc8a001a8009a68a200000000009438],
          freelyPackedNat%[0x240007,
            0x03ca9c000000000862c000f00022000185c002aae00043160007800110000c2e],
          550112141926085745014194920107126958355885404583638594805736365331499619527369,
          freelyPackedNat%[0x1220,
            0x042aa58a6b302b800730000000910021552c53598098070e078005a5d02c6000],
          freelyPackedNat%[0x32800b6b,
            0xf000580004000f85e0d00000525b5f8002c00020007c2f06800002957000e600],
          646835893758333731020974691652707628317159916825277439007988905511281584767139,
          freelyPackedNat%[0x4c348000,
            0x0001e8000000218c68c52a60880000000320000000b2c2048a84644000000019],
          freelyPackedNat%[0x640,
            0x0168e8004800000a4bd0b8000032000b474006900000003d00000004318d18a5],
          freelyPackedNat%[0x5819c007,
            0x8001740097671d00000542c0ce003c000ba004bb38e800002a09000001497a17],
          freelyPackedNat%[0x38a0c000,
            0x0000009c000700000000d0006c2b0093d724e000380000000680036158049eb9],
          freelyPackedNat%[0x98e4000,
            0xf0015d7c370000000005b22536ca001bcbc71418000000002d9129b65000de5e],
          freelyPackedNat%[0x4000132c,
            0x6002a94c0046800ec0030a000099630008a131c8001e002baf86e00000000045],
          freelyPackedNat%[0x5d800800,
            0x00a8986a0000000004628aec0040000544c3500000000055298008d001d80061],
          freelyPackedNat%[0x2b2dc200,
            0x5591894872002759066410000000002c8c4a4390013ac8332080000000008c51],
          freelyPackedNat%[0x4f000be0,
            0x047a04d000001f08e000f80000002080066565b8400a470007c0000001040033],
          freelyPackedNat%[0xd828004,
            0xb0000024506000000420006c14005ab30009e0017c008f409a000003e2d59800],
          freelyPackedNat%[0x50800000,
            0x04e33cc87d3baac0000002840000002719e643e9dc960000048a0c0000008400],
          freelyPackedNat%[0x310002,
            0x80c0002200000849a3d00001880014060001100000424d6980000d3558000000],
          freelyPackedNat%[0x800000,
            0x175498000071800013900001e71884baa4c000038c00009c80000f38c4247a00]] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 20254 genus 1 q 26 id
genus certificate.
-/
def candidate27KernelGrouped20254Genus1Q26Id (j : Fin 1472) : Fin 316 :=
  ⟨(((candidate27KernelGrouped20254Genus1Q26Words (j.val / 32)) >>> (9 * (j.val % 32))) %
        512) %
      316,
    Nat.mod_lt _ (by decide)⟩

end Freely290
