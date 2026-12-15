/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped2130Genus1Classes
public import LeanPool.Freely290.Candidate27KernelGrouped2130Genus1FrameData
public import LeanPool.Freely290.GroupedFrameKernels
public import LeanPool.Freely290.CompactGroupedCosetTransfer

/-! # Candidate 27 kernel grouped 2130 genus 1 q6 data

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the candidate 27 kernel grouped 2130 genus 1 q 6 n genus
certificate.
-/
def candidate27KernelGrouped2130Genus1Q6N (i : Fin 14) : Fin 3 → ℤ :=
  (#[![0, 0, 0], ![3, 3, 0], ![0, 4, 4], ![1, 2, 4], ![0, 3, 0], ![3, 0, 4], ![0, 0, 4],
          ![3, 0, 0], ![1, 0, 0], ![4, 0, 0], ![4, 2, 4], ![4, 5, 4], ![0, 3, 4],
          ![4, 3, 0]] :
        Array (Fin 3 → ℤ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 2130 genus 1 q 6 w genus
certificate.
-/
def candidate27KernelGrouped2130Genus1Q6W (i : Fin 209) : Fin 3 → ℤ :=
  (#[![0, 0, 0], ![0, 0, 0], ![0, 3, 3], ![0, 2, 2], ![3, 5, 5], ![0, 3, 3], ![0, 3, 3],
          ![3, 5, 5], ![4, 4, 4], ![0, 0, 0], ![3, 3, 3], ![0, 0, 0], ![2, 5, 5],
          ![3, 3, 3], ![2, 5, 3], ![0, 3, 0], ![2, 5, 2], ![4, 5, 3], ![2, 1, 0],
          ![0, 2, 2], ![0, 0, 0], ![0, 3, 3], ![0, 4, 4], ![0, 2, 2], ![4, 4, 4],
          ![3, 1, 1], ![0, 3, 0], ![0, 0, 0], ![4, 4, 0], ![0, 0, 0], ![1, 5, 3],
          ![2, 1, 0], ![2, 2, 2], ![3, 3, 3], ![3, 1, 1], ![0, 0, 0], ![3, 5, 5],
          ![0, 3, 0], ![2, 4, 0], ![0, 2, 2], ![4, 4, 0], ![0, 3, 0], ![0, 5, 5],
          ![0, 0, 0], ![0, 0, 0], ![3, 3, 3], ![4, 5, 0], ![0, 0, 0], ![0, 3, 3],
          ![4, 2, 0], ![4, 1, 1], ![4, 4, 4], ![0, 0, 0], ![0, 3, 3], ![0, 4, 4],
          ![0, 0, 0], ![3, 3, 3], ![2, 5, 3], ![4, 2, 0], ![3, 3, 3], ![1, 1, 3],
          ![4, 4, 0], ![0, 3, 3], ![0, 3, 3], ![4, 1, 4], ![0, 1, 1], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 2, 2], ![0, 3, 3], ![0, 0, 0], ![4, 1, 1],
          ![4, 4, 4], ![0, 2, 2], ![3, 1, 1], ![0, 0, 0], ![5, 5, 3], ![4, 5, 3],
          ![0, 0, 0], ![3, 3, 3], ![0, 0, 0], ![0, 3, 3], ![3, 1, 1], ![3, 3, 3],
          ![2, 2, 0], ![4, 1, 1], ![0, 0, 0], ![4, 4, 4], ![0, 3, 0], ![2, 1, 3],
          ![0, 5, 2], ![0, 0, 0], ![0, 0, 0], ![4, 4, 4], ![3, 3, 3], ![4, 5, 3],
          ![0, 0, 0], ![4, 1, 4], ![2, 4, 0], ![0, 3, 3], ![0, 2, 2], ![0, 4, 4],
          ![3, 1, 1], ![3, 3, 3], ![3, 3, 3], ![0, 3, 3], ![0, 0, 0], ![0, 3, 3],
          ![3, 3, 3], ![0, 3, 0], ![4, 4, 0], ![0, 4, 4], ![0, 3, 3], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 3, 3], ![3, 3, 3], ![0, 2, 2], ![0, 0, 0], ![3, 3, 3], ![0, 0, 0],
          ![3, 3, 3], ![0, 3, 3], ![0, 0, 0], ![0, 3, 3], ![0, 0, 0], ![3, 3, 3],
          ![3, 3, 3], ![0, 0, 0], ![0, 3, 3], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![3, 3, 3], ![0, 0, 0], ![0, 3, 3], ![0, 3, 3], ![2, 2, 2],
          ![3, 3, 3], ![3, 1, 1], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![4, 4, 4], ![0, 0, 0], ![2, 2, 2], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![3, 3, 3], ![4, 4, 0], ![0, 3, 3], ![0, 2, 2], ![0, 3, 3], ![0, 0, 0],
          ![4, 4, 4], ![2, 2, 2], ![1, 1, 1], ![3, 3, 3], ![0, 2, 2], ![3, 1, 1],
          ![0, 5, 2], ![0, 4, 4], ![3, 3, 3], ![2, 2, 2], ![2, 2, 2], ![2, 5, 5],
          ![2, 5, 5], ![2, 2, 2], ![0, 3, 0], ![0, 5, 2], ![4, 2, 0], ![0, 3, 0],
          ![3, 3, 3], ![0, 0, 0], ![0, 0, 0], ![3, 3, 3], ![4, 1, 4], ![2, 2, 2],
          ![3, 3, 3], ![3, 1, 1], ![0, 0, 0], ![0, 0, 0], ![0, 2, 2], ![0, 0, 0],
          ![5, 1, 3], ![4, 4, 0], ![2, 5, 0], ![4, 1, 3], ![0, 3, 3], ![4, 1, 1],
          ![4, 4, 4], ![4, 1, 1], ![0, 3, 3], ![2, 5, 5], ![0, 0, 0], ![4, 4, 4],
          ![2, 5, 5], ![0, 3, 3], ![2, 2, 2], ![2, 1, 0]] :
        Array (Fin 3 → ℤ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 2130 genus 1 q 6 labels
part 0 genus certificate.
-/
def candidate27KernelGrouped2130Genus1Q6LabelsPart0 : Array ℕ :=
  #[0, 0, 1, 2, 3, 4, 4, 5, 6, 0, 7, 0, 8, 7, 8, 7, 8, 8, 8, 9, 0, 7, 9, 9, 9, 8, 7, 0, 9,
    0, 8, 8, 9, 7, 8, 0, 8, 7, 9, 9, 9, 7, 8, 0, 0, 7, 8, 0, 7, 9, 8, 9, 0, 7, 9, 0, 7, 8,
    9, 7, 8, 9, 7, 7]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 2130 genus 1 q 6 labels
part 1 genus certificate.
-/
def candidate27KernelGrouped2130Genus1Q6LabelsPart1 : Array ℕ :=
  #[8, 8, 0, 0, 0, 9, 7, 0, 8, 9, 10, 11, 0, 11, 8, 0, 4, 0, 7, 8, 7, 9, 8, 0, 9, 7, 8, 8,
    0, 0, 10, 7, 11, 0, 8, 9, 7, 6, 9, 11, 4, 4, 4, 0, 7, 4, 4, 10, 10, 4, 0, 0, 0, 0, 0,
    0, 0, 4, 4, 10, 0, 4, 0, 4]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 2130 genus 1 q 6 labels
part 2 genus certificate.
-/
def candidate27KernelGrouped2130Genus1Q6LabelsPart2 : Array ℕ :=
  #[4, 0, 4, 0, 4, 4, 0, 4, 0, 0, 0, 0, 4, 0, 4, 4, 6, 4, 11, 0, 0, 0, 0, 6, 0, 6, 0, 0,
    0, 4, 6, 4, 6, 4, 0, 6, 6, 12, 7, 6, 12, 13, 9, 4, 6, 10, 13, 13, 10, 7, 5, 6, 4, 4,
    0, 0, 4, 12, 6, 7, 5, 0, 0, 6]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 2130 genus 1 q 6 labels
part 3 genus certificate.
-/
def candidate27KernelGrouped2130Genus1Q6LabelsPart3 : Array ℕ :=
  #[0, 5, 6, 12, 5, 7, 13, 10, 13, 7, 5, 0, 6, 12, 4, 6, 5]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 2130 genus 1 q 6 labels
genus certificate.
-/
def candidate27KernelGrouped2130Genus1Q6Labels (j : ℕ) : ℕ :=
  let part :=
    match j / 64 with
    | 0 => candidate27KernelGrouped2130Genus1Q6LabelsPart0
    | 1 => candidate27KernelGrouped2130Genus1Q6LabelsPart1
    | 2 => candidate27KernelGrouped2130Genus1Q6LabelsPart2
    | 3 => candidate27KernelGrouped2130Genus1Q6LabelsPart3
    | _ => #[]
  part.getD (j % 64) 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 2130 genus 1 q 6 kind
genus certificate.
-/
def candidate27KernelGrouped2130Genus1Q6Kind (i : Fin 209) : Fin 14 :=
  ⟨candidate27KernelGrouped2130Genus1Q6Labels i.val % 14, Nat.mod_lt _ (by decide)⟩

/-- The residue or lattice data checked by the candidate 27 kernel grouped 2130 genus 1 q 6 cols
genus certificate.
-/
def candidate27KernelGrouped2130Genus1Q6Cols (i : Fin 14) : ℕ :=
  (#[0x80160c000041d782f4a51fc08023082909c0090980828100a03, 0x4, 0x8, 0x10,
          0x400001300802a002d0b5a6026700000100000000000000000060,
          0x10412100400000000000000000000000000000000000000000080,
          0x9004840810994281000000000020000000000000000000000100,
          0x22008020040000000000000101082140040c92122220420a400,
          0x40c48410312044414c2075000, 0x400000000000000004801200220244a01c111c80000,
          0x80000120000000000008018000400004000000000000000000,
          0x4000000000081000028000000000000000000,
          0x2008020001200000000000000000000000000000000000000000,
          0x1400000c2000000000000000000000000000000000000000000] :
        Array (ℕ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 2130 genus 1 q 6 k genus
certificate.
-/
def candidate27KernelGrouped2130Genus1Q6K :
    GroupedFrameKernels 6 14 candidate27KernelGrouped2130Genus1Frames
    where
  normal := candidate27KernelGrouped2130Genus1Q6N
  weight := candidate27KernelGrouped2130Genus1Q6W
  kind := candidate27KernelGrouped2130Genus1Q6Kind
  column := candidate27KernelGrouped2130Genus1Q6Cols
  member := by decide +kernel
  factor := by decide +kernel

/-- The residue or lattice data checked by the candidate 27 kernel grouped 2130 genus 1 q 6 val
genus certificate.
-/
def candidate27KernelGrouped2130Genus1Q6Val (i : Fin 31) : ℕ :=
  (#[0x0, 0x80160c000041d782f4a51fc08023082909c0090980828100a0f,
          0x80160c004041d782f4a51fc084a31a292bc24da99c939d80a07,
          0x80160c004041d782f4a51fc084a31a292bc24da99c939d80a0f,
          0x88160c120041d782f4a59fd88027082949c0090980828100a07,
          0x88160c120041d782f4a59fd88027082949c0090980828100a0f,
          0x88160c124041d782f4a59fd884a71a296bc24da99c939d80a07,
          0xa2168c200441d782f4a51fc1812b29690dcc9b1ba2a2c30ae0b,
          0xa2168c204441d782f4a51fc185ebffed3fffffffffffffffe03,
          0xa2168c204441d782f4a51fc185ebffed3fffffffffffffffe0b,
          0xaa168c320441d782f4a59fd9812f29694dcc9b1ba2a2c30ae13,
          0xaa168c320441d782f4a59fd9812f29694dcc9b1ba2a2c30ae1b,
          0xaa168c324441d782f4a59fd985efffed7fffffffffffffffe13,
          0x480161f00806bd7afffff7fe6f023083909c0090980828100a6b,
          0x488161f12806bd7effffffffef837083bc9c0090980828100a63,
          0x488161f12806bd7effffffffef837083bc9c0090980828100a6b,
          0x494161f0ce06bd7afffff7fe6f4a31a392bc24da99c939d80a63,
          0x494161f0ce06bd7afffff7fe6f4a31a392bc24da99c939d80a6b,
          0x49c161f1ee06bd7effffffffefcb71a3bebc24da99c939d80a63,
          0x9805e4c8109d5ff92f4a51fc08223082909c0090980828100b07,
          0x9805e4c8109d5ff92f4a51fc08223082909c0090980828100b0f,
          0x9805e4c8149d5ff92f4a51fc086a31a292bc24da99c939d80b07,
          0x9885e4c9309d5ff92f4a59fd88227082949c0090980828100b07,
          0xf80de7f819bffffbfffff7fe6f223083909c0090980828100b63,
          0xf80de7f819bffffbfffff7fe6f223083909c0090980828100b6b,
          0xf88de7f939bfffffffffffffefa37083bc9c0090980828100b63,
          0xf94de7f8dfbffffbfffff7fe6f6a31a392bc24da99c939d80b63,
          0x19e37fcce10dd5ff92f4a51fc1832b29690dcc9b1ba2a2c30af83,
          0x19e37fcce10dd5ff92f4a51fc1832b29690dcc9b1ba2a2c30af8b,
          0x19e37fcce14dd5ff92f4a51fc187ebffed3ffffffffffffffff83,
          0x19eb7fccf30dd5ff92f4a59fd9832f29694dcc9b1ba2a2c30af93] :
        Array (ℕ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 2130 genus 1 q 6 active
genus certificate.
-/
def candidate27KernelGrouped2130Genus1Q6Active (i : Fin 31) : List (Fin 14) :=
  (#[[], [0, 1, 2], [0, 1, 9], [0, 1, 2, 9], [0, 1, 10], [0, 1, 2, 10], [0, 1, 9, 10],
          [0, 2, 7], [0, 7, 8, 9], [0, 2, 7, 8, 9], [0, 3, 7, 10], [0, 2, 3, 7, 10],
          [0, 3, 7, 8, 9, 10], [0, 2, 4], [0, 4, 10, 11], [0, 2, 4, 10, 11],
          [0, 4, 9, 13], [0, 2, 4, 9, 13], [0, 4, 9, 10, 11, 13], [0, 1, 6], [0, 1, 2, 6],
          [0, 1, 6, 9], [0, 1, 6, 10], [0, 4, 6, 12], [0, 2, 4, 6, 12],
          [0, 4, 6, 10, 11, 12], [0, 4, 6, 9, 12, 13], [0, 5, 6, 7], [0, 2, 5, 6, 7],
          [0, 5, 6, 7, 8, 9], [0, 3, 5, 6, 7, 10]] :
        Array (List (Fin 14))).getD
    i.val []

/-- The residue or lattice data checked by the candidate 27 kernel grouped 2130 genus 1 q 6 m genus
certificate.
-/
def candidate27KernelGrouped2130Genus1Q6M :
    GroupedKernelMasks candidate27KernelGrouped2130Genus1Q6K 31
    where
  mask := candidate27KernelGrouped2130Genus1Q6Val
  active := candidate27KernelGrouped2130Genus1Q6Active
  covered := by decide +kernel

/-- The residue or lattice data checked by the candidate 27 kernel grouped 2130 genus 1 q 6 words
genus certificate.
-/
def candidate27KernelGrouped2130Genus1Q6Words (j : ℕ) : ℕ :=
  (#[452580604884289150667459697575362549234062624833,
          1160387394164938761615807932874747813486559373228,
          15521792333475208785682194597052501220707716512,
          93598779112648681775517422582321443767413478419,
          868016392930535507397684347789031711684998268962,
          229214054014438882743332182206516634214136311813,
          2190567667127546060903979394302393] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 2130 genus 1 q 6 at genus
certificate.
-/
def candidate27KernelGrouped2130Genus1Q6At (n : ℕ) : Fin 31 :=
  ⟨(((candidate27KernelGrouped2130Genus1Q6Words (n / 32)) >>> (5 * (n % 32))) % 32) % 31,
    Nat.mod_lt _ (by decide)⟩

/-- The residue or lattice data checked by the candidate 27 kernel grouped 2130 genus 1 q 6 id genus
certificate.
-/
def candidate27KernelGrouped2130Genus1Q6Id (v : Fin 3 → Fin 6) : Fin 31 :=
  candidate27KernelGrouped2130Genus1Q6At (36 * (v 0).val + 6 * (v 1).val + (v 2).val)

end Freely290
