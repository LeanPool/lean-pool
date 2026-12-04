/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27KernelGrouped5278Genus1Classes
public import LeanPool.Freely290.Candidate27KernelGrouped5278Genus1FrameData
public import LeanPool.Freely290.GroupedFrameKernels
public import LeanPool.Freely290.CompactGroupedCosetTransfer
public import LeanPool.Freely290.GroupedKernelLabelPlanes
public import LeanPool.Freely290.TiledFiniteBool

/-! # Candidate 27 kernel grouped 5278 genus 1 q29 data

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 n genus
certificate.
-/
def candidate27KernelGrouped5278Genus1Q29N (i : Fin 31) : Fin 3 → ℤ :=
  (#[![0, 0, 0], ![1, 12, 9], ![1, 3, 21], ![1, 13, 15], ![1, 14, 3], ![1, 6, 16],
          ![1, 2, 1], ![1, 1, 26], ![0, 1, 14], ![1, 10, 9], ![1, 5, 21], ![1, 15, 25],
          ![1, 9, 14], ![1, 14, 4], ![1, 0, 27], ![1, 12, 14], ![1, 27, 23], ![0, 1, 7],
          ![1, 17, 5], ![1, 27, 25], ![1, 10, 1], ![1, 6, 26], ![1, 1, 27], ![1, 2, 15],
          ![1, 17, 7], ![1, 0, 5], ![1, 5, 0], ![1, 13, 0], ![1, 9, 4], ![1, 3, 16],
          ![1, 15, 3]] :
        Array (Fin 3 → ℤ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 w genus
certificate.
-/
def candidate27KernelGrouped5278Genus1Q29W (i : Fin 119) : Fin 3 → ℤ :=
  (#[![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![13, 24, 28], ![13, 24, 28], ![17, 25, 11],
          ![16, 1, 25], ![6, 20, 7], ![16, 1, 25], ![2, 18, 8], ![27, 24, 9], ![22, 5, 9],
          ![22, 5, 9], ![11, 27, 17], ![7, 12, 2], ![10, 6, 14], ![17, 22, 13],
          ![5, 13, 6], ![24, 21, 28], ![27, 13, 13], ![6, 27, 7], ![6, 27, 7],
          ![26, 4, 19], ![23, 18, 18], ![6, 11, 4], ![12, 4, 18], ![15, 21, 3],
          ![11, 10, 24], ![20, 23, 24], ![18, 23, 22], ![16, 19, 2], ![25, 26, 26],
          ![20, 23, 2], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![21, 5, 28], ![22, 21, 5], ![17, 16, 18], ![18, 19, 5],
          ![25, 16, 26], ![9, 3, 15], ![21, 5, 28], ![17, 16, 18], ![20, 23, 2],
          ![9, 3, 15], ![18, 19, 5], ![16, 1, 25], ![9, 24, 17], ![16, 26, 25],
          ![3, 24, 24], ![18, 23, 22], ![19, 3, 28], ![19, 3, 28], ![14, 8, 26],
          ![22, 21, 5], ![7, 21, 4], ![5, 14, 14], ![22, 8, 25], ![23, 4, 12],
          ![19, 14, 1], ![7, 5, 28], ![28, 10, 2], ![18, 16, 6], ![15, 10, 16],
          ![23, 26, 14], ![14, 8, 26], ![18, 2, 21], ![22, 12, 16], ![10, 26, 1],
          ![10, 14, 2], ![20, 18, 24], ![25, 17, 6], ![9, 24, 17], ![26, 9, 27],
          ![24, 21, 28], ![19, 14, 1], ![3, 1, 19], ![23, 18, 18], ![6, 11, 4],
          ![16, 19, 2], ![28, 19, 8], ![28, 14, 12], ![28, 14, 12], ![3, 8, 25],
          ![0, 0, 0]] :
        Array (Fin 3 → ℤ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 labels
part 0 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29LabelsPart0 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
    22, 23, 24, 25, 26, 27, 28, 29, 30, 0]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 labels
part 1 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29LabelsPart1 : Array ℕ :=
  #[0, 0, 0, 0, 0, 23, 13, 12, 11, 15, 26, 3, 5, 14, 20, 25, 22, 4, 27, 16, 6, 28, 21, 24,
    7, 17, 5, 21, 6, 2, 7, 4, 25, 28, 17, 16, 24, 10, 19, 20, 3, 14, 22, 22, 24, 16, 14,
    28, 4, 21, 27, 6, 27, 17, 0]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 labels
genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29Labels (j : ℕ) : ℕ :=
  let part :=
    match j / 64 with
    | 0 => candidate27KernelGrouped5278Genus1Q29LabelsPart0
    | 1 => candidate27KernelGrouped5278Genus1Q29LabelsPart1
    | _ => #[]
  part.getD (j % 64) 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 kind
genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29Kind (i : Fin 119) : Fin 31 :=
  ⟨candidate27KernelGrouped5278Genus1Q29Labels i.val % 31, Nat.mod_lt _ (by decide)⟩

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 cols
genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29Cols (i : Fin 31) : ℕ :=
  (#[0x4000000000001f80000001ffffffff, 0x200000000, 0x200000000000000400000000,
          0x100000008000000000800000000, 0x10000800200000000001000000000,
          0x40010000000002000000000, 0x80000101000000000004000000000,
          0x410000000000008000000000, 0x10000000000, 0x20000000000,
          0x20000000000000040000000000, 0x1000000080000000000, 0x800000100000000000,
          0x400000200000000000, 0x4200000020000000400000000000, 0x2000000800000000000,
          0x2008000800000001000000000000, 0x200004020000000002000000000000,
          0x4000000000000, 0x40000000000008000000000000, 0x80000040000010000000000000,
          0x20000084000000020000000000000, 0xc00000100000040000000000000,
          0x200080000000000000, 0x1010008000000100000000000000,
          0x1000080000200000000000000, 0x4000400000000000000,
          0x140000000400000800000000000000, 0x8002002000001000000000000000,
          0x2000000000000000, 0x4000000000000000] :
        Array (ℕ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 tag
planes genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29TagPlanes : BitPlane.Words :=
  [0x3601454f449b602aaaaaaa00000000, 0x1c4f6071152f204ccccccc00000000,
    0xbce82dd7372e070f0f0f000000000, 0x14d23300a4a7c07f00ff0000000000,
    0x36bcdf0aedc4207fff000000000000]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 factor
check genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29FactorCheck (i : Fin 119) : Bool :=
  decide
    (∀ a b : Fin 3,
      candidate27KernelGrouped5278Genus1Frames i a b % (29 : ℤ) =
        (candidate27KernelGrouped5278Genus1Q29W i a *
            candidate27KernelGrouped5278Genus1Q29N
              (candidate27KernelGrouped5278Genus1Q29Kind i) b) %
          (29 : ℤ))
private theorem candidate27KernelGrouped5278Genus1Q29FactorTile0 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29FactorCheck 3 0 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29FactorTile1 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29FactorCheck 3 8 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29FactorTile2 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29FactorCheck 3 16 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29FactorTile3 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29FactorCheck 3 24 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29FactorTile4 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29FactorCheck 3 32 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29FactorTile5 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29FactorCheck 3 40 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29FactorTile6 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29FactorCheck 3 48 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29FactorTile7 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29FactorCheck 3 56 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29FactorTile8 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29FactorCheck 3 64 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29FactorTile9 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29FactorCheck 3 72 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29FactorTile10 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29FactorCheck 3 80 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29FactorTile11 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29FactorCheck 3 88 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29FactorTile12 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29FactorCheck 3 96 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29FactorTile13 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29FactorCheck 3 104 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29FactorTile14 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29FactorCheck 3 112 = true := by
  decide +kernel
theorem candidate27KernelGrouped5278Genus1Q29FactorAll (i : Fin 119) :
    candidate27KernelGrouped5278Genus1Q29FactorCheck i = true :=
  by
  apply
    forall_fin_of_bool_tiles (p := candidate27KernelGrouped5278Genus1Q29FactorCheck)
      (depth := 3) (count := 15) (by decide)
  intro t
  fin_cases t
  · exact candidate27KernelGrouped5278Genus1Q29FactorTile0
  · exact candidate27KernelGrouped5278Genus1Q29FactorTile1
  · exact candidate27KernelGrouped5278Genus1Q29FactorTile2
  · exact candidate27KernelGrouped5278Genus1Q29FactorTile3
  · exact candidate27KernelGrouped5278Genus1Q29FactorTile4
  · exact candidate27KernelGrouped5278Genus1Q29FactorTile5
  · exact candidate27KernelGrouped5278Genus1Q29FactorTile6
  · exact candidate27KernelGrouped5278Genus1Q29FactorTile7
  · exact candidate27KernelGrouped5278Genus1Q29FactorTile8
  · exact candidate27KernelGrouped5278Genus1Q29FactorTile9
  · exact candidate27KernelGrouped5278Genus1Q29FactorTile10
  · exact candidate27KernelGrouped5278Genus1Q29FactorTile11
  · exact candidate27KernelGrouped5278Genus1Q29FactorTile12
  · exact candidate27KernelGrouped5278Genus1Q29FactorTile13
  · exact candidate27KernelGrouped5278Genus1Q29FactorTile14

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 k genus
certificate.
-/
def candidate27KernelGrouped5278Genus1Q29K :
    GroupedFrameKernels 29 31 candidate27KernelGrouped5278Genus1Frames
    where
  normal := candidate27KernelGrouped5278Genus1Q29N
  weight := candidate27KernelGrouped5278Genus1Q29W
  kind := candidate27KernelGrouped5278Genus1Q29Kind
  column := candidate27KernelGrouped5278Genus1Q29Cols
  member :=
    groupedKernelMembers_of_label_planes candidate27KernelGrouped5278Genus1Q29TagPlanes
      candidate27KernelGrouped5278Genus1Q29Kind candidate27KernelGrouped5278Genus1Q29Cols
      (by decide +kernel) (by decide +kernel)
  factor i a b := of_decide_eq_true (candidate27KernelGrouped5278Genus1Q29FactorAll i) a b

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 val
part 000 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29ValPart000 : Array (ℕ) :=
  #[0x0, 0x4000000000001f80000001ffffffff, 0x4000000000001f80000003ffffffff,
    0x4000000000001f80000101ffffffff, 0x4000000000001f80000103ffffffff,
    0x4000000000001f80000201ffffffff, 0x4000000000001f80000203ffffffff,
    0x4000000000001f80000301ffffffff, 0x4000000000001f80040001ffffffff,
    0x4000000000001f80040003ffffffff, 0x4000000000001f80040101ffffffff,
    0x4000000000001f80040201ffffffff, 0x4000000000001fa0000001ffffffff,
    0x4000000000001fa0000003ffffffff, 0x4000000000001fa0000101ffffffff,
    0x4000000000001fa0000201ffffffff, 0x4000000000001fa0040001ffffffff,
    0x4000000000001fc0000001ffffffff, 0x4000000000001fc0000003ffffffff,
    0x4000000000001fc0000101ffffffff, 0x4000000000001fc0000201ffffffff,
    0x4000000000001fc0040001ffffffff, 0x4000000000001fe0000001ffffffff,
    0x4000000000003f80800001ffffffff, 0x4000000000003f80800003ffffffff,
    0x4000000000003f80800101ffffffff, 0x4000000000003f80800201ffffffff,
    0x4000000000003f80840001ffffffff, 0x4000000000003fa0800001ffffffff,
    0x4000000000003fc0800001ffffffff, 0x4000000000005f80002001ffffffff,
    0x4000000000005f80002003ffffffff]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 val
part 001 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29ValPart001 : Array (ℕ) :=
  #[0x4000000000005f80002101ffffffff, 0x4000000000005f80002201ffffffff,
    0x4000000000005f80042001ffffffff, 0x4000000000005fa0002001ffffffff,
    0x4000000000005fc0002001ffffffff, 0x4000000000007f80802001ffffffff,
    0x4000000000009f80001001ffffffff, 0x4000000000009f80001003ffffffff,
    0x4000000000009f80001101ffffffff, 0x4000000000009f80001201ffffffff,
    0x4000000000009f80041001ffffffff, 0x4000000000009fa0001001ffffffff,
    0x4000000000009fc0001001ffffffff, 0x400000000000bf80801001ffffffff,
    0x400000000000df80003001ffffffff, 0x4000000000011f80000801ffffffff,
    0x4000000000011f80000803ffffffff, 0x4000000000011f80000901ffffffff,
    0x4000000000011f80000a01ffffffff, 0x4000000000011f80040801ffffffff,
    0x4000000000011fa0000801ffffffff, 0x4000000000011fc0000801ffffffff,
    0x4000000000013f80800801ffffffff, 0x4000000000015f80002801ffffffff,
    0x4000000000019f80001801ffffffff, 0x4000000000021f80008001ffffffff,
    0x4000000000021f80008003ffffffff, 0x4000000000021f80008101ffffffff,
    0x4000000000021f80008201ffffffff, 0x4000000000021f80048001ffffffff,
    0x4000000000021fa0008001ffffffff, 0x4000000000021fc0008001ffffffff]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 val
part 002 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29ValPart002 : Array (ℕ) :=
  #[0x4000000000023f80808001ffffffff, 0x4000000000025f8000a001ffffffff,
    0x4000000000029f80009001ffffffff, 0x4000000000031f80008801ffffffff,
    0x4000000000041f84000001ffffffff, 0x4000000000041f84000003ffffffff,
    0x4000000000041f84000101ffffffff, 0x4000000000041f84000201ffffffff,
    0x4000000000041f84040001ffffffff, 0x4000000000041fa4000001ffffffff,
    0x4000000000041fc4000001ffffffff, 0x4000000000043f84800001ffffffff,
    0x4000000000045f84002001ffffffff, 0x4000000000049f84001001ffffffff,
    0x4000000000051f84000801ffffffff, 0x4000000000061f84008001ffffffff,
    0x4000000400101f80000021ffffffff, 0x4000000400101f80000023ffffffff,
    0x4000000400101f80000121ffffffff, 0x4000000400101f80000221ffffffff,
    0x4000000400101f80040021ffffffff, 0x4000000400101fa0000021ffffffff,
    0x4000000400101fc0000021ffffffff, 0x4000000400103f80800021ffffffff,
    0x4000000400105f80002021ffffffff, 0x4000000400109f80001021ffffffff,
    0x4000000400111f80000821ffffffff, 0x4000000400121f80008021ffffffff,
    0x4000000400141f84000021ffffffff, 0x4000002000001f80000005ffffffff,
    0x4000002000001f80000007ffffffff, 0x4000002000001f80000105ffffffff]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 val
part 003 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29ValPart003 : Array (ℕ) :=
  #[0x4000002000001f80000205ffffffff, 0x4000002000001f80040005ffffffff,
    0x4000002000001fa0000005ffffffff, 0x4000002000001fc0000005ffffffff,
    0x4000002000003f80800005ffffffff, 0x4000002000005f80002005ffffffff,
    0x4000002000009f80001005ffffffff, 0x4000002000011f80000805ffffffff,
    0x4000002000021f80008005ffffffff, 0x4000002000041f84000005ffffffff,
    0x4000002400101f80000025ffffffff, 0x4000004100001f80000081ffffffff,
    0x4000004100001f80000083ffffffff, 0x4000004100001f80000181ffffffff,
    0x4000004100001f80000281ffffffff, 0x4000004100001f80040081ffffffff,
    0x4000004100001fa0000081ffffffff, 0x4000004100001fc0000081ffffffff,
    0x4000004100003f80800081ffffffff, 0x4000004100005f80002081ffffffff,
    0x4000004100009f80001081ffffffff, 0x4000004100011f80000881ffffffff,
    0x4000004100021f80008081ffffffff, 0x4000004100041f84000081ffffffff,
    0x4000004500101f800000a1ffffffff, 0x4000006100001f80000085ffffffff,
    0x4000010000801f82000001ffffffff, 0x4000010000801f82000003ffffffff,
    0x4000010000801f82000101ffffffff, 0x4000010000801f82000201ffffffff,
    0x4000010000801f82040001ffffffff, 0x4000010000801fa2000001ffffffff]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 val
part 004 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29ValPart004 : Array (ℕ) :=
  #[0x4000010000801fc2000001ffffffff, 0x4000010000803f82800001ffffffff,
    0x4000010000805f82002001ffffffff, 0x4000010000809f82001001ffffffff,
    0x4000010000811f82000801ffffffff, 0x4000010000821f82008001ffffffff,
    0x4000010000841f86000001ffffffff, 0x4000010400901f82000021ffffffff,
    0x4000012000801f82000005ffffffff, 0x4000014100801f82000081ffffffff,
    0x4000200000001f80000401ffffffff, 0x4000200000001f80000403ffffffff,
    0x4000200000001f80000501ffffffff, 0x4000200000001f80000601ffffffff,
    0x4000200000001f80040401ffffffff, 0x4000200000001fa0000401ffffffff,
    0x4000200000001fc0000401ffffffff, 0x4000200000003f80800401ffffffff,
    0x4000200000005f80002401ffffffff, 0x4000200000009f80001401ffffffff,
    0x4000200000011f80000c01ffffffff, 0x4000200000021f80008401ffffffff,
    0x4000200000041f84000401ffffffff, 0x4000200400101f80000421ffffffff,
    0x4000202000001f80000405ffffffff, 0x4000204100001f80000481ffffffff,
    0x4000210000801f82000401ffffffff, 0x4000400000001f80080001ffffffff,
    0x4000400000001f80080003ffffffff, 0x4000400000001f80080101ffffffff,
    0x4000400000001f80080201ffffffff, 0x4000400000001f800c0001ffffffff]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 val
part 005 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29ValPart005 : Array (ℕ) :=
  #[0x4000400000001fa0080001ffffffff, 0x4000400000001fc0080001ffffffff,
    0x4000400000003f80880001ffffffff, 0x4000400000005f80082001ffffffff,
    0x4000400000009f80081001ffffffff, 0x4000400000011f80080801ffffffff,
    0x4000400000021f80088001ffffffff, 0x4000400000041f84080001ffffffff,
    0x4000400400101f80080021ffffffff, 0x4000402000001f80080005ffffffff,
    0x4000404100001f80080081ffffffff, 0x4000410000801f82080001ffffffff,
    0x4000600000001f80080401ffffffff, 0x4000800000401f80100001ffffffff,
    0x4000800000401f80100003ffffffff, 0x4000800000401f80100101ffffffff,
    0x4000800000401f80100201ffffffff, 0x4000800000401f80140001ffffffff,
    0x4000800000401fa0100001ffffffff, 0x4000800000401fc0100001ffffffff,
    0x4000800000403f80900001ffffffff, 0x4000800000405f80102001ffffffff,
    0x4000800000409f80101001ffffffff, 0x4000800000411f80100801ffffffff,
    0x4000800000421f80108001ffffffff, 0x4000800000441f84100001ffffffff,
    0x4000800400501f80100021ffffffff, 0x4000802000401f80100005ffffffff,
    0x4000804100401f80100081ffffffff, 0x4000810000c01f82100001ffffffff,
    0x4000a00000401f80100401ffffffff, 0x4000c00000401f80180001ffffffff]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 val
part 006 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29ValPart006 : Array (ℕ) :=
  #[0x4001000000081f80000009ffffffff, 0x4001000000081f8000000bffffffff,
    0x4001000000081f80000109ffffffff, 0x4001000000081f80000209ffffffff,
    0x4001000000081f80040009ffffffff, 0x4001000000081fa0000009ffffffff,
    0x4001000000081fc0000009ffffffff, 0x4001000000083f80800009ffffffff,
    0x4001000000085f80002009ffffffff, 0x4001000000089f80001009ffffffff,
    0x4001000000091f80000809ffffffff, 0x40010000000a1f80008009ffffffff,
    0x40010000000c1f84000009ffffffff, 0x4001000400181f80000029ffffffff,
    0x4001002000081f8000000dffffffff, 0x4001004100081f80000089ffffffff,
    0x4001010000881f82000009ffffffff, 0x4001200000081f80000409ffffffff,
    0x4001400000081f80080009ffffffff, 0x4001800000481f80100009ffffffff,
    0x400c000001001f80400001ffffffff, 0x400c000001001f80400003ffffffff,
    0x400c000001001f80400101ffffffff, 0x400c000001001f80400201ffffffff,
    0x400c000001001f80440001ffffffff, 0x400c000001001fa0400001ffffffff,
    0x400c000001001fc0400001ffffffff, 0x400c000001003f80c00001ffffffff,
    0x400c000001005f80402001ffffffff, 0x400c000001009f80401001ffffffff,
    0x400c000001011f80400801ffffffff, 0x400c000001021f80408001ffffffff]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 val
part 007 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29ValPart007 : Array (ℕ) :=
  #[0x400c000001041f84400001ffffffff, 0x400c000401101f80400021ffffffff,
    0x400c002001001f80400005ffffffff, 0x400c004101001f80400081ffffffff,
    0x400c010001801f82400001ffffffff, 0x400c200001001f80400401ffffffff,
    0x400c400001001f80480001ffffffff, 0x400c800001401f80500001ffffffff,
    0x400d000001081f80400009ffffffff, 0x4010100080001f81000001ffffffff,
    0x4010100080001f81000003ffffffff, 0x4010100080001f81000101ffffffff,
    0x4010100080001f81000201ffffffff, 0x4010100080001f81040001ffffffff,
    0x4010100080001fa1000001ffffffff, 0x4010100080001fc1000001ffffffff,
    0x4010100080003f81800001ffffffff, 0x4010100080005f81002001ffffffff,
    0x4010100080009f81001001ffffffff, 0x4010100080011f81000801ffffffff,
    0x4010100080021f81008001ffffffff, 0x4010100080041f85000001ffffffff,
    0x4010100480101f81000021ffffffff, 0x4010102080001f81000005ffffffff,
    0x4010104180001f81000081ffffffff, 0x4010110080801f83000001ffffffff,
    0x4010300080001f81000401ffffffff, 0x4010500080001f81080001ffffffff,
    0x4010900080401f81100001ffffffff, 0x4011100080081f81000009ffffffff,
    0x401c100081001f81400001ffffffff, 0x4020080008001f80010001ffffffff]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 val
part 008 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29ValPart008 : Array (ℕ) :=
  #[0x4020080008001f80010003ffffffff, 0x4020080008001f80010101ffffffff,
    0x4020080008001f80010201ffffffff, 0x4020080008001f80050001ffffffff,
    0x4020080008001fa0010001ffffffff, 0x4020080008001fc0010001ffffffff,
    0x4020080008003f80810001ffffffff, 0x4020080008005f80012001ffffffff,
    0x4020080008009f80011001ffffffff, 0x4020080008011f80010801ffffffff,
    0x4020080008021f80018001ffffffff, 0x4020080008041f84010001ffffffff,
    0x4020080408101f80010021ffffffff, 0x4020082008001f80010005ffffffff,
    0x4020084108001f80010081ffffffff, 0x4020090008801f82010001ffffffff,
    0x4020280008001f80010401ffffffff, 0x4020480008001f80090001ffffffff,
    0x4020880008401f80110001ffffffff, 0x4021080008081f80010009ffffffff,
    0x402c080009001f80410001ffffffff, 0x4030180088001f81010001ffffffff,
    0x4042000000201f80004001ffffffff, 0x4042000000201f80004003ffffffff,
    0x4042000000201f80004101ffffffff, 0x4042000000201f80004201ffffffff,
    0x4042000000201f80044001ffffffff, 0x4042000000201fa0004001ffffffff,
    0x4042000000201fc0004001ffffffff, 0x4042000000203f80804001ffffffff,
    0x4042000000205f80006001ffffffff, 0x4042000000209f80005001ffffffff]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 val
part 009 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29ValPart009 : Array (ℕ) :=
  #[0x4042000000211f80004801ffffffff, 0x4042000000221f8000c001ffffffff,
    0x4042000000241f84004001ffffffff, 0x4042000400301f80004021ffffffff,
    0x4042002000201f80004005ffffffff, 0x4042004100201f80004081ffffffff,
    0x4042010000a01f82004001ffffffff, 0x4042200000201f80004401ffffffff,
    0x4042400000201f80084001ffffffff, 0x4042800000601f80104001ffffffff,
    0x4043000000281f80004009ffffffff, 0x404e000001201f80404001ffffffff,
    0x4052100080201f81004001ffffffff, 0x4062080008201f80014001ffffffff,
    0x4080020020001f90000001ffffffff, 0x4080020020001f90000003ffffffff,
    0x4080020020001f90000101ffffffff, 0x4080020020001f90000201ffffffff,
    0x4080020020001f90040001ffffffff, 0x4080020020001fb0000001ffffffff,
    0x4080020020001fd0000001ffffffff, 0x4080020020003f90800001ffffffff,
    0x4080020020005f90002001ffffffff, 0x4080020020009f90001001ffffffff,
    0x4080020020011f90000801ffffffff, 0x4080020020021f90008001ffffffff,
    0x4080020020041f94000001ffffffff, 0x4080020420101f90000021ffffffff,
    0x4080022020001f90000005ffffffff, 0x4080024120001f90000081ffffffff,
    0x4080030020801f92000001ffffffff, 0x4080220020001f90000401ffffffff]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 val
part 010 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29ValPart010 : Array (ℕ) :=
  #[0x4080420020001f90080001ffffffff, 0x4080820020401f90100001ffffffff,
    0x4081020020081f90000009ffffffff, 0x408c020021001f90400001ffffffff,
    0x40901200a0001f91000001ffffffff, 0x40a00a0028001f90010001ffffffff,
    0x40c2020020201f90004001ffffffff, 0x4100008002001f80000011ffffffff,
    0x4100008002001f80000013ffffffff, 0x4100008002001f80000111ffffffff,
    0x4100008002001f80000211ffffffff, 0x4100008002001f80040011ffffffff,
    0x4100008002001fa0000011ffffffff, 0x4100008002001fc0000011ffffffff,
    0x4100008002003f80800011ffffffff, 0x4100008002005f80002011ffffffff,
    0x4100008002009f80001011ffffffff, 0x4100008002011f80000811ffffffff,
    0x4100008002021f80008011ffffffff, 0x4100008002041f84000011ffffffff,
    0x4100008402101f80000031ffffffff, 0x410000a002001f80000015ffffffff,
    0x410000c102001f80000091ffffffff, 0x4100018002801f82000011ffffffff,
    0x4100208002001f80000411ffffffff, 0x4100408002001f80080011ffffffff,
    0x4100808002401f80100011ffffffff, 0x4101008002081f80000019ffffffff,
    0x410c008003001f80400011ffffffff, 0x4110108082001f81000011ffffffff,
    0x412008800a001f80010011ffffffff, 0x4142008002201f80004011ffffffff]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 val
part 011 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29ValPart011 : Array (ℕ) :=
  #[0x4180028022001f90000011ffffffff, 0x4200000840001f80200001ffffffff,
    0x4200000840001f80200003ffffffff, 0x4200000840001f80200101ffffffff,
    0x4200000840001f80200201ffffffff, 0x4200000840001f80240001ffffffff,
    0x4200000840001fa0200001ffffffff, 0x4200000840001fc0200001ffffffff,
    0x4200000840003f80a00001ffffffff, 0x4200000840005f80202001ffffffff,
    0x4200000840009f80201001ffffffff, 0x4200000840011f80200801ffffffff,
    0x4200000840021f80208001ffffffff, 0x4200000840041f84200001ffffffff,
    0x4200000c40101f80200021ffffffff, 0x4200002840001f80200005ffffffff,
    0x4200004940001f80200081ffffffff, 0x4200010840801f82200001ffffffff,
    0x4200200840001f80200401ffffffff, 0x4200400840001f80280001ffffffff,
    0x4200800840401f80300001ffffffff, 0x4201000840081f80200009ffffffff,
    0x420c000841001f80600001ffffffff, 0x42101008c0001f81200001ffffffff,
    0x4220080848001f80210001ffffffff, 0x4242000840201f80204001ffffffff,
    0x4280020860001f90200001ffffffff, 0x4300008842001f80200011ffffffff,
    0x4800001010001f80000041ffffffff, 0x4800001010001f80000043ffffffff,
    0x4800001010001f80000141ffffffff, 0x4800001010001f80000241ffffffff]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 val
part 012 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29ValPart012 : Array (ℕ) :=
  #[0x4800001010001f80040041ffffffff, 0x4800001010001fa0000041ffffffff,
    0x4800001010001fc0000041ffffffff, 0x4800001010003f80800041ffffffff,
    0x4800001010005f80002041ffffffff, 0x4800001010009f80001041ffffffff,
    0x4800001010011f80000841ffffffff, 0x4800001010021f80008041ffffffff,
    0x4800001010041f84000041ffffffff, 0x4800001410101f80000061ffffffff,
    0x4800003010001f80000045ffffffff, 0x4800005110001f800000c1ffffffff,
    0x4800011010801f82000041ffffffff, 0x4800201010001f80000441ffffffff,
    0x4800401010001f80080041ffffffff, 0x4800801010401f80100041ffffffff,
    0x4801001010081f80000049ffffffff, 0x480c001011001f80400041ffffffff,
    0x4810101090001f81000041ffffffff, 0x4820081018001f80010041ffffffff,
    0x4842001010201f80004041ffffffff, 0x4880021030001f90000041ffffffff,
    0x4900009012001f80000051ffffffff, 0x4a00001850001f80200041ffffffff,
    0x5400000004001f88000001ffffffff, 0x5400000004001f88000003ffffffff,
    0x5400000004001f88000101ffffffff, 0x5400000004001f88000201ffffffff,
    0x5400000004001f88040001ffffffff, 0x5400000004001fa8000001ffffffff,
    0x5400000004001fc8000001ffffffff, 0x5400000004003f88800001ffffffff]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 val
part 013 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29ValPart013 : Array (ℕ) :=
  #[0x5400000004005f88002001ffffffff, 0x5400000004009f88001001ffffffff,
    0x5400000004011f88000801ffffffff, 0x5400000004021f88008001ffffffff,
    0x5400000004041f8c000001ffffffff, 0x5400000404101f88000021ffffffff,
    0x5400002004001f88000005ffffffff, 0x5400004104001f88000081ffffffff,
    0x5400010004801f8a000001ffffffff, 0x5400200004001f88000401ffffffff,
    0x5400400004001f88080001ffffffff, 0x5400800004401f88100001ffffffff,
    0x5401000004081f88000009ffffffff, 0x540c000005001f88400001ffffffff,
    0x5410100084001f89000001ffffffff, 0x542008000c001f88010001ffffffff,
    0x5442000004201f88004001ffffffff, 0x5480020024001f98000001ffffffff,
    0x5500008006001f88000011ffffffff, 0x5600000844001f88200001ffffffff,
    0x5c00001014001f88000041ffffffff, 0x6000040200001f80020001ffffffff,
    0x6000040200001f80020003ffffffff, 0x6000040200001f80020101ffffffff,
    0x6000040200001f80020201ffffffff, 0x6000040200001f80060001ffffffff,
    0x6000040200001fa0020001ffffffff, 0x6000040200001fc0020001ffffffff,
    0x6000040200003f80820001ffffffff, 0x6000040200005f80022001ffffffff,
    0x6000040200009f80021001ffffffff, 0x6000040200011f80020801ffffffff]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 val
part 014 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29ValPart014 : Array (ℕ) :=
  #[0x6000040200021f80028001ffffffff, 0x6000040200041f84020001ffffffff,
    0x6000040600101f80020021ffffffff, 0x6000042200001f80020005ffffffff,
    0x6000044300001f80020081ffffffff, 0x6000050200801f82020001ffffffff,
    0x6000240200001f80020401ffffffff, 0x6000440200001f800a0001ffffffff,
    0x6000840200401f80120001ffffffff, 0x6001040200081f80020009ffffffff,
    0x600c040201001f80420001ffffffff, 0x6010140280001f81020001ffffffff,
    0x60200c0208001f80030001ffffffff, 0x6042040200201f80024001ffffffff,
    0x6080060220001f90020001ffffffff, 0x6100048202001f80020011ffffffff,
    0x6200040a40001f80220001ffffffff, 0x6800041210001f80020041ffffffff,
    0x7400040204001f88020001ffffffff]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 val
genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29Val (i : Fin 467) : ℕ :=
  let block : Array (ℕ) :=
    if i.val < 224 then
      if i.val < 96 then
        if i.val < 32 then candidate27KernelGrouped5278Genus1Q29ValPart000
        else
          if i.val < 64 then candidate27KernelGrouped5278Genus1Q29ValPart001
          else candidate27KernelGrouped5278Genus1Q29ValPart002
      else
        if i.val < 160 then
          if i.val < 128 then candidate27KernelGrouped5278Genus1Q29ValPart003
          else candidate27KernelGrouped5278Genus1Q29ValPart004
        else
          if i.val < 192 then candidate27KernelGrouped5278Genus1Q29ValPart005
          else candidate27KernelGrouped5278Genus1Q29ValPart006
    else
      if i.val < 352 then
        if i.val < 288 then
          if i.val < 256 then candidate27KernelGrouped5278Genus1Q29ValPart007
          else candidate27KernelGrouped5278Genus1Q29ValPart008
        else
          if i.val < 320 then candidate27KernelGrouped5278Genus1Q29ValPart009
          else candidate27KernelGrouped5278Genus1Q29ValPart010
      else
        if i.val < 416 then
          if i.val < 384 then candidate27KernelGrouped5278Genus1Q29ValPart011
          else candidate27KernelGrouped5278Genus1Q29ValPart012
        else
          if i.val < 448 then candidate27KernelGrouped5278Genus1Q29ValPart013
          else candidate27KernelGrouped5278Genus1Q29ValPart014
  block.getD (i.val % 32) 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 active
part 000 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29ActivePart000 : Array (List (Fin 31)) :=
  #[[], [0], [0, 1], [0, 8], [0, 1, 8], [0, 9], [0, 1, 9], [0, 8, 9], [0, 18], [0, 1, 18],
    [0, 8, 18], [0, 9, 18], [0, 29], [0, 1, 29], [0, 8, 29], [0, 9, 29], [0, 18, 29],
    [0, 30], [0, 1, 30], [0, 8, 30], [0, 9, 30], [0, 18, 30], [0, 29, 30], [0, 23],
    [0, 1, 23], [0, 8, 23], [0, 9, 23], [0, 18, 23], [0, 23, 29], [0, 23, 30], [0, 13],
    [0, 1, 13]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 active
part 001 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29ActivePart001 : Array (List (Fin 31)) :=
  #[[0, 8, 13], [0, 9, 13], [0, 13, 18], [0, 13, 29], [0, 13, 30], [0, 13, 23], [0, 12],
    [0, 1, 12], [0, 8, 12], [0, 9, 12], [0, 12, 18], [0, 12, 29], [0, 12, 30],
    [0, 12, 23], [0, 12, 13], [0, 11], [0, 1, 11], [0, 8, 11], [0, 9, 11], [0, 11, 18],
    [0, 11, 29], [0, 11, 30], [0, 11, 23], [0, 11, 13], [0, 11, 12], [0, 15], [0, 1, 15],
    [0, 8, 15], [0, 9, 15], [0, 15, 18], [0, 15, 29], [0, 15, 30]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 active
part 002 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29ActivePart002 : Array (List (Fin 31)) :=
  #[[0, 15, 23], [0, 13, 15], [0, 12, 15], [0, 11, 15], [0, 26], [0, 1, 26], [0, 8, 26],
    [0, 9, 26], [0, 18, 26], [0, 26, 29], [0, 26, 30], [0, 23, 26], [0, 13, 26],
    [0, 12, 26], [0, 11, 26], [0, 15, 26], [0, 5], [0, 1, 5], [0, 5, 8], [0, 5, 9],
    [0, 5, 18], [0, 5, 29], [0, 5, 30], [0, 5, 23], [0, 5, 13], [0, 5, 12], [0, 5, 11],
    [0, 5, 15], [0, 5, 26], [0, 2], [0, 1, 2], [0, 2, 8]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 active
part 003 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29ActivePart003 : Array (List (Fin 31)) :=
  #[[0, 2, 9], [0, 2, 18], [0, 2, 29], [0, 2, 30], [0, 2, 23], [0, 2, 13], [0, 2, 12],
    [0, 2, 11], [0, 2, 15], [0, 2, 26], [0, 2, 5], [0, 7], [0, 1, 7], [0, 7, 8],
    [0, 7, 9], [0, 7, 18], [0, 7, 29], [0, 7, 30], [0, 7, 23], [0, 7, 13], [0, 7, 12],
    [0, 7, 11], [0, 7, 15], [0, 7, 26], [0, 5, 7], [0, 2, 7], [0, 25], [0, 1, 25],
    [0, 8, 25], [0, 9, 25], [0, 18, 25], [0, 25, 29]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 active
part 004 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29ActivePart004 : Array (List (Fin 31)) :=
  #[[0, 25, 30], [0, 23, 25], [0, 13, 25], [0, 12, 25], [0, 11, 25], [0, 15, 25],
    [0, 25, 26], [0, 5, 25], [0, 2, 25], [0, 7, 25], [0, 10], [0, 1, 10], [0, 8, 10],
    [0, 9, 10], [0, 10, 18], [0, 10, 29], [0, 10, 30], [0, 10, 23], [0, 10, 13],
    [0, 10, 12], [0, 10, 11], [0, 10, 15], [0, 10, 26], [0, 5, 10], [0, 2, 10],
    [0, 7, 10], [0, 10, 25], [0, 19], [0, 1, 19], [0, 8, 19], [0, 9, 19], [0, 18, 19]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 active
part 005 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29ActivePart005 : Array (List (Fin 31)) :=
  #[[0, 19, 29], [0, 19, 30], [0, 19, 23], [0, 13, 19], [0, 12, 19], [0, 11, 19],
    [0, 15, 19], [0, 19, 26], [0, 5, 19], [0, 2, 19], [0, 7, 19], [0, 19, 25],
    [0, 10, 19], [0, 20], [0, 1, 20], [0, 8, 20], [0, 9, 20], [0, 18, 20], [0, 20, 29],
    [0, 20, 30], [0, 20, 23], [0, 13, 20], [0, 12, 20], [0, 11, 20], [0, 15, 20],
    [0, 20, 26], [0, 5, 20], [0, 2, 20], [0, 7, 20], [0, 20, 25], [0, 10, 20],
    [0, 19, 20]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 active
part 006 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29ActivePart006 : Array (List (Fin 31)) :=
  #[[0, 3], [0, 1, 3], [0, 3, 8], [0, 3, 9], [0, 3, 18], [0, 3, 29], [0, 3, 30],
    [0, 3, 23], [0, 3, 13], [0, 3, 12], [0, 3, 11], [0, 3, 15], [0, 3, 26], [0, 3, 5],
    [0, 2, 3], [0, 3, 7], [0, 3, 25], [0, 3, 10], [0, 3, 19], [0, 3, 20], [0, 22],
    [0, 1, 22], [0, 8, 22], [0, 9, 22], [0, 18, 22], [0, 22, 29], [0, 22, 30],
    [0, 22, 23], [0, 13, 22], [0, 12, 22], [0, 11, 22], [0, 15, 22]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 active
part 007 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29ActivePart007 : Array (List (Fin 31)) :=
  #[[0, 22, 26], [0, 5, 22], [0, 2, 22], [0, 7, 22], [0, 22, 25], [0, 10, 22],
    [0, 19, 22], [0, 20, 22], [0, 3, 22], [0, 24], [0, 1, 24], [0, 8, 24], [0, 9, 24],
    [0, 18, 24], [0, 24, 29], [0, 24, 30], [0, 23, 24], [0, 13, 24], [0, 12, 24],
    [0, 11, 24], [0, 15, 24], [0, 24, 26], [0, 5, 24], [0, 2, 24], [0, 7, 24],
    [0, 24, 25], [0, 10, 24], [0, 19, 24], [0, 20, 24], [0, 3, 24], [0, 22, 24], [0, 16]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 active
part 008 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29ActivePart008 : Array (List (Fin 31)) :=
  #[[0, 1, 16], [0, 8, 16], [0, 9, 16], [0, 16, 18], [0, 16, 29], [0, 16, 30],
    [0, 16, 23], [0, 13, 16], [0, 12, 16], [0, 11, 16], [0, 15, 16], [0, 16, 26],
    [0, 5, 16], [0, 2, 16], [0, 7, 16], [0, 16, 25], [0, 10, 16], [0, 16, 19],
    [0, 16, 20], [0, 3, 16], [0, 16, 22], [0, 16, 24], [0, 14], [0, 1, 14], [0, 8, 14],
    [0, 9, 14], [0, 14, 18], [0, 14, 29], [0, 14, 30], [0, 14, 23], [0, 13, 14],
    [0, 12, 14]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 active
part 009 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29ActivePart009 : Array (List (Fin 31)) :=
  #[[0, 11, 14], [0, 14, 15], [0, 14, 26], [0, 5, 14], [0, 2, 14], [0, 7, 14],
    [0, 14, 25], [0, 10, 14], [0, 14, 19], [0, 14, 20], [0, 3, 14], [0, 14, 22],
    [0, 14, 24], [0, 14, 16], [0, 28], [0, 1, 28], [0, 8, 28], [0, 9, 28], [0, 18, 28],
    [0, 28, 29], [0, 28, 30], [0, 23, 28], [0, 13, 28], [0, 12, 28], [0, 11, 28],
    [0, 15, 28], [0, 26, 28], [0, 5, 28], [0, 2, 28], [0, 7, 28], [0, 25, 28],
    [0, 10, 28]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 active
part 010 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29ActivePart010 : Array (List (Fin 31)) :=
  #[[0, 19, 28], [0, 20, 28], [0, 3, 28], [0, 22, 28], [0, 24, 28], [0, 16, 28],
    [0, 14, 28], [0, 4], [0, 1, 4], [0, 4, 8], [0, 4, 9], [0, 4, 18], [0, 4, 29],
    [0, 4, 30], [0, 4, 23], [0, 4, 13], [0, 4, 12], [0, 4, 11], [0, 4, 15], [0, 4, 26],
    [0, 4, 5], [0, 2, 4], [0, 4, 7], [0, 4, 25], [0, 4, 10], [0, 4, 19], [0, 4, 20],
    [0, 3, 4], [0, 4, 22], [0, 4, 24], [0, 4, 16], [0, 4, 14]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 active
part 011 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29ActivePart011 : Array (List (Fin 31)) :=
  #[[0, 4, 28], [0, 21], [0, 1, 21], [0, 8, 21], [0, 9, 21], [0, 18, 21], [0, 21, 29],
    [0, 21, 30], [0, 21, 23], [0, 13, 21], [0, 12, 21], [0, 11, 21], [0, 15, 21],
    [0, 21, 26], [0, 5, 21], [0, 2, 21], [0, 7, 21], [0, 21, 25], [0, 10, 21],
    [0, 19, 21], [0, 20, 21], [0, 3, 21], [0, 21, 22], [0, 21, 24], [0, 16, 21],
    [0, 14, 21], [0, 21, 28], [0, 4, 21], [0, 6], [0, 1, 6], [0, 6, 8], [0, 6, 9]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 active
part 012 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29ActivePart012 : Array (List (Fin 31)) :=
  #[[0, 6, 18], [0, 6, 29], [0, 6, 30], [0, 6, 23], [0, 6, 13], [0, 6, 12], [0, 6, 11],
    [0, 6, 15], [0, 6, 26], [0, 5, 6], [0, 2, 6], [0, 6, 7], [0, 6, 25], [0, 6, 10],
    [0, 6, 19], [0, 6, 20], [0, 3, 6], [0, 6, 22], [0, 6, 24], [0, 6, 16], [0, 6, 14],
    [0, 6, 28], [0, 4, 6], [0, 6, 21], [0, 27], [0, 1, 27], [0, 8, 27], [0, 9, 27],
    [0, 18, 27], [0, 27, 29], [0, 27, 30], [0, 23, 27]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 active
part 013 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29ActivePart013 : Array (List (Fin 31)) :=
  #[[0, 13, 27], [0, 12, 27], [0, 11, 27], [0, 15, 27], [0, 26, 27], [0, 5, 27],
    [0, 2, 27], [0, 7, 27], [0, 25, 27], [0, 10, 27], [0, 19, 27], [0, 20, 27],
    [0, 3, 27], [0, 22, 27], [0, 24, 27], [0, 16, 27], [0, 14, 27], [0, 27, 28],
    [0, 4, 27], [0, 21, 27], [0, 6, 27], [0, 17], [0, 1, 17], [0, 8, 17], [0, 9, 17],
    [0, 17, 18], [0, 17, 29], [0, 17, 30], [0, 17, 23], [0, 13, 17], [0, 12, 17],
    [0, 11, 17]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 active
part 014 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29ActivePart014 : Array (List (Fin 31)) :=
  #[[0, 15, 17], [0, 17, 26], [0, 5, 17], [0, 2, 17], [0, 7, 17], [0, 17, 25],
    [0, 10, 17], [0, 17, 19], [0, 17, 20], [0, 3, 17], [0, 17, 22], [0, 17, 24],
    [0, 16, 17], [0, 14, 17], [0, 17, 28], [0, 4, 17], [0, 17, 21], [0, 6, 17],
    [0, 17, 27]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 active
genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29Active (i : Fin 467) : List (Fin 31) :=
  let block : Array (List (Fin 31)) :=
    if i.val < 224 then
      if i.val < 96 then
        if i.val < 32 then candidate27KernelGrouped5278Genus1Q29ActivePart000
        else
          if i.val < 64 then candidate27KernelGrouped5278Genus1Q29ActivePart001
          else candidate27KernelGrouped5278Genus1Q29ActivePart002
      else
        if i.val < 160 then
          if i.val < 128 then candidate27KernelGrouped5278Genus1Q29ActivePart003
          else candidate27KernelGrouped5278Genus1Q29ActivePart004
        else
          if i.val < 192 then candidate27KernelGrouped5278Genus1Q29ActivePart005
          else candidate27KernelGrouped5278Genus1Q29ActivePart006
    else
      if i.val < 352 then
        if i.val < 288 then
          if i.val < 256 then candidate27KernelGrouped5278Genus1Q29ActivePart007
          else candidate27KernelGrouped5278Genus1Q29ActivePart008
        else
          if i.val < 320 then candidate27KernelGrouped5278Genus1Q29ActivePart009
          else candidate27KernelGrouped5278Genus1Q29ActivePart010
      else
        if i.val < 416 then
          if i.val < 384 then candidate27KernelGrouped5278Genus1Q29ActivePart011
          else candidate27KernelGrouped5278Genus1Q29ActivePart012
        else
          if i.val < 448 then candidate27KernelGrouped5278Genus1Q29ActivePart013
          else candidate27KernelGrouped5278Genus1Q29ActivePart014
  block.getD (i.val % 32) []

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29
coverage check genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29CoverageCheck (i : Fin 467) : Bool :=
  (candidate27KernelGrouped5278Genus1Q29Val i &&&
      groupedKernelUnion candidate27KernelGrouped5278Genus1Q29Cols
        (candidate27KernelGrouped5278Genus1Q29Active i)) ==
    candidate27KernelGrouped5278Genus1Q29Val i
private theorem candidate27KernelGrouped5278Genus1Q29CoverageTile0 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29CoverageCheck 4 0 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29CoverageTile1 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29CoverageCheck 4 16 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29CoverageTile2 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29CoverageCheck 4 32 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29CoverageTile3 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29CoverageCheck 4 48 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29CoverageTile4 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29CoverageCheck 4 64 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29CoverageTile5 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29CoverageCheck 4 80 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29CoverageTile6 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29CoverageCheck 4 96 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29CoverageTile7 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29CoverageCheck 4 112 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29CoverageTile8 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29CoverageCheck 4 128 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29CoverageTile9 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29CoverageCheck 4 144 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29CoverageTile10 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29CoverageCheck 4 160 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29CoverageTile11 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29CoverageCheck 4 176 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29CoverageTile12 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29CoverageCheck 4 192 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29CoverageTile13 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29CoverageCheck 4 208 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29CoverageTile14 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29CoverageCheck 4 224 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29CoverageTile15 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29CoverageCheck 4 240 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29CoverageTile16 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29CoverageCheck 4 256 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29CoverageTile17 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29CoverageCheck 4 272 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29CoverageTile18 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29CoverageCheck 4 288 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29CoverageTile19 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29CoverageCheck 4 304 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29CoverageTile20 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29CoverageCheck 4 320 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29CoverageTile21 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29CoverageCheck 4 336 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29CoverageTile22 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29CoverageCheck 4 352 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29CoverageTile23 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29CoverageCheck 4 368 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29CoverageTile24 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29CoverageCheck 4 384 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29CoverageTile25 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29CoverageCheck 4 400 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29CoverageTile26 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29CoverageCheck 4 416 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29CoverageTile27 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29CoverageCheck 4 432 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29CoverageTile28 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29CoverageCheck 4 448 = true := by
  decide +kernel
private theorem candidate27KernelGrouped5278Genus1Q29CoverageTile29 :
    finiteBoolTile candidate27KernelGrouped5278Genus1Q29CoverageCheck 4 464 = true := by
  decide +kernel
theorem candidate27KernelGrouped5278Genus1Q29CoverageAll (i : Fin 467) :
    candidate27KernelGrouped5278Genus1Q29CoverageCheck i = true :=
  by
  apply
    forall_fin_of_bool_tiles (p := candidate27KernelGrouped5278Genus1Q29CoverageCheck)
      (depth := 4) (count := 30) (by decide)
  intro t
  fin_cases t
  · exact candidate27KernelGrouped5278Genus1Q29CoverageTile0
  · exact candidate27KernelGrouped5278Genus1Q29CoverageTile1
  · exact candidate27KernelGrouped5278Genus1Q29CoverageTile2
  · exact candidate27KernelGrouped5278Genus1Q29CoverageTile3
  · exact candidate27KernelGrouped5278Genus1Q29CoverageTile4
  · exact candidate27KernelGrouped5278Genus1Q29CoverageTile5
  · exact candidate27KernelGrouped5278Genus1Q29CoverageTile6
  · exact candidate27KernelGrouped5278Genus1Q29CoverageTile7
  · exact candidate27KernelGrouped5278Genus1Q29CoverageTile8
  · exact candidate27KernelGrouped5278Genus1Q29CoverageTile9
  · exact candidate27KernelGrouped5278Genus1Q29CoverageTile10
  · exact candidate27KernelGrouped5278Genus1Q29CoverageTile11
  · exact candidate27KernelGrouped5278Genus1Q29CoverageTile12
  · exact candidate27KernelGrouped5278Genus1Q29CoverageTile13
  · exact candidate27KernelGrouped5278Genus1Q29CoverageTile14
  · exact candidate27KernelGrouped5278Genus1Q29CoverageTile15
  · exact candidate27KernelGrouped5278Genus1Q29CoverageTile16
  · exact candidate27KernelGrouped5278Genus1Q29CoverageTile17
  · exact candidate27KernelGrouped5278Genus1Q29CoverageTile18
  · exact candidate27KernelGrouped5278Genus1Q29CoverageTile19
  · exact candidate27KernelGrouped5278Genus1Q29CoverageTile20
  · exact candidate27KernelGrouped5278Genus1Q29CoverageTile21
  · exact candidate27KernelGrouped5278Genus1Q29CoverageTile22
  · exact candidate27KernelGrouped5278Genus1Q29CoverageTile23
  · exact candidate27KernelGrouped5278Genus1Q29CoverageTile24
  · exact candidate27KernelGrouped5278Genus1Q29CoverageTile25
  · exact candidate27KernelGrouped5278Genus1Q29CoverageTile26
  · exact candidate27KernelGrouped5278Genus1Q29CoverageTile27
  · exact candidate27KernelGrouped5278Genus1Q29CoverageTile28
  · exact candidate27KernelGrouped5278Genus1Q29CoverageTile29

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 m genus
certificate.
-/
def candidate27KernelGrouped5278Genus1Q29M :
    GroupedKernelMasks candidate27KernelGrouped5278Genus1Q29K 467
    where
  mask := candidate27KernelGrouped5278Genus1Q29Val
  active := candidate27KernelGrouped5278Genus1Q29Active
  covered i := beq_iff_eq.mp (candidate27KernelGrouped5278Genus1Q29CoverageAll i)

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 words
genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29Words (j : ℕ) : ℕ :=
  (#[freelyPackedNat%[0x3ba0038,
            0xf6380402013f2940201a680402069580402014c5c0aa019b005fee90090803b7],
          freelyPackedNat%[0x47b08020,
            0x13c53c0201c3806bc8100804e8015a804032477806f401008051ca0009477e01],
          freelyPackedNat%[0xb113b5,
            0xd8283dca0100804020100e48f60853004c80198b524178008040201167200201],
          freelyPackedNat%[0x2056c023,
            0x1008040201008041a0100ad8b40100a232a01008040201b64740201db1cc0201],
          freelyPackedNat%[0xc4c020,
            0x10180402b41ea9043433c80402909e004020187960df8e00d91cfbe960040201],
          freelyPackedNat%[0xe423c5,
            0x0009b4020100cbc02f7008060c0121804180100be8028000807a030c4804035f],
          freelyPackedNat%[0xb44020,
            0x17e45afd341c004d40100804020b7300402010080402b200ed5077200d2d3cda],
          freelyPackedNat%[0x42314023,
            0xc6c500028c8b974039300804022400ae80201e2006a001de0043f52b31ea1c01],
          freelyPackedNat%[0xb4c033,
            0xe00804382e2f804032100a640201be00403cba537812a186004020100ddc0217],
          freelyPackedNat%[0xd08ac0,
            0x100805125e8135802107d8da5201008079e9500e140201008040201b4806c201],
          freelyPackedNat%[0x8061a3,
            0xa00bcccc0100a1c2601008040201a6734020112c00020100a3722b89ed95a401],
          freelyPackedNat%[0x9945a0,
            0x1c02b002010080402af41016b801e10042a9b8f9c002010080670f000806eb8d],
          freelyPackedNat%[0xb7804240,
            0x135ab4035100e0c0201a4804edc5008061201750040323a08042c01008058776],
          freelyPackedNat%[0xda802e,
            0xc6cd50020100807760a88baf8c0100804fadd0080672010088a5001008059b04],
          freelyPackedNat%[0x8d272e94,
            0x700804820100ee8020129004033700e1002189faf4020100804020100c959667],
          freelyPackedNat%[0x49d38037,
            0x9008040201dc45002013acc07cae00805da010084716327200522018a8059c01],
          freelyPackedNat%[0xbe804020,
            0x1b59c64fb951004034400804500100804022300805500100804038c0098d9001],
          freelyPackedNat%[0xa14020,
            0x17b65f980100d18021e5f051aa1900804020100804020131428020130385a15a],
          freelyPackedNat%[0xcee6f5ba,
            0x0d474b67b1cc68f69a5d868739aacd68b53afd3e7b3fa6d96af5dac19d659e26],
          freelyPackedNat%[0xe7004030,
            0x3e3ccc037100adc0201009b00394008eca6fe00806aa014900402c9008740399],
          freelyPackedNat%[0x2e13deab,
            0x94b004dcdbb3804fe01790040201838063001cb1857e010096c02c1008052801],
          freelyPackedNat%[0x804020,
            0x100804036e265b490a722a18964925112a64634c889c47706209acc3bc2e75c1],
          freelyPackedNat%[0x59804038,
            0x6008040201b100402296fc405e01ab80402bb071c802018e00404fd9928fa201],
          freelyPackedNat%[0x804021,
            0xb550040308c15ede20100ac2ac0100951529a7a0800201008ae8b2a0d7280201],
          freelyPackedNat%[0xc65b8e,
            0xe1c804034800806d00100e2802011ab88020100804f8019da2c02cae00063601],
          freelyPackedNat%[0x804020,
            0x196d60b2011a005637334004020100cd6fee3008065d01152ac03c900af00297],
          freelyPackedNat%[0x804031,
            0x21380402d74f80402377c004020100d8386c0b18064c01020077ac67c8040201],
          26012853107607502337] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 at
genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29At (n : ℕ) : Fin 467 :=
  ⟨(((candidate27KernelGrouped5278Genus1Q29Words (n / 32)) >>> (9 * (n % 32))) % 512) %
      467,
    Nat.mod_lt _ (by decide)⟩

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29 id
genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29Id : SplitPrimeChart 29 → Fin 467
  | .inl (a, b) => candidate27KernelGrouped5278Genus1Q29At (29 * a.val + b.val)
  | .inr (.inl z) => candidate27KernelGrouped5278Genus1Q29At (841 + z.val)
  | .inr (.inr b) => candidate27KernelGrouped5278Genus1Q29At (if b then 870 else 871)

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29
position part 0 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29PositionPart0 : Array ℕ :=
  #[0, 0, 0, 1, 0, 2, 1, 2, 3, 3, 4, 5, 4, 6, 7, 8, 9, 5, 10, 11, 12, 13, 14, 6, 15, 16,
    17, 18, 19, 20, 7, 21, 22, 23, 24, 25, 26, 69, 8, 27, 28, 29, 30, 31, 32, 70, 71, 9,
    33, 34, 35, 36, 37, 38, 72, 73, 74, 10, 39, 40, 41, 42, 43, 44]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29
position part 1 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29PositionPart1 : Array ℕ :=
  #[75, 76, 77, 78, 11, 45, 46, 47, 48, 49, 50, 79, 80, 81, 82, 83, 15, 84, 85, 86, 87,
    88, 89, 135, 136, 137, 138, 139, 140, 12, 51, 52, 53, 54, 55, 56, 90, 91, 92, 93, 94,
    95, 141, 16, 96, 97, 98, 99, 100, 101, 142, 143, 144, 145, 146, 147, 240, 148, 17,
    102, 103, 104, 105, 106]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29
position part 2 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29PositionPart2 : Array ℕ :=
  #[107, 149, 150, 151, 152, 153, 154, 241, 155, 242, 13, 57, 58, 59, 60, 61, 62, 108,
    109, 110, 111, 112, 113, 156, 114, 157, 158, 14, 63, 64, 65, 66, 67, 68, 115, 116,
    117, 118, 119, 120, 159, 121, 160, 161, 122, 18, 123, 124, 125, 126, 127, 128, 162,
    163, 164, 165, 166, 167, 243, 168, 244, 245, 169, 170]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29
position part 3 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29PositionPart3 : Array ℕ :=
  #[19, 129, 130, 131, 132, 133, 134, 171, 172, 173, 174, 175, 176, 246, 177, 247, 248,
    178, 179, 249, 20, 180, 181, 182, 183, 184, 185, 250, 251, 252, 253, 254, 255, 340,
    256, 341, 342, 257, 258, 343, 344, 21, 186, 187, 188, 189, 190, 191, 259, 260, 261,
    262, 263, 264, 345, 265, 346, 347, 266, 267, 348, 349, 390, 22]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29
position part 4 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29PositionPart4 : Array ℕ :=
  #[192, 193, 194, 195, 196, 197, 268, 269, 270, 271, 272, 273, 350, 274, 351, 352, 275,
    276, 353, 354, 391, 392, 23, 198, 199, 200, 201, 202, 203, 277, 278, 279, 280, 281,
    282, 355, 283, 356, 357, 284, 285, 358, 359, 393, 394, 395, 24, 204, 205, 206, 207,
    208, 209, 286, 287, 288, 289, 290, 291, 360, 292, 361, 362, 293]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29
position part 5 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29PositionPart5 : Array ℕ :=
  #[294, 363, 364, 396, 397, 398, 399, 25, 210, 211, 212, 213, 214, 215, 295, 296, 297,
    298, 299, 300, 365, 301, 366, 367, 302, 303, 368, 369, 400, 401, 402, 403, 404, 26,
    216, 217, 218, 219, 220, 221, 304, 305, 306, 307, 308, 309, 370, 310, 371, 372, 311,
    312, 373, 374, 405, 406, 407, 408, 409, 410, 27, 222, 223, 224]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29
position part 6 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29PositionPart6 : Array ℕ :=
  #[225, 226, 227, 313, 314, 315, 316, 317, 318, 375, 319, 376, 377, 320, 321, 378, 379,
    411, 412, 413, 414, 415, 416, 417, 28, 228, 229, 230, 231, 232, 233, 322, 323, 324,
    325, 326, 327, 380, 328, 381, 382, 329, 330, 383, 384, 418, 419, 420, 421, 422, 423,
    424, 425, 29, 234, 235, 236, 237, 238, 239, 331, 332, 333, 334]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29
position part 7 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29PositionPart7 : Array ℕ :=
  #[335, 336, 385, 337, 386, 387, 338, 339, 388, 389, 426, 427, 428, 429, 430, 431, 432,
    433, 434]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 29
position genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q29Position (j : ℕ) : ℕ :=
  let part :=
    match j / 64 with
    | 0 => candidate27KernelGrouped5278Genus1Q29PositionPart0
    | 1 => candidate27KernelGrouped5278Genus1Q29PositionPart1
    | 2 => candidate27KernelGrouped5278Genus1Q29PositionPart2
    | 3 => candidate27KernelGrouped5278Genus1Q29PositionPart3
    | 4 => candidate27KernelGrouped5278Genus1Q29PositionPart4
    | 5 => candidate27KernelGrouped5278Genus1Q29PositionPart5
    | 6 => candidate27KernelGrouped5278Genus1Q29PositionPart6
    | 7 => candidate27KernelGrouped5278Genus1Q29PositionPart7
    | _ => #[]
  part.getD (j % 64) 0

end Freely290
