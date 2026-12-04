/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.CompactGroupedCosetTransfer
public import LeanPool.Freely290.OneTwoFiveNeighborThirtyTwo
public import LeanPool.Freely290.GroupedMaskChunkMembership

/-! # Candidate 32 compact auxiliary 1218 core

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

/-- Certificate table entries 0 through 7. -/
def candidate32CompactAuxiliary1218FramesRows00 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![406, 0, -812], ![-406, -406, -406], ![0, -406, 0]],
    ![![406, 406, 812], ![-406, 0, 406], ![0, 406, 0]],
    ![![203, -406, 609], ![-406, 0, 406], ![-203, -406, -203]],
    ![![203, 609, -609], ![-406, -406, -406], ![-203, 203, 203]],
    ![![290, 812, -348], ![-58, 406, 638], ![-290, 0, -58]],
    ![![290, -522, 348], ![-58, -464, -638], ![-290, -290, 58]],
    ![![580, 232, 522], ![-116, 522, 464], ![-174, -232, 290]],
    ![![580, 348, -522], ![-116, -638, -464], ![-174, 58, -290]]]

/-- Certificate table entries 8 through 15. -/
def candidate32CompactAuxiliary1218FramesRows01 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![406, 0, 696], ![-406, -406, 290], ![0, -406, -232]],
    ![![406, 406, -696], ![-406, 0, -290], ![0, 406, 232]],
    ![![406, -348, -696], ![-406, -406, -406], ![0, 290, -232]],
    ![![406, 754, 696], ![-406, 0, 406], ![0, -290, 232]],
    ![![290, 986, 348], ![-406, 0, 406], ![-174, 58, -290]],
    ![![290, -696, -348], ![-406, -406, -406], ![-174, -232, 290]],
    ![![638, -58, 0], ![-174, -464, 406], ![58, 290, 406]],
    ![![638, 696, 0], ![-174, 290, -406], ![58, -232, -406]]]

/-- Certificate table entries 16 through 23. -/
def candidate32CompactAuxiliary1218FramesRows02 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![551, 29, -609], ![-174, 290, -406], ![145, 435, 203]],
    ![![551, 522, 609], ![-174, -464, 406], ![145, -290, -203]],
    ![![580, -29, -522], ![-116, 290, -464], ![-174, -377, -290]],
    ![![580, 609, 522], ![-116, -406, 464], ![-174, 203, 290]],
    ![![112, -756, 210], ![-476, -238, 224], ![42, 224, 434]],
    ![![112, 868, -210], ![-476, -238, -224], ![42, -182, -434]],
    ![![140, -588, 462], ![-308, -574, -448], ![210, -70, -322]],
    ![![140, 728, -462], ![-308, 266, 448], ![210, 280, 322]]]

/-- Certificate table entries 24 through 31. -/
def candidate32CompactAuxiliary1218FramesRows03 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![490, -336, -504], ![-14, -350, 490], ![224, 322, 280]],
    ![![490, 826, 504], ![-14, 336, -490], ![224, -98, -280]],
    ![![686, 182, 84], ![-14, 336, 686], ![-70, -350, 182]],
    ![![686, 504, -84], ![-14, -350, -686], ![-70, 280, -182]],
    ![![658, 336, -336], ![-14, 658, 154], ![-112, -14, -392]],
    ![![658, 322, 336], ![-14, -672, -154], ![-112, -98, 392]],
    ![![406, -546, -84], ![-406, -560, 70], ![0, 70, 448]],
    ![![406, 910, -84], ![-406, 112, -154], ![0, -154, -448]]]

/-- Certificate table entries 32 through 39. -/
def candidate32CompactAuxiliary1218FramesRows04 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![406, -504, 84], ![-406, -518, 154], ![0, 154, 448]],
    ![![406, 952, 84], ![-406, 154, -70], ![0, -70, -448]],
    ![![658, 154, -336], ![-42, 448, -350], ![-112, -294, -392]],
    ![![658, 504, 336], ![-42, -490, 350], ![-112, 182, 392]],
    ![![686, 140, -84], ![-98, -658, 70], ![-42, -224, -434]],
    ![![686, 546, 84], ![-98, 560, -70], ![-42, 182, 434]],
    ![![490, -84, 504], ![-126, -686, -350], ![-224, -182, 280]],
    ![![490, 574, -504], ![-126, 560, 350], ![-224, -42, -280]]]

/-- Certificate table entries 40 through 47. -/
def candidate32CompactAuxiliary1218FramesRows05 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![434, -336, 336], ![-182, 154, 658], ![-238, -392, -14]],
    ![![434, 770, -336], ![-182, -336, -658], ![-238, 154, 14]],
    ![![434, 210, -756], ![-322, 224, -238], ![112, 434, 224]],
    ![![434, 224, 756], ![-322, -546, 238], ![112, -322, -224]],
    ![![490, -266, -588], ![-322, -672, -182], ![70, -154, 322]],
    ![![490, 756, 588], ![-322, 350, 182], ![70, 224, -322]],
    ![![490, 28, 588], ![-266, 182, 574], ![126, 448, 70]],
    ![![490, 462, -588], ![-266, -448, -574], ![126, -322, -70]]]

/-- Certificate table entries 48 through 55. -/
def candidate32CompactAuxiliary1218FramesRows06 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![532, 84, 546], ![-308, -70, 560], ![42, 434, 182]],
    ![![532, 448, -546], ![-308, -238, -560], ![42, -392, -182]],
    ![![560, -84, -546], ![-196, 70, -560], ![126, 448, 70]],
    ![![560, 644, 546], ![-196, -266, 560], ![126, -322, -70]],
    ![![602, 266, -504], ![-238, 112, -490], ![42, 434, 182]],
    ![![602, 336, 504], ![-238, -350, 490], ![42, -392, -182]],
    ![![602, 84, -504], ![-182, 154, -518], ![98, 448, 154]],
    ![![602, 518, 504], ![-182, -336, 518], ![98, -350, -154]]]

/-- Certificate table entries 56 through 63. -/
def candidate32CompactAuxiliary1218FramesRows07 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![434, 938, 336], ![-266, 224, -350], ![-210, 70, 322]],
    ![![434, -504, -336], ![-266, -490, 350], ![-210, -280, -322]],
    ![![434, -154, -756], ![-378, -560, -350], ![-112, 210, -224]],
    ![![434, 588, 756], ![-378, 182, 350], ![-112, -322, 224]],
    ![![8, 336, 990], ![-301, 350, -49], ![222, 392, -34]],
    ![![8, -328, -990], ![-301, -651, 49], ![222, -170, 34]],
    ![![40, -864, -546], ![-188, 82, -560], ![-310, -206, 70]],
    ![![40, 631, -546], ![-188, -550, -560], ![-310, -69, 70]]]

/-- Certificate table entries 64 through 71. -/
def candidate32CompactAuxiliary1218FramesRows08 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![40, -591, 546], ![-188, 362, 560], ![-310, -241, -70]],
    ![![40, 904, 546], ![-188, -270, 560], ![-310, -104, -70]],
    ![![259, -462, -819], ![-42, 448, -350], ![287, 322, 91]],
    ![![259, 721, 819], ![-42, -490, 350], ![287, -35, -91]],
    ![![152, -604, 426], ![-196, -546, -560], ![262, 38, -254]],
    ![![152, 756, -426], ![-196, 350, 560], ![262, 224, 254]],
    ![![112, 973, 210], ![-476, -126, 224], ![42, 35, 434]],
    ![![112, -861, -210], ![-476, -350, -224], ![42, 7, -434]]]

/-- Certificate table entries 72 through 79. -/
def candidate32CompactAuxiliary1218FramesRows09 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![242, -184, 756], ![-126, -686, -350], ![272, 18, -224]],
    ![![242, 426, -756], ![-126, 560, 350], ![272, 254, 224]],
    ![![160, -176, 822], ![-476, -126, 224], ![26, 418, 230]],
    ![![160, 336, -822], ![-476, -350, -224], ![26, -392, -230]],
    ![![242, -562, -756], ![-126, -511, 350], ![272, 130, 224]],
    ![![242, 804, 756], ![-126, 385, -350], ![272, 142, -224]],
    ![![226, -530, -804], ![-371, -21, -385], ![150, 374, -142]],
    ![![226, 756, 804], ![-371, -350, 385], ![150, -224, 142]]]

/-- Certificate table entries 80 through 87. -/
def candidate32CompactAuxiliary1218FramesRows10 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![140, 959, 462], ![-308, 42, -448], ![210, 119, -322]],
    ![![140, -819, -462], ![-308, -350, 448], ![210, 91, 322]],
    ![![146, 692, 864], ![-402, 158, -82], ![-218, -288, 206]],
    ![![146, -546, -864], ![-402, -560, 82], ![-218, 70, -206]],
    ![![226, 990, 336], ![-434, -49, 350], ![80, -34, 392]],
    ![![226, -596, 336], ![-434, -210, 350], ![80, 310, 392]],
    ![![419, -127, 591], ![-122, -682, -362], ![-253, -183, 241]],
    ![![419, 546, -591], ![-122, 560, 362], ![-253, -70, -241]]]

/-- Certificate table entries 88 through 95. -/
def candidate32CompactAuxiliary1218FramesRows11 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![226, -764, -336], ![-434, -385, -350], ![80, 114, -392]],
    ![![226, 822, -336], ![-434, -224, -350], ![80, -230, -392]],
    ![![679, 133, -189], ![-126, -686, -350], ![-35, 35, -413]],
    ![![679, 546, 189], ![-126, 560, 350], ![-35, -70, 413]],
    ![![458, -426, 84], ![-366, -640, -154], ![32, -106, -448]],
    ![![458, 884, -84], ![-366, 274, 154], ![32, 138, 448]],
    ![![329, -210, -861], ![-434, -224, -350], ![-105, -434, 7]],
    ![![329, 539, 861], ![-434, -210, 350], ![-105, 329, -7]]]

/-- Certificate table entries 96 through 99. -/
def candidate32CompactAuxiliary1218FramesRows12 : Fin 4 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![628, 84, -426], ![-163, 70, -587], ![82, 448, 106]],
    ![![628, 544, 426], ![-163, -233, 587], ![82, -366, -106]],
    ![![560, 189, 546], ![-196, 350, 560], ![126, 413, -70]],
    ![![560, 371, -546], ![-196, -546, -560], ![126, -287, 70]]]

/-- The indexed forms or coordinate frames used in candidate 32 compact auxiliary 1218 frames. -/
def candidate32CompactAuxiliary1218Frames (i : Fin 100) : Matrix (Fin 3) (Fin 3) ℤ :=
  (Fin.append
    (Fin.append
      (Fin.append
        candidate32CompactAuxiliary1218FramesRows00
        (Fin.append
          candidate32CompactAuxiliary1218FramesRows01
          candidate32CompactAuxiliary1218FramesRows02))
      (Fin.append
        candidate32CompactAuxiliary1218FramesRows03
        (Fin.append
          candidate32CompactAuxiliary1218FramesRows04
          candidate32CompactAuxiliary1218FramesRows05)))
    (Fin.append
      (Fin.append
        candidate32CompactAuxiliary1218FramesRows06
        (Fin.append
          candidate32CompactAuxiliary1218FramesRows07
          candidate32CompactAuxiliary1218FramesRows08))
      (Fin.append
        (Fin.append
          candidate32CompactAuxiliary1218FramesRows09
          candidate32CompactAuxiliary1218FramesRows10)
        (Fin.append
          candidate32CompactAuxiliary1218FramesRows11
          candidate32CompactAuxiliary1218FramesRows12)))) i

theorem candidate32CompactAuxiliary1218Gram :
    ∀ i : Fin 100,
      scaledMatrixTransferCheck ((3 : ℤ) • oneTwoFiveNeighborThirtyTwoMatrix)
          oneTwoTwoCrossMatrix (candidate32CompactAuxiliary1218Frames i) 1218 =
        true :=
  by decide +kernel

/-- The finite indices used in the candidate 32 compact auxiliary 1218 q 6 table. -/
def candidate32CompactAuxiliary1218Q6Code (j : ℕ) : ℕ :=
  (#[0, 1, 1, 0, 1, 1] : Array ℕ).getD j 0

/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 6 mask set 0. -/
def candidate32CompactAuxiliary1218Q6MaskSet0 : List ℕ :=
  [1, 2, 5580449402662640128944547240, 9947065588066711244170615380,
    322515013619830491165444580768, 644083136385501090359011465808,
    107246879666824200319067661728, 209333085546802971026294659664]
/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 6 mask set 1. -/
def candidate32CompactAuxiliary1218Q6MaskSet1 : List ℕ :=
  [0]
/-- The candidate 32 compact auxiliary 1218 q 6 set data used in the quadratic-form certificates.
-/
def candidate32CompactAuxiliary1218Q6Set (r : ℕ) : List ℕ :=
  match r with
  | 0 => candidate32CompactAuxiliary1218Q6MaskSet0
  | 1 => candidate32CompactAuxiliary1218Q6MaskSet1
  | _ => []

/-- The candidate 32 compact auxiliary 1218 q 6 classes data used in the quadratic-form
certificates.
-/
def candidate32CompactAuxiliary1218Q6Classes (r : ℕ) :=
  candidate32CompactAuxiliary1218Q6Set (candidate32CompactAuxiliary1218Q6Code r)

/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 6 words. -/
def candidate32CompactAuxiliary1218Q6Words (j : ℕ) : ℕ :=
  (#[64384541893080021139641553477076783105, 365172514221145763548671397332224,
          43875232973173405308788099860783972352, 1365577901508887915311377389793051648,
          664613997914223914083521032955625488, 85101748126553519531477960133636595716,
          1181168117762456813568] :
        Array ℕ).getD
    j 0

/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 6 masks. -/
def candidate32CompactAuxiliary1218Q6Masks (j : ℕ) : ℕ :=
  (#[0, 1, 2, 5580449402662640128944547240, 9947065588066711244170615380,
          107246879666824200319067661728, 209333085546802971026294659664,
          322515013619830491165444580768, 644083136385501090359011465808] :
        Array ℕ).getD
    j 0

/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 6 mask. -/
def candidate32CompactAuxiliary1218Q6Mask (i : ℕ) :=
  candidate32CompactAuxiliary1218Q6Masks
    (((candidate32CompactAuxiliary1218Q6Words (i / 32)) >>> (4 * (i % 32))) % 16)

/-- The candidate 32 compact auxiliary 1218 q 6 choice data used in the quadratic-form certificates.
-/
def candidate32CompactAuxiliary1218Q6Choice (r : Fin 3 → Fin 6) : ℕ :=
  candidate32CompactAuxiliary1218Q6Mask (36 * (r 0).val + 6 * (r 1).val + (r 2).val)

/-- The finite indices used in the candidate 32 compact auxiliary 1218 q 7 table. -/
def candidate32CompactAuxiliary1218Q7Code (j : ℕ) : ℕ :=
  (#[0, 1, 1, 1, 1, 1, 1] : Array ℕ).getD j 0

/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 7 mask set 0. -/
def candidate32CompactAuxiliary1218Q7MaskSet0 : List ℕ :=
  [1013876522716474001571261186831, 1013876522716474001571261189135,
    1013876522716474001571261190287, 1013876522716474001571261194319,
    1019466756289890894535176896527, 1024128293993153125941012168719,
    1093269741975496330867627261983, 1172415376119111054866670420015]
/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 7 mask set 1. -/
def candidate32CompactAuxiliary1218Q7MaskSet1 : List ℕ :=
  [0]
/-- The candidate 32 compact auxiliary 1218 q 7 set data used in the quadratic-form certificates.
-/
def candidate32CompactAuxiliary1218Q7Set (r : ℕ) : List ℕ :=
  match r with
  | 0 => candidate32CompactAuxiliary1218Q7MaskSet0
  | 1 => candidate32CompactAuxiliary1218Q7MaskSet1
  | _ => []

/-- The candidate 32 compact auxiliary 1218 q 7 classes data used in the quadratic-form
certificates.
-/
def candidate32CompactAuxiliary1218Q7Classes (r : ℕ) :=
  candidate32CompactAuxiliary1218Q7Set (candidate32CompactAuxiliary1218Q7Code r)

/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 7 words. -/
def candidate32CompactAuxiliary1218Q7Words (j : ℕ) : ℕ :=
  (#[2596465341919241759047192378605568, 1267650600228229401496703341824] : Array ℕ).getD
    j 0

/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 7 masks. -/
def candidate32CompactAuxiliary1218Q7Masks (j : ℕ) : ℕ :=
  (#[0, 1013876522716474001571261186831, 1013876522716474001571261189135,
          1013876522716474001571261190287, 1013876522716474001571261194319,
          1019466756289890894535176896527, 1024128293993153125941012168719,
          1093269741975496330867627261983, 1172415376119111054866670420015] :
        Array ℕ).getD
    j 0

/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 7 mask. -/
def candidate32CompactAuxiliary1218Q7Mask (i : ℕ) :=
  candidate32CompactAuxiliary1218Q7Masks
    (((candidate32CompactAuxiliary1218Q7Words (i / 32)) >>> (4 * (i % 32))) % 16)

/-- The candidate 32 compact auxiliary 1218 q 7 choice data used in the quadratic-form certificates.
-/
def candidate32CompactAuxiliary1218Q7Choice : SplitPrimeChart 7 → ℕ
  | .inl (a, b) => candidate32CompactAuxiliary1218Q7Mask (7 * a.val + b.val)
  | .inr (.inl z) => candidate32CompactAuxiliary1218Q7Mask (49 + z.val)
  | .inr (.inr b) => candidate32CompactAuxiliary1218Q7Mask (if b then 56 else 57)

/-- The finite indices used in the candidate 32 compact auxiliary 1218 q 29 table. -/
def candidate32CompactAuxiliary1218Q29Code (j : ℕ) : ℕ :=
  (#[0, 1, 2, 2, 1, 1, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2, 1, 2, 2, 2, 1, 2, 1, 1, 1, 1, 2, 2,
          1] :
        Array ℕ).getD
    j 0

/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 mask set 0 part 0.
-/
def candidate32CompactAuxiliary1218Q29MaskSet0Part0 : Array ℕ :=
  #[0x1800fffff, 0x2400fffff, 0x10001fffff, 0x20002fffff, 0x44000000fffff,
    0x88000000fffff, 0x110000000fffff, 0x220000000fffff, 0x1000000004fffff,
    0x2000000008fffff, 0x500000004000fffff, 0x880000008000fffff, 0x44000000000080fffff,
    0x88000000000040fffff, 0x400200000000100fffff, 0x800040000000200fffff,
    0x4100000000000010fffff, 0x8200000000000020fffff, 0x41000000000100000fffff,
    0x82000000000200000fffff, 0x400010000000040000fffff, 0x800020000000080000fffff,
    0x1000000010800000000fffff, 0x2000000020400000000fffff, 0x4200000000000800000fffff,
    0x8020000000000400000fffff, 0x10010000004000000000fffff, 0x20100000008000000000fffff,
    0x40000002000001000000fffff, 0x80000001000002000000fffff]
/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 mask set 0 chunks.
-/
def candidate32CompactAuxiliary1218Q29MaskSet0Chunks : Array (Array ℕ) :=
  #[candidate32CompactAuxiliary1218Q29MaskSet0Part0]
/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 mask set 0. -/
def candidate32CompactAuxiliary1218Q29MaskSet0 : List ℕ :=
  groupedMaskChunkList candidate32CompactAuxiliary1218Q29MaskSet0Chunks

/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 mask set 1 part 0.
-/
def candidate32CompactAuxiliary1218Q29MaskSet1Part0 : Array ℕ :=
  #[0x3c00fffff, 0x11801fffff, 0x12401fffff, 0x21802fffff, 0x22402fffff, 0x30003fffff,
    0x44001800fffff, 0x44002400fffff, 0x44010001fffff, 0x44020002fffff, 0x88001800fffff,
    0x88002400fffff, 0x88010001fffff, 0x88020002fffff, 0xcc000000fffff, 0x110001800fffff,
    0x110002400fffff, 0x110010001fffff, 0x110020002fffff, 0x154000000fffff,
    0x198000000fffff, 0x220001800fffff, 0x220002400fffff, 0x220010001fffff,
    0x220020002fffff, 0x264000000fffff, 0x2a8000000fffff, 0x330000000fffff,
    0x1000001804fffff, 0x1000002404fffff, 0x1000010005fffff, 0x1000020006fffff]
/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 mask set 1 part 1.
-/
def candidate32CompactAuxiliary1218Q29MaskSet1Part1 : Array ℕ :=
  #[0x1044000004fffff, 0x1088000004fffff, 0x1110000004fffff, 0x1220000004fffff,
    0x2000001808fffff, 0x2000002408fffff, 0x2000010009fffff, 0x200002000afffff,
    0x2044000008fffff, 0x2088000008fffff, 0x2110000008fffff, 0x2220000008fffff,
    0x300000000cfffff, 0x500000005800fffff, 0x500000006400fffff, 0x500000014001fffff,
    0x500000024002fffff, 0x500044004000fffff, 0x500088004000fffff, 0x500110004000fffff,
    0x500220004000fffff, 0x501000004004fffff, 0x502000004008fffff, 0x880000009800fffff,
    0x88000000a400fffff, 0x880000018001fffff, 0x880000028002fffff, 0x880044008000fffff,
    0x880088008000fffff, 0x880110008000fffff, 0x880220008000fffff, 0x881000008004fffff]
/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 mask set 1 part 2.
-/
def candidate32CompactAuxiliary1218Q29MaskSet1Part2 : Array ℕ :=
  #[0x882000008008fffff, 0x44000000001880fffff, 0x44000000002480fffff,
    0x44000000010081fffff, 0x44000000020082fffff, 0x44000044000080fffff,
    0x44000088000080fffff, 0x44000110000080fffff, 0x44000220000080fffff,
    0x44001000000084fffff, 0x44002000000088fffff, 0x88000000001840fffff,
    0x88000000002440fffff, 0x88000000010041fffff, 0x88000000020042fffff,
    0x88000044000040fffff, 0x88000088000040fffff, 0x88000110000040fffff,
    0x88000220000040fffff, 0x88001000000044fffff, 0x88002000000048fffff,
    0x400200000001900fffff, 0x400200000002500fffff, 0x400200000010101fffff,
    0x400200000020102fffff, 0x400200044000100fffff, 0x400200088000100fffff,
    0x400200110000100fffff, 0x400200220000100fffff, 0x400201000000104fffff,
    0x400202000000108fffff, 0x800040000001a00fffff]
/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 mask set 1 part 3.
-/
def candidate32CompactAuxiliary1218Q29MaskSet1Part3 : Array ℕ :=
  #[0x800040000002600fffff, 0x800040000010201fffff, 0x800040000020202fffff,
    0x800040044000200fffff, 0x800040088000200fffff, 0x800040110000200fffff,
    0x800040220000200fffff, 0x800041000000204fffff, 0x800042000000208fffff,
    0x4100000000001810fffff, 0x4100000000002410fffff, 0x4100000000010011fffff,
    0x4100000000020012fffff, 0x4100000044000010fffff, 0x4100000088000010fffff,
    0x4100000110000010fffff, 0x4100000220000010fffff, 0x4100001000000014fffff,
    0x4100002000000018fffff, 0x8200000000001820fffff, 0x8200000000002420fffff,
    0x8200000000010021fffff, 0x8200000000020022fffff, 0x8200000044000020fffff,
    0x8200000088000020fffff, 0x8200000110000020fffff, 0x8200000220000020fffff,
    0x8200001000000024fffff, 0x8200002000000028fffff, 0x41000000000101800fffff,
    0x41000000000102400fffff, 0x41000000000110001fffff]
/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 mask set 1 part 4.
-/
def candidate32CompactAuxiliary1218Q29MaskSet1Part4 : Array ℕ :=
  #[0x41000000000120002fffff, 0x41000000044100000fffff, 0x41000000088100000fffff,
    0x41000000110100000fffff, 0x41000000220100000fffff, 0x41000001000100004fffff,
    0x41000002000100008fffff, 0x82000000000201800fffff, 0x82000000000202400fffff,
    0x82000000000210001fffff, 0x82000000000220002fffff, 0x82000000044200000fffff,
    0x82000000088200000fffff, 0x82000000110200000fffff, 0x82000000220200000fffff,
    0x82000001000200004fffff, 0x82000002000200008fffff, 0x400010000000041800fffff,
    0x400010000000042400fffff, 0x400010000000050001fffff, 0x400010000000060002fffff,
    0x400010000044040000fffff, 0x400010000088040000fffff, 0x400010000110040000fffff,
    0x400010000220040000fffff, 0x400010001000040004fffff, 0x400010002000040008fffff,
    0x800020000000081800fffff, 0x800020000000082400fffff, 0x800020000000090001fffff,
    0x8000200000000a0002fffff, 0x800020000044080000fffff]
/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 mask set 1 part 5.
-/
def candidate32CompactAuxiliary1218Q29MaskSet1Part5 : Array ℕ :=
  #[0x800020000088080000fffff, 0x800020000110080000fffff, 0x800020000220080000fffff,
    0x800020001000080004fffff, 0x800020002000080008fffff, 0x1000000010800001800fffff,
    0x1000000010800002400fffff, 0x1000000010800010001fffff, 0x1000000010800020002fffff,
    0x1000000010844000000fffff, 0x1000000010888000000fffff, 0x1000000010910000000fffff,
    0x1000000010a20000000fffff, 0x1000000011800000004fffff, 0x1000000012800000008fffff,
    0x2000000020400001800fffff, 0x2000000020400002400fffff, 0x2000000020400010001fffff,
    0x2000000020400020002fffff, 0x2000000020444000000fffff, 0x2000000020488000000fffff,
    0x2000000020510000000fffff, 0x2000000020620000000fffff, 0x2000000021400000004fffff,
    0x2000000022400000008fffff, 0x4200000000000801800fffff, 0x4200000000000802400fffff,
    0x4200000000000810001fffff, 0x4200000000000820002fffff, 0x4200000000044800000fffff,
    0x4200000000088800000fffff, 0x4200000000110800000fffff]
/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 mask set 1 part 6.
-/
def candidate32CompactAuxiliary1218Q29MaskSet1Part6 : Array ℕ :=
  #[0x4200000000220800000fffff, 0x4200000001000800004fffff, 0x4200000002000800008fffff,
    0x8020000000000401800fffff, 0x8020000000000402400fffff, 0x8020000000000410001fffff,
    0x8020000000000420002fffff, 0x8020000000044400000fffff, 0x8020000000088400000fffff,
    0x8020000000110400000fffff, 0x8020000000220400000fffff, 0x8020000001000400004fffff,
    0x8020000002000400008fffff, 0x10010000004000001800fffff, 0x10010000004000002400fffff,
    0x10010000004000010001fffff, 0x10010000004000020002fffff, 0x10010000004044000000fffff,
    0x10010000004088000000fffff, 0x10010000004110000000fffff, 0x10010000004220000000fffff,
    0x10010000005000000004fffff, 0x10010000006000000008fffff, 0x20100000008000001800fffff,
    0x20100000008000002400fffff, 0x20100000008000010001fffff, 0x20100000008000020002fffff,
    0x20100000008044000000fffff, 0x20100000008088000000fffff, 0x20100000008110000000fffff,
    0x20100000008220000000fffff, 0x20100000009000000004fffff]
/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 mask set 1 part 7.
-/
def candidate32CompactAuxiliary1218Q29MaskSet1Part7 : Array ℕ :=
  #[0x2010000000a000000008fffff, 0x40000002000001001800fffff, 0x40000002000001002400fffff,
    0x40000002000001010001fffff, 0x40000002000001020002fffff, 0x40000002000045000000fffff,
    0x40000002000089000000fffff, 0x40000002000111000000fffff, 0x40000002000221000000fffff,
    0x40000002001001000004fffff, 0x40000002002001000008fffff, 0x80000001000002001800fffff,
    0x80000001000002002400fffff, 0x80000001000002010001fffff, 0x80000001000002020002fffff,
    0x80000001000046000000fffff, 0x8000000100008a000000fffff, 0x80000001000112000000fffff,
    0x80000001000222000000fffff, 0x80000001001002000004fffff, 0x80000001002002000008fffff,
    0xd8000000c000fffff, 0x44500000004080fffff, 0x44880000008080fffff,
    0x88500000004040fffff, 0x88880000008040fffff, 0xcc0000000000c0fffff,
    0x400700000004100fffff, 0x400a80000008100fffff, 0x444200000000180fffff,
    0x488200000000140fffff, 0x800540000004200fffff]
/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 mask set 1 part 8.
-/
def candidate32CompactAuxiliary1218Q29MaskSet1Part8 : Array ℕ :=
  #[0x8008c0000008200fffff, 0x844040000000280fffff, 0x888040000000240fffff,
    0xc00240000000300fffff, 0x4100500000004010fffff, 0x4100880000008010fffff,
    0x4144000000000090fffff, 0x4188000000000050fffff, 0x4500200000000110fffff,
    0x4900040000000210fffff, 0x8200500000004020fffff, 0x8200880000008020fffff,
    0x82440000000000a0fffff, 0x8288000000000060fffff, 0x8600200000000120fffff,
    0x8a00040000000220fffff, 0xc300000000000030fffff, 0x41000500000104000fffff,
    0x41000880000108000fffff, 0x41044000000100080fffff, 0x41088000000100040fffff,
    0x41400200000100100fffff, 0x41800040000100200fffff, 0x45100000000100010fffff,
    0x49200000000100020fffff, 0x82000500000204000fffff, 0x82000880000208000fffff,
    0x82044000000200080fffff, 0x82088000000200040fffff, 0x82400200000200100fffff,
    0x82800040000200200fffff, 0x86100000000200010fffff]
/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 mask set 1 part 9.
-/
def candidate32CompactAuxiliary1218Q29MaskSet1Part9 : Array ℕ :=
  #[0x8a200000000200020fffff, 0xc3000000000300000fffff, 0x400010500000044000fffff,
    0x400010880000048000fffff, 0x400054000000040080fffff, 0x400098000000040040fffff,
    0x400410200000040100fffff, 0x400810040000040200fffff, 0x404110000000040010fffff,
    0x408210000000040020fffff, 0x441010000000140000fffff, 0x482010000000240000fffff,
    0x800020500000084000fffff, 0x800020880000088000fffff, 0x800064000000080080fffff,
    0x8000a8000000080040fffff, 0x800420200000080100fffff, 0x800820040000080200fffff,
    0x804120000000080010fffff, 0x808220000000080020fffff, 0x841020000000180000fffff,
    0x882020000000280000fffff, 0xc000300000000c0000fffff, 0x1000000510800004000fffff,
    0x1000000890800008000fffff, 0x1000044010800000080fffff, 0x1000088010800000040fffff,
    0x1000400210800000100fffff, 0x1000800050800000200fffff, 0x1004100010800000010fffff,
    0x1008200010800000020fffff, 0x1041000010800100000fffff]
/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 mask set 1 part 10.
-/
def candidate32CompactAuxiliary1218Q29MaskSet1Part10 : Array ℕ :=
  #[0x1082000010800200000fffff, 0x1400010010800040000fffff, 0x1800020010800080000fffff,
    0x2000000520400004000fffff, 0x20000008a0400008000fffff, 0x2000044020400000080fffff,
    0x2000088020400000040fffff, 0x2000400220400000100fffff, 0x2000800060400000200fffff,
    0x2004100020400000010fffff, 0x2008200020400000020fffff, 0x2041000020400100000fffff,
    0x2082000020400200000fffff, 0x2400010020400040000fffff, 0x2800020020400080000fffff,
    0x3000000030c00000000fffff, 0x4200000500000804000fffff, 0x4200000880000808000fffff,
    0x4200044000000800080fffff, 0x4200088000000800040fffff, 0x4200400200000800100fffff,
    0x4200800040000800200fffff, 0x4204100000000800010fffff, 0x4208200000000800020fffff,
    0x4241000000000900000fffff, 0x4282000000000a00000fffff, 0x4600010000000840000fffff,
    0x4a00020000000880000fffff, 0x5200000010800800000fffff, 0x6200000020400800000fffff,
    0x8020000500000404000fffff, 0x8020000880000408000fffff]
/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 mask set 1 part 11.
-/
def candidate32CompactAuxiliary1218Q29MaskSet1Part11 : Array ℕ :=
  #[0x8020044000000400080fffff, 0x8020088000000400040fffff, 0x8020400200000400100fffff,
    0x8020800040000400200fffff, 0x8024100000000400010fffff, 0x8028200000000400020fffff,
    0x8061000000000500000fffff, 0x80a2000000000600000fffff, 0x8420010000000440000fffff,
    0x8820020000000480000fffff, 0x9020000010800400000fffff, 0xa020000020400400000fffff,
    0xc220000000000c00000fffff, 0x10010000504000004000fffff, 0x10010000884000008000fffff,
    0x10010044004000000080fffff, 0x10010088004000000040fffff, 0x10010400204000000100fffff,
    0x10010800044000000200fffff, 0x10014100004000000010fffff, 0x10018200004000000020fffff,
    0x10051000004000100000fffff, 0x10092000004000200000fffff, 0x10410010004000040000fffff,
    0x10810020004000080000fffff, 0x11010000014800000000fffff, 0x12010000024400000000fffff,
    0x14210000004000800000fffff, 0x18030000004000400000fffff, 0x20100000508000004000fffff,
    0x20100000888000008000fffff, 0x20100044008000000080fffff]
/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 mask set 1 part 12.
-/
def candidate32CompactAuxiliary1218Q29MaskSet1Part12 : Array ℕ :=
  #[0x20100088008000000040fffff, 0x20100400208000000100fffff, 0x20100800048000000200fffff,
    0x20104100008000000010fffff, 0x20108200008000000020fffff, 0x20141000008000100000fffff,
    0x20182000008000200000fffff, 0x20500010008000040000fffff, 0x20900020008000080000fffff,
    0x21100000018800000000fffff, 0x22100000028400000000fffff, 0x24300000008000800000fffff,
    0x28120000008000400000fffff, 0x3011000000c000000000fffff, 0x40000002500001004000fffff,
    0x40000002880001008000fffff, 0x40000046000001000080fffff, 0x4000008a000001000040fffff,
    0x40000402200001000100fffff, 0x40000802040001000200fffff, 0x40004102000001000010fffff,
    0x40008202000001000020fffff, 0x40041002000001100000fffff, 0x40082002000001200000fffff,
    0x40400012000001040000fffff, 0x40800022000001080000fffff, 0x41000002010801000000fffff,
    0x42000002020401000000fffff, 0x44200002000001800000fffff, 0x48020002000001400000fffff,
    0x50010002004001000000fffff, 0x60100002008001000000fffff]
/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 mask set 1 part 13.
-/
def candidate32CompactAuxiliary1218Q29MaskSet1Part13 : Array ℕ :=
  #[0x80000001500002004000fffff, 0x80000001880002008000fffff, 0x80000045000002000080fffff,
    0x80000089000002000040fffff, 0x80000401200002000100fffff, 0x80000801040002000200fffff,
    0x80004101000002000010fffff, 0x80008201000002000020fffff, 0x80041001000002100000fffff,
    0x80082001000002200000fffff, 0x80400011000002040000fffff, 0x80800021000002080000fffff,
    0x81000001010802000000fffff, 0x82000001020402000000fffff, 0x84200001000002800000fffff,
    0x88020001000002400000fffff, 0x90010001004002000000fffff, 0xa0100001008002000000fffff,
    0xc0000003000003000000fffff]
/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 mask set 1 chunks.
-/
def candidate32CompactAuxiliary1218Q29MaskSet1Chunks : Array (Array ℕ) :=
  #[candidate32CompactAuxiliary1218Q29MaskSet1Part0,
    candidate32CompactAuxiliary1218Q29MaskSet1Part1,
    candidate32CompactAuxiliary1218Q29MaskSet1Part2,
    candidate32CompactAuxiliary1218Q29MaskSet1Part3,
    candidate32CompactAuxiliary1218Q29MaskSet1Part4,
    candidate32CompactAuxiliary1218Q29MaskSet1Part5,
    candidate32CompactAuxiliary1218Q29MaskSet1Part6,
    candidate32CompactAuxiliary1218Q29MaskSet1Part7,
    candidate32CompactAuxiliary1218Q29MaskSet1Part8,
    candidate32CompactAuxiliary1218Q29MaskSet1Part9,
    candidate32CompactAuxiliary1218Q29MaskSet1Part10,
    candidate32CompactAuxiliary1218Q29MaskSet1Part11,
    candidate32CompactAuxiliary1218Q29MaskSet1Part12,
    candidate32CompactAuxiliary1218Q29MaskSet1Part13]
/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 mask set 1. -/
def candidate32CompactAuxiliary1218Q29MaskSet1 : List ℕ :=
  groupedMaskChunkList candidate32CompactAuxiliary1218Q29MaskSet1Chunks

/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 mask set 2 part 0.
-/
def candidate32CompactAuxiliary1218Q29MaskSet2Part0 : Array ℕ :=
  #[0x0]
/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 mask set 2 chunks.
-/
def candidate32CompactAuxiliary1218Q29MaskSet2Chunks : Array (Array ℕ) :=
  #[candidate32CompactAuxiliary1218Q29MaskSet2Part0]
/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 mask set 2. -/
def candidate32CompactAuxiliary1218Q29MaskSet2 : List ℕ :=
  groupedMaskChunkList candidate32CompactAuxiliary1218Q29MaskSet2Chunks

/-- The candidate 32 compact auxiliary 1218 q 29 chunk set data used in the quadratic-form
certificates.
-/
def candidate32CompactAuxiliary1218Q29ChunkSet : ℕ → Array (Array ℕ)
  | 0 => candidate32CompactAuxiliary1218Q29MaskSet0Chunks
  | 1 => candidate32CompactAuxiliary1218Q29MaskSet1Chunks
  | 2 => candidate32CompactAuxiliary1218Q29MaskSet2Chunks
  | _ => #[]

/-- The candidate 32 compact auxiliary 1218 q 29 set data used in the quadratic-form certificates.
-/
def candidate32CompactAuxiliary1218Q29Set (r : ℕ) : List ℕ :=
  groupedMaskChunkList (candidate32CompactAuxiliary1218Q29ChunkSet r)

/-- The candidate 32 compact auxiliary 1218 q 29 classes data used in the quadratic-form
certificates.
-/
def candidate32CompactAuxiliary1218Q29Classes (r : ℕ) :=
  candidate32CompactAuxiliary1218Q29Set (candidate32CompactAuxiliary1218Q29Code r)

/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 words. -/
def candidate32CompactAuxiliary1218Q29Words (j : ℕ) : ℕ :=
  (#[freelyPackedNat%[0x421bc0,
            0x0830033ae5000010a00000019260ca5e8a4b500000007500001f3b9004700003],
          freelyPackedNat%[0xbac1d3da,
            0x500003520000002c80000000013a0000000ed4cacc01d0001e04f1d60118014c],
          freelyPackedNat%[0x5c41df9,
            0x700630b60041000000e7ab1a7c00a880001c00007c00b6004580070000031600],
          freelyPackedNat%[0x5240401a,
            0x4000008000db5040000004dc01bc2f0000000000000b1b005cc00ca001bab600],
          freelyPackedNat%[0x2bc34019,
            0x9e10000000bc800000009830019500002d21100494000007800c6fb6f8000098],
          freelyPackedNat%[0xdeddc01a,
            0x600120013462a0dd34a000024600448009519798030a0000249ce000056400aa],
          freelyPackedNat%[0x44401a,
            0xdc09b662260000128008a80000000007400e30000000006980040000062138b7],
          freelyPackedNat%[0x3fc0801a,
            0xa454ec00ce00002bd83000009800b1b5466002b6fc000000306da68e727c0035],
          freelyPackedNat%[0x3fc01a,
            0x29cad000008fdbcfc000c00000e1007072200003200000ac05000007d0000000],
          freelyPackedNat%[0xd9bfacbb,
            0x00b00252ae0052400f700724b4000000000003ea3c00a600624002f168011800],
          freelyPackedNat%[0xd1803900,
            0x095800ca000071c00e0001d8008d000d0000061001454bb08fc0000000021d2f],
          freelyPackedNat%[0xd4000a60,
            0x06c0003842a9b92febc000ac006f3259c00000026c000000001d400000028918],
          freelyPackedNat%[0xd931db20,
            0x0aa0000000003d2d000002bc00000062872fc519eea40000000cc00005179600],
          freelyPackedNat%[0xd6001e23,
            0x10000000001d1e800000000000ad1800000a9000000000bf0038b1e990f20a86],
          freelyPackedNat%[0xd5800014,
            0x800002f800000a80090000013bcf002e9a20047557760003de00135278020987],
          freelyPackedNat%[0xd38f4001,
            0x70025c0000b600001b81b6357e0012d7250b00012d09240016666f6000022600],
          freelyPackedNat%[0xcc582a00,
            0x00000043b700001f000528000062910000000c74b4aa00004f000006b0020000],
          freelyPackedNat%[0xcf8a401c,
            0xa0000000000000000a0003323400a691408009eb757b6b00035b8710000214d0],
          freelyPackedNat%[0xcd558000,
            0x000618c249160014e2e8b8000000b8800014200000001e563b001122e1af2400],
          freelyPackedNat%[0x35258001,
            0x0000000051005ca4c7cc7800014f33b6e8600040000000da001710300678e9c3],
          freelyPackedNat%[0x3ace52,
            0x15400000009380000f00000000d721cb80180df2005000000019b09596c40162],
          freelyPackedNat%[0x58e4c349,
            0xa398000000000e064c40036a8e00e68000000000000000b3002fb0f006817279],
          freelyPackedNat%[0x17c0,
            0x0006d5c574bd8028cd4e20000130005b800001f22c00000032dd10ba76840000],
          freelyPackedNat%[0xb8718880,
            0x07317d2600363ba70000008a6c950900000f20000102002a000330c0066c0120],
          freelyPackedNat%[0x55801fa0,
            0x200055a4240057d100000000006905003040000160000061800015d006bc0000],
          freelyPackedNat%[0xc808c004,
            0x1000000000a000000473b800016a00000000000000000027658012c1bf440001],
          freelyPackedNat%[0x438ec000,
            0x0ad000000000134001bbb24413ba284aa7fae002ec00cf00732af142ee700ca1],
          9223372036956487680] :
        Array ℕ).getD
    j 0

/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 masks part 0. -/
def candidate32CompactAuxiliary1218Q29MasksPart0 : Array ℕ :=
  #[0, 6443499519, 9664724991, 16107175935, 68721573887, 75164024831, 78385250303,
    137442099199, 143884550143, 147105775615, 206162624511, 1196268652068863,
    1196275094519807, 1196278315745279, 1196337372594175, 1196406093119487,
    2392537303089151, 2392543745540095, 2392546966765567, 2392606023614463,
    2392674744139775, 3588805954109439, 4785074605129727, 4785081047580671,
    4785084268806143, 4785143325655039, 4785212046180351, 5981343256150015,
    7177611907170303, 9570149209210879, 9570155651661823, 9570158872887295,
    9570217929736191, 9570286650261503, 10766417860231167, 11962686511251455,
    14355223813292031, 72057594043170815, 72057600485621759, 72057603706847231,
    72057662763696127, 72057731484221439, 73253862694191103, 74450131345211391,
    76842668647251967, 81627743251333119, 144115188085293055, 144115194527743999,
    144115197748969471, 144115256805818367, 144115325526343679, 145311456736313343,
    146507725387333631, 148900262689374207, 153685337293455359, 216172782127415295,
    92233720385728675839, 92233720392171126783, 92233720395392352255,
    92233720454449201151, 92233720523169726463, 92234916654379696127,
    92236112923030716415, 92238505460332756991]
/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 masks part 1. -/
def candidate32CompactAuxiliary1218Q29MasksPart1 : Array ℕ :=
  #[92243290534936838143, 92305777979770798079, 92377835573812920319,
    156797324660891975679, 156797324667334426623, 156797324670555652095,
    156797324729612500991, 156797324798333026303, 156798520929542995967,
    156799717198194016255, 156802109735496056831, 156806894810100137983,
    156869382254934097919, 156941439848976220159, 249031045046619602943,
    20070057552196127424511, 20070057552202569875455, 20070057552205791100927,
    20070057552264847949823, 20070057552333568475135, 20070058748464778444799,
    20070059944733429465087, 20070062337270731505663, 20070067122345335586815,
    20070129609790169546751, 20070201667384211668991, 20162291272581855051775,
    20226854876857018351615, 40140115104392052473855, 40140115104398494924799,
    40140115104401716150271, 40140115104460772999167, 40140115104529493524479,
    40140116300660703494143, 40140117496929354514431, 40140119889466656555007,
    40140124674541260636159, 40140187161986094596095, 40140259219580136718335,
    40232348824777780101119, 40296912429052943400959, 60210172656588178849791,
    302268348391804982263807, 302268348391811424714751, 302268348391814645940223,
    302268348391873702789119, 302268348391942423314431, 302268349588073633284095,
    302268350784342284304383, 302268353176879586344959, 302268357961954190426111,
    302268420449399024386047, 302268492506993066508287, 302360582112190709891071,
    302425145716465873190911, 322338405944001108639743, 342408463496197033689087,
    604467521493333552660479, 604467521493339995111423, 604467521493343216336895,
    604467521493402273185791, 604467521493470993711103, 604467522689602203680767,
    604467523885870854701055]
/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 masks part 2. -/
def candidate32CompactAuxiliary1218Q29MasksPart2 : Array ℕ :=
  #[604467526278408156741631, 604467531063482760822783, 604467593550927594782719,
    604467665608521636904959, 604559755213719280287743, 604624318817994443587583,
    624537579045529679036415, 644607636597725604085759, 906735869885138533875711,
    4911261142184431040069631, 4911261142184437482520575, 4911261142184440703746047,
    4911261142184499760594943, 4911261142184568481120255, 4911261143380699691089919,
    4911261144576968342110207, 4911261146969505644150783, 4911261151754580248231935,
    4911261214242025082191871, 4911261286299619124314111, 4911353375904816767696895,
    4911417939509091930996735, 4931331199736627166445567, 4951401257288823091494911,
    5213529490576236021284863, 5515728663677764591681535, 9822522284368862079090687,
    9822522284368868521541631, 9822522284368871742767103, 9822522284368930799615999,
    9822522284368999520141311, 9822522285565130730110975, 9822522286761399381131263,
    9822522289153936683171839, 9822522293939011287252991, 9822522356426456121212927,
    9822522428484050163335167, 9822614518089247806717951, 9822679081693522970017791,
    9842592341921058205466623, 9862662399473254130515967, 10124790632760667060305919,
    10426989805862195630702591, 14733783426553293118111743, 78580178274951995868577791,
    78580178274952002311028735, 78580178274952005532254207, 78580178274952064589103103,
    78580178274952133309628415, 78580178276148264519598079, 78580178277344533170618367,
    78580178279737070472658943, 78580178284522145076740095, 78580178347009589910700031,
    78580178419067183952822271, 78580270508672381596205055, 78580335072276656759504895,
    78600248332504191994953727, 78620318390056387920003071, 78882446623343800849793023,
    79184645796445329420189695, 83491439417136426907598847, 88402700559320857946619903,
    157160356549903991736107007]
/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 masks part 3. -/
def candidate32CompactAuxiliary1218Q29MasksPart3 : Array ℕ :=
  #[157160356549903998178557951, 157160356549904001399783423, 157160356549904060456632319,
    157160356549904129177157631, 157160356551100260387127295, 157160356552296529038147583,
    157160356554689066340188159, 157160356559474140944269311, 157160356621961585778229247,
    157160356694019179820351487, 157160448783624377463734271, 157160513347228652627034111,
    157180426607456187862482943, 157200496665008383787532287, 157462624898295796717322239,
    157764824071397325287718911, 162071617692088422775128063, 166982878834272853814149119,
    235740534824855987603636223, 1237944761651863419423293439,
    1237944761651863425865744383, 1237944761651863429086969855,
    1237944761651863488143818751, 1237944761651863556864344063,
    1237944761653059688074313727, 1237944761654255956725334015,
    1237944761656648494027374591, 1237944761661433568631455743,
    1237944761723921013465415679, 1237944761795978607507537919,
    1237944853885583805150920703, 1237944918449188080314220543,
    1237964831709415615549669375, 1237984901766967811474718719,
    1238247030000255224404508671, 1238549229173356752974905343,
    1242856022794047850462314495, 1247767283936232281501335551,
    1316524939926815415290822655, 1395105118201767411158351871,
    2475889523303726838845538303, 2475889523303726845287989247,
    2475889523303726848509214719, 2475889523303726907566063615,
    2475889523303726976286588927, 2475889523304923107496558591,
    2475889523306119376147578879, 2475889523308511913449619455,
    2475889523313296988053700607, 2475889523375784432887660543,
    2475889523447842026929782783, 2475889615537447224573165567,
    2475889680101051499736465407, 2475909593361279034971914239,
    2475929663418831230896963583, 2476191791652118643826753535,
    2476493990825220172397150207, 2480800784445911269884559359,
    2485712045588095700923580415, 2554469701578678834713067519,
    2633049879853630830580596735, 3713834284955590258267783167,
    4951760158330471401223356415, 4951760158330471407665807359]
/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 masks part 4. -/
def candidate32CompactAuxiliary1218Q29MasksPart4 : Array ℕ :=
  #[4951760158330471410887032831, 4951760158330471469943881727,
    4951760158330471538664407039, 4951760158331667669874376703,
    4951760158332863938525396991, 4951760158335256475827437567,
    4951760158340041550431518719, 4951760158402528995265478655,
    4951760158474586589307600895, 4951760250564191786950983679,
    4951760315127796062114283519, 4951780228388023597349732351,
    4951800298445575793274781695, 4952062426678863206204571647,
    4952364625851964734774968319, 4956671419472655832262377471,
    4961582680614840263301398527, 5030340336605423397090885631,
    5108920514880375392958414847, 6189704919982334820645601279,
    7427649681634198240067846143, 9903520316606899606917218303,
    9903520316606899613359669247, 9903520316606899616580894719,
    9903520316606899675637743615, 9903520316606899744358268927,
    9903520316608095875568238591, 9903520316609292144219258879,
    9903520316611684681521299455, 9903520316616469756125380607,
    9903520316678957200959340543, 9903520316751014795001462783,
    9903520408840619992644845567, 9903520473404224267808145407,
    9903540386664451803043594239, 9903560456722003998968643583,
    9903822584955291411898433535, 9904124784128392940468830207,
    9908431577749084037956239359, 9913342838891268468995260415,
    9982100494881851602784747519, 10060680673156803598652276735,
    11141465078258763026339463167, 12379409839910626445761708031,
    14855280474937371008139526143, 20426010648208783331929620479,
    20426010648208783338372071423, 20426010648208783341593296895,
    20426010648208783400650145791, 20426010648208783469370671103,
    20426010648209979600580640767, 20426010648211175869231661055,
    20426010648213568406533701631, 20426010648218353481137782783,
    20426010648280840925971742719, 20426010648352898520013864959,
    20426010740442503717657247743, 20426010805006107992820547583,
    20426030718266335528055996415, 20426050788323887723981045759,
    20426312916557175136910835711, 20426615115730276665481232383,
    20430921909350967762968641535, 20435833170493152194007662591]
/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 masks part 5. -/
def candidate32CompactAuxiliary1218Q29MasksPart5 : Array ℕ :=
  #[20504590826483735327797149695, 20583171004758687323664678911,
    21663955409860646751351865343, 22901900171512510170774110207,
    25377770806539254733151928319, 30329530964815682938845790207,
    39652766883359841328410132479, 39652766883359841334852583423,
    39652766883359841338073808895, 39652766883359841397130657791,
    39652766883359841465851183103, 39652766883361037597061152767,
    39652766883362233865712173055, 39652766883364626403014213631,
    39652766883369411477618294783, 39652766883431898922452254719,
    39652766883503956516494376959, 39652766975593561714137759743,
    39652767040157165989301059583, 39652786953417393524536508415,
    39652807023474945720461557759, 39653069151708233133391347711,
    39653371350881334661961744383, 39657678144502025759449153535,
    39662589405644210190488174591, 39731347061634793324277661695,
    39809927239909745320145190911, 40890711645011704747832377343,
    42128656406663568167254622207, 44604527041690312729632440319,
    49556287199966740935326302207, 60078777531568624660338704383,
    79247505327666402036492009471, 79247505327666402042934460415,
    79247505327666402046155685887, 79247505327666402105212534783,
    79247505327666402173933060095, 79247505327667598305143029759,
    79247505327668794573794050047, 79247505327671187111096090623,
    79247505327675972185700171775, 79247505327738459630534131711,
    79247505327810517224576253951, 79247505419900122422219636735,
    79247505484463726697382936575, 79247525397723954232618385407,
    79247545467781506428543434751, 79247807596014793841473224703,
    79248109795187895370043621375, 79252416588808586467531030527,
    79257327849950770898570051583, 79326085505941354032359538687,
    79404665684216306028227067903, 80485450089318265455914254335,
    81723394850970128875336499199, 84199265485996873437714317311,
    89151025644273301643408179199, 99673515975875185368420581375,
    118900272211026243364901093375, 158765810038926481008117153791,
    158765810038926481014559604735, 158765810038926481017780830207,
    158765810038926481076837679103, 158765810038926481145558204415]
/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 masks part 6. -/
def candidate32CompactAuxiliary1218Q29MasksPart6 : Array ℕ :=
  #[158765810038927677276768174079, 158765810038928873545419194367,
    158765810038931266082721234943, 158765810038936051157325316095,
    158765810038998538602159276031, 158765810039070596196201398271,
    158765810131160201393844781055, 158765810195723805669008080895,
    158765830108984033204243529727, 158765850179041585400168579071,
    158766112307274872813098369023, 158766414506447974341668765695,
    158770721300068665439156174847, 158775632561210849870195195903,
    158844390217201433003984683007, 158922970395476384999852212223,
    160003754800578344427539398655, 161241699562230207846961643519,
    163717570197256952409339461631, 168669330355533380615033323519,
    179191820687135264340045725695, 198418576922286322336526237695,
    238013315366592883044608114687, 316912650647353178325068546047,
    316912650647353178331510996991, 316912650647353178334732222463,
    316912650647353178393789071359, 316912650647353178462509596671,
    316912650647354374593719566335, 316912650647355570862370586623,
    316912650647357963399672627199, 316912650647362748474276708351,
    316912650647425235919110668287, 316912650647497293513152790527,
    316912650739586898710796173311, 316912650804150502985959473151,
    316912670717410730521194921983, 316912690787468282717119971327,
    316912952915701570130049761279, 316913255114874671658620157951,
    316917561908495362756107567103, 316922473169637547187146588159,
    316991230825628130320936075263, 317069811003903082316803604479,
    318150595409005041744490790911, 319388540170656905163913035775,
    321864410805683649726290853887, 326816170963960077931984715775,
    337338661295561961656997117951, 356565417530713019653477629951,
    396160155975019580361559506943, 475678460686279659333184651263,
    633825300409262641112077565951, 633825300409262641118520016895,
    633825300409262641121741242367, 633825300409262641180798091263,
    633825300409262641249518616575, 633825300409263837380728586239,
    633825300409265033649379606527, 633825300409267426186681647103,
    633825300409272211261285728255, 633825300409334698706119688191,
    633825300409406756300161810431, 633825300501496361497805193215]
/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 masks part 7. -/
def candidate32CompactAuxiliary1218Q29MasksPart7 : Array ℕ :=
  #[633825300566059965772968493055, 633825320479320193308203941887,
    633825340549377745504128991231, 633825602677611032917058781183,
    633825904876784134445629177855, 633830211670404825543116587007,
    633835122931547009974155608063, 633903880587537593107945095167,
    633982460765812545103812624383, 635063245170914504531499810815,
    636301189932566367950922055679, 638777060567593112513299873791,
    643728820725869540718993735679, 654251311057471424444006137855,
    673478067292622482440486649855, 713072805736929043148568526847,
    792591110448189122120193671167, 950737951056615819437145063423]

/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 masks. -/
def candidate32CompactAuxiliary1218Q29Masks (j : ℕ) : ℕ :=
  let part :=
    match j / 64 with
    | 0 => candidate32CompactAuxiliary1218Q29MasksPart0
    | 1 => candidate32CompactAuxiliary1218Q29MasksPart1
    | 2 => candidate32CompactAuxiliary1218Q29MasksPart2
    | 3 => candidate32CompactAuxiliary1218Q29MasksPart3
    | 4 => candidate32CompactAuxiliary1218Q29MasksPart4
    | 5 => candidate32CompactAuxiliary1218Q29MasksPart5
    | 6 => candidate32CompactAuxiliary1218Q29MasksPart6
    | 7 => candidate32CompactAuxiliary1218Q29MasksPart7
    | _ => #[]
  part.getD (j % 64) 0

/-- The packed integer data used for candidate 32 compact auxiliary 1218 q 29 mask. -/
def candidate32CompactAuxiliary1218Q29Mask (i : ℕ) :=
  candidate32CompactAuxiliary1218Q29Masks
    (((candidate32CompactAuxiliary1218Q29Words (i / 32)) >>> (9 * (i % 32))) % 512)

/-- The candidate 32 compact auxiliary 1218 q 29 choice data used in the quadratic-form
certificates.
-/
def candidate32CompactAuxiliary1218Q29Choice : SplitPrimeChart 29 → ℕ
  | .inl (a, b) => candidate32CompactAuxiliary1218Q29Mask (29 * a.val + b.val)
  | .inr (.inl z) => candidate32CompactAuxiliary1218Q29Mask (841 + z.val)
  | .inr (.inr b) => candidate32CompactAuxiliary1218Q29Mask (if b then 870 else 871)

end Freely290
