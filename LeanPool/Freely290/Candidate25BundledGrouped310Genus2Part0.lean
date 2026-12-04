/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.CompactGroupedCosetTransfer
public import LeanPool.Freely290.DetFiftyEightPeriodicFamily
public import LeanPool.Freely290.GroupedMaskChunkMembership

/-! # Candidate 25 bundled grouped 310 genus 2 part 0

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 frames genus
certificate.
-/
def candidate25BundledGrouped310Genus2Frames (i : Fin 39) : Matrix (Fin 3) (Fin 3) ℤ :=
  (#[![![0, -310, 310], ![155, 310, 310], ![155, 0, 0]],
          ![![0, 310, -310], ![155, -155, -310], ![155, 155, 0]],
          ![![310, 62, 62], ![0, 124, 434], ![0, -186, 124]],
          ![![124, -217, -496], ![124, -217, 124], ![-62, -279, -62]],
          ![![124, 341, 496], ![124, 341, -124], ![-62, 217, 62]],
          ![![0, 310, -310], ![248, 124, -62], ![62, -124, -248]],
          ![![0, -310, 310], ![248, 124, 62], ![62, 186, 248]],
          ![![20, 430, 470], ![-60, 260, -170], ![-150, 30, 40]],
          ![![20, -410, -470], ![-60, -320, 170], ![-150, -180, -40]],
          ![![50, -500, -190], ![120, 40, 350], ![-80, -130, 180]],
          ![![50, 550, 190], ![120, 80, -350], ![-80, 50, -180]],
          ![![310, 20, -50], ![0, -200, -430], ![0, -270, -100]],
          ![![30, 470, 430], ![140, -80, 250], ![160, 130, 20]],
          ![![30, -440, -430], ![140, 220, -250], ![160, 30, -20]],
          ![![40, 230, 550], ![-240, -140, 110], ![-90, 180, 80]],
          ![![40, -190, -550], ![-240, -100, -110], ![-90, -270, -80]],
          ![![170, -50, -470], ![-180, -20, -250], ![-80, -250, -180]],
          ![![170, 220, 470], ![-180, -160, 250], ![-80, 170, 180]],
          ![![20, 355, 520], ![20, 355, -100], ![-130, 95, 30]],
          ![![20, -335, -520], ![20, -335, 100], ![-130, -225, -30]],
          ![![70, -370, 170], ![160, -115, -320], ![-50, -245, -210]],
          ![![70, 440, -170], ![160, 275, 320], ![-50, 195, 210]],
          ![![140, -65, 400], ![60, 415, 260], ![-90, 75, 230]],
          ![![140, 205, -400], ![60, -355, -260], ![-90, -165, -230]],
          ![![130, 20, -490], ![140, 415, 140], ![-50, 195, -50]],
          ![![130, 110, 490], ![140, -275, -140], ![-50, -245, 50]],
          ![![120, -395, 20], ![-80, 5, 400], ![-130, -205, 30]],
          ![![120, 515, -20], ![-80, -85, -400], ![-130, 75, -30]],
          ![![270, 40, 230], ![-40, -425, -80], ![-50, -105, 210]],
          ![![270, 230, -230], ![-40, 385, 80], ![-50, 55, -210]],
          ![![200, -125, 260], ![-160, -365, 40], ![-70, 5, 250]],
          ![![200, 325, -260], ![-160, 205, -40], ![-70, -75, -250]],
          ![![70, 512, -26], ![160, -52, -334], ![-50, -38, -256]],
          ![![70, -442, 26], ![160, 212, 334], ![-50, -12, 256]],
          ![![310, 92, 94], ![0, 227, 424], ![0, -126, 188]],
          ![![270, -148, -146], ![-40, -272, 226], ![-50, -278, -136]],
          ![![270, 418, 146], ![-40, 232, -226], ![-50, 228, 136]],
          ![![200, 514, 118], ![-160, 184, -82], ![-70, 158, 216]],
          ![![200, -314, -118], ![-160, -344, 82], ![-70, -228, -216]]] :
        Array (Matrix (Fin 3) (Fin 3) ℤ)).getD
    i.val 0

theorem candidate25BundledGrouped310Genus2Gram :
    ∀ i : Fin 39,
      scaledMatrixTransferCheck (detFiftyEightFamilySources 0)
          (detFiftyEightFamilySources 2) (candidate25BundledGrouped310Genus2Frames i)
          310 =
        true :=
  by decide +kernel

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 2 code
genus certificate.
-/
def candidate25BundledGrouped310Genus2Q2Code (j : ℕ) : ℕ :=
  (#[0, 0] : Array ℕ).getD j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 2 mask set
0 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q2MaskSet0 : List ℕ :=
  [528281239525, 528281239526, 549755813884]
/-- The residue classes or their indices for candidate 25 bundled grouped 310 genus 2 q 2 set. -/
def candidate25BundledGrouped310Genus2Q2Set (r : ℕ) : List ℕ :=
  match r with
  | 0 => candidate25BundledGrouped310Genus2Q2MaskSet0
  | _ => []

/-- The residue classes or their indices for candidate 25 bundled grouped 310 genus 2 q 2 classes.
-/
def candidate25BundledGrouped310Genus2Q2Classes (r : ℕ) :=
  candidate25BundledGrouped310Genus2Q2Set (candidate25BundledGrouped310Genus2Q2Code r)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 2 words
genus certificate.
-/
def candidate25BundledGrouped310Genus2Q2Words (j : ℕ) : ℕ :=
  (#[90] : Array ℕ).getD j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 2 masks
genus certificate.
-/
def candidate25BundledGrouped310Genus2Q2Masks (j : ℕ) : ℕ :=
  (#[528281239525, 528281239526, 549755813884] : Array ℕ).getD j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 2 mask
genus certificate.
-/
def candidate25BundledGrouped310Genus2Q2Mask (i : ℕ) :=
  candidate25BundledGrouped310Genus2Q2Masks
    (((candidate25BundledGrouped310Genus2Q2Words (i / 32)) >>> (2 * (i % 32))) % 4)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 2 choice
genus certificate.
-/
def candidate25BundledGrouped310Genus2Q2Choice : SplitPrimeChart 2 → ℕ
  | .inl (a, b) => candidate25BundledGrouped310Genus2Q2Mask (2 * a.val + b.val)
  | .inr (.inl z) => candidate25BundledGrouped310Genus2Q2Mask (4 + z.val)
  | .inr (.inr b) => candidate25BundledGrouped310Genus2Q2Mask (if b then 6 else 7)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 5 code
genus certificate.
-/
def candidate25BundledGrouped310Genus2Q5Code (j : ℕ) : ℕ :=
  (#[0, 1, 2, 2, 1] : Array ℕ).getD j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 5 mask set
0 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q5MaskSet0 : List ℕ :=
  [4294967175, 4294967179, 4294967187, 4294967203, 4294967235, 549755813763]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 5 mask set
1 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q5MaskSet1 : List ℕ :=
  [4294967183, 4294967191, 4294967195, 4294967207, 4294967211, 4294967219, 4294967239,
    4294967243, 4294967251, 4294967267, 549755813767, 549755813771, 549755813779,
    549755813795, 549755813827]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 5 mask set
2 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q5MaskSet2 : List ℕ :=
  [0]
/-- The residue classes or their indices for candidate 25 bundled grouped 310 genus 2 q 5 set. -/
def candidate25BundledGrouped310Genus2Q5Set (r : ℕ) : List ℕ :=
  match r with
  | 0 => candidate25BundledGrouped310Genus2Q5MaskSet0
  | 1 => candidate25BundledGrouped310Genus2Q5MaskSet1
  | 2 => candidate25BundledGrouped310Genus2Q5MaskSet2
  | _ => []

/-- The residue classes or their indices for candidate 25 bundled grouped 310 genus 2 q 5 classes.
-/
def candidate25BundledGrouped310Genus2Q5Classes (r : ℕ) :=
  candidate25BundledGrouped310Genus2Q5Set (candidate25BundledGrouped310Genus2Q5Code r)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 5 words
genus certificate.
-/
def candidate25BundledGrouped310Genus2Q5Words (j : ℕ) : ℕ :=
  (#[45913924097794554475373540333994111613755458001] : Array ℕ).getD j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 5 masks
genus certificate.
-/
def candidate25BundledGrouped310Genus2Q5Masks (j : ℕ) : ℕ :=
  (#[0, 4294967175, 4294967179, 4294967183, 4294967187, 4294967191, 4294967195,
          4294967203, 4294967207, 4294967211, 4294967219, 4294967235, 4294967239,
          4294967243, 4294967251, 4294967267, 549755813763, 549755813767, 549755813771,
          549755813779, 549755813795, 549755813827] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 5 mask
genus certificate.
-/
def candidate25BundledGrouped310Genus2Q5Mask (i : ℕ) :=
  candidate25BundledGrouped310Genus2Q5Masks
    (((candidate25BundledGrouped310Genus2Q5Words (i / 32)) >>> (5 * (i % 32))) % 32)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 5 choice
genus certificate.
-/
def candidate25BundledGrouped310Genus2Q5Choice : SplitPrimeChart 5 → ℕ
  | .inl (a, b) => candidate25BundledGrouped310Genus2Q5Mask (5 * a.val + b.val)
  | .inr (.inl z) => candidate25BundledGrouped310Genus2Q5Mask (25 + z.val)
  | .inr (.inr b) => candidate25BundledGrouped310Genus2Q5Mask (if b then 30 else 31)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 code
genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31Code (j : ℕ) : ℕ :=
  (#[0, 1, 1, 2, 1, 1, 2, 1, 1, 1, 1, 2, 2, 2, 1, 2, 1, 2, 1, 1, 1, 2, 2, 2, 2, 1, 2, 2,
          1, 2, 2] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 mask
set 0 part 0 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MaskSet0Part0 : Array ℕ :=
  #[0xff, 0x17f, 0x27f, 0x47f, 0x87f, 0x107f, 0x207f, 0x407f, 0x807f, 0x1007f, 0x2007f,
    0x4007f, 0x8007f, 0x10007f, 0x20007f, 0x40007f, 0x80007f, 0x100007f, 0x200007f,
    0x400007f, 0x800007f, 0x1000007f, 0x2000007f, 0x4000007f, 0x8000007f, 0x10000007f,
    0x20000007f, 0x40000007f, 0x80000007f, 0x100000007f, 0x200000007f, 0x400000007f]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 mask
set 0 chunks genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MaskSet0Chunks : Array (Array ℕ) :=
  #[candidate25BundledGrouped310Genus2Q31MaskSet0Part0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 mask
set 0 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MaskSet0 : List ℕ :=
  groupedMaskChunkList candidate25BundledGrouped310Genus2Q31MaskSet0Chunks

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 mask
set 1 part 0 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MaskSet1Part0 : Array ℕ :=
  #[0x1ff, 0x2ff, 0x37f, 0x4ff, 0x57f, 0x67f, 0x8ff, 0x97f, 0xa7f, 0xc7f, 0x10ff, 0x117f,
    0x127f, 0x147f, 0x187f, 0x20ff, 0x217f, 0x227f, 0x247f, 0x287f, 0x307f, 0x40ff,
    0x417f, 0x427f, 0x447f, 0x487f, 0x507f, 0x607f, 0x80ff, 0x817f, 0x827f, 0x847f]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 mask
set 1 part 1 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MaskSet1Part1 : Array ℕ :=
  #[0x887f, 0x907f, 0xa07f, 0xc07f, 0x100ff, 0x1017f, 0x1027f, 0x1047f, 0x1087f, 0x1107f,
    0x1207f, 0x1407f, 0x1807f, 0x200ff, 0x2017f, 0x2027f, 0x2047f, 0x2087f, 0x2107f,
    0x2207f, 0x2407f, 0x2807f, 0x3007f, 0x400ff, 0x4017f, 0x4027f, 0x4047f, 0x4087f,
    0x4107f, 0x4207f, 0x4407f, 0x4807f]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 mask
set 1 part 2 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MaskSet1Part2 : Array ℕ :=
  #[0x5007f, 0x6007f, 0x800ff, 0x8017f, 0x8027f, 0x8047f, 0x8087f, 0x8107f, 0x8207f,
    0x8407f, 0x8807f, 0x9007f, 0xa007f, 0xc007f, 0x1000ff, 0x10017f, 0x10027f, 0x10047f,
    0x10087f, 0x10107f, 0x10207f, 0x10407f, 0x10807f, 0x11007f, 0x12007f, 0x14007f,
    0x18007f, 0x2000ff, 0x20017f, 0x20027f, 0x20047f, 0x20087f]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 mask
set 1 part 3 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MaskSet1Part3 : Array ℕ :=
  #[0x20107f, 0x20207f, 0x20407f, 0x20807f, 0x21007f, 0x22007f, 0x24007f, 0x28007f,
    0x30007f, 0x4000ff, 0x40017f, 0x40027f, 0x40047f, 0x40087f, 0x40107f, 0x40207f,
    0x40407f, 0x40807f, 0x41007f, 0x42007f, 0x44007f, 0x48007f, 0x50007f, 0x60007f,
    0x8000ff, 0x80017f, 0x80027f, 0x80047f, 0x80087f, 0x80107f, 0x80207f, 0x80407f]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 mask
set 1 part 4 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MaskSet1Part4 : Array ℕ :=
  #[0x80807f, 0x81007f, 0x82007f, 0x84007f, 0x88007f, 0x90007f, 0xa0007f, 0xc0007f,
    0x10000ff, 0x100017f, 0x100027f, 0x100047f, 0x100087f, 0x100107f, 0x100207f,
    0x100407f, 0x100807f, 0x101007f, 0x102007f, 0x104007f, 0x108007f, 0x110007f,
    0x120007f, 0x140007f, 0x180007f, 0x20000ff, 0x200017f, 0x200027f, 0x200047f,
    0x200087f, 0x200107f, 0x200207f]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 mask
set 1 part 5 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MaskSet1Part5 : Array ℕ :=
  #[0x200407f, 0x200807f, 0x201007f, 0x202007f, 0x204007f, 0x208007f, 0x210007f,
    0x220007f, 0x240007f, 0x280007f, 0x300007f, 0x40000ff, 0x400017f, 0x400027f,
    0x400047f, 0x400087f, 0x400107f, 0x400207f, 0x400407f, 0x400807f, 0x401007f,
    0x402007f, 0x404007f, 0x408007f, 0x410007f, 0x420007f, 0x440007f, 0x480007f,
    0x500007f, 0x600007f, 0x80000ff, 0x800017f]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 mask
set 1 part 6 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MaskSet1Part6 : Array ℕ :=
  #[0x800027f, 0x800047f, 0x800087f, 0x800107f, 0x800207f, 0x800407f, 0x800807f,
    0x801007f, 0x802007f, 0x804007f, 0x808007f, 0x810007f, 0x820007f, 0x840007f,
    0x880007f, 0x900007f, 0xa00007f, 0xc00007f, 0x100000ff, 0x1000017f, 0x1000027f,
    0x1000047f, 0x1000087f, 0x1000107f, 0x1000207f, 0x1000407f, 0x1000807f, 0x1001007f,
    0x1002007f, 0x1004007f, 0x1008007f, 0x1010007f]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 mask
set 1 part 7 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MaskSet1Part7 : Array ℕ :=
  #[0x1020007f, 0x1040007f, 0x1080007f, 0x1100007f, 0x1200007f, 0x1400007f, 0x1800007f,
    0x200000ff, 0x2000017f, 0x2000027f, 0x2000047f, 0x2000087f, 0x2000107f, 0x2000207f,
    0x2000407f, 0x2000807f, 0x2001007f, 0x2002007f, 0x2004007f, 0x2008007f, 0x2010007f,
    0x2020007f, 0x2040007f, 0x2080007f, 0x2100007f, 0x2200007f, 0x2400007f, 0x2800007f,
    0x3000007f, 0x400000ff, 0x4000017f, 0x4000027f]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 mask
set 1 part 8 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MaskSet1Part8 : Array ℕ :=
  #[0x4000047f, 0x4000087f, 0x4000107f, 0x4000207f, 0x4000407f, 0x4000807f, 0x4001007f,
    0x4002007f, 0x4004007f, 0x4008007f, 0x4010007f, 0x4020007f, 0x4040007f, 0x4080007f,
    0x4100007f, 0x4200007f, 0x4400007f, 0x4800007f, 0x5000007f, 0x6000007f, 0x800000ff,
    0x8000017f, 0x8000027f, 0x8000047f, 0x8000087f, 0x8000107f, 0x8000207f, 0x8000407f,
    0x8000807f, 0x8001007f, 0x8002007f, 0x8004007f]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 mask
set 1 part 9 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MaskSet1Part9 : Array ℕ :=
  #[0x8008007f, 0x8010007f, 0x8020007f, 0x8040007f, 0x8080007f, 0x8100007f, 0x8200007f,
    0x8400007f, 0x8800007f, 0x9000007f, 0xa000007f, 0xc000007f, 0x1000000ff, 0x10000017f,
    0x10000027f, 0x10000047f, 0x10000087f, 0x10000107f, 0x10000207f, 0x10000407f,
    0x10000807f, 0x10001007f, 0x10002007f, 0x10004007f, 0x10008007f, 0x10010007f,
    0x10020007f, 0x10040007f, 0x10080007f, 0x10100007f, 0x10200007f, 0x10400007f]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 mask
set 1 part 10 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MaskSet1Part10 : Array ℕ :=
  #[0x10800007f, 0x11000007f, 0x12000007f, 0x14000007f, 0x18000007f, 0x2000000ff,
    0x20000017f, 0x20000027f, 0x20000047f, 0x20000087f, 0x20000107f, 0x20000207f,
    0x20000407f, 0x20000807f, 0x20001007f, 0x20002007f, 0x20004007f, 0x20008007f,
    0x20010007f, 0x20020007f, 0x20040007f, 0x20080007f, 0x20100007f, 0x20200007f,
    0x20400007f, 0x20800007f, 0x21000007f, 0x22000007f, 0x24000007f, 0x28000007f,
    0x30000007f, 0x4000000ff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 mask
set 1 part 11 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MaskSet1Part11 : Array ℕ :=
  #[0x40000017f, 0x40000027f, 0x40000047f, 0x40000087f, 0x40000107f, 0x40000207f,
    0x40000407f, 0x40000807f, 0x40001007f, 0x40002007f, 0x40004007f, 0x40008007f,
    0x40010007f, 0x40020007f, 0x40040007f, 0x40080007f, 0x40100007f, 0x40200007f,
    0x40400007f, 0x40800007f, 0x41000007f, 0x42000007f, 0x44000007f, 0x48000007f,
    0x50000007f, 0x60000007f, 0x8000000ff, 0x80000017f, 0x80000027f, 0x80000047f,
    0x80000087f, 0x80000107f]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 mask
set 1 part 12 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MaskSet1Part12 : Array ℕ :=
  #[0x80000207f, 0x80000407f, 0x80000807f, 0x80001007f, 0x80002007f, 0x80004007f,
    0x80008007f, 0x80010007f, 0x80020007f, 0x80040007f, 0x80080007f, 0x80100007f,
    0x80200007f, 0x80400007f, 0x80800007f, 0x81000007f, 0x82000007f, 0x84000007f,
    0x88000007f, 0x90000007f, 0xa0000007f, 0xc0000007f, 0x10000000ff, 0x100000017f,
    0x100000027f, 0x100000047f, 0x100000087f, 0x100000107f, 0x100000207f, 0x100000407f,
    0x100000807f, 0x100001007f]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 mask
set 1 part 13 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MaskSet1Part13 : Array ℕ :=
  #[0x100002007f, 0x100004007f, 0x100008007f, 0x100010007f, 0x100020007f, 0x100040007f,
    0x100080007f, 0x100100007f, 0x100200007f, 0x100400007f, 0x100800007f, 0x101000007f,
    0x102000007f, 0x104000007f, 0x108000007f, 0x110000007f, 0x120000007f, 0x140000007f,
    0x180000007f, 0x20000000ff, 0x200000017f, 0x200000027f, 0x200000047f, 0x200000087f,
    0x200000107f, 0x200000207f, 0x200000407f, 0x200000807f, 0x200001007f, 0x200002007f,
    0x200004007f, 0x200008007f]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 mask
set 1 part 14 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MaskSet1Part14 : Array ℕ :=
  #[0x200010007f, 0x200020007f, 0x200040007f, 0x200080007f, 0x200100007f, 0x200200007f,
    0x200400007f, 0x200800007f, 0x201000007f, 0x202000007f, 0x204000007f, 0x208000007f,
    0x210000007f, 0x220000007f, 0x240000007f, 0x280000007f, 0x300000007f, 0x40000000ff,
    0x400000017f, 0x400000027f, 0x400000047f, 0x400000087f, 0x400000107f, 0x400000207f,
    0x400000407f, 0x400000807f, 0x400001007f, 0x400002007f, 0x400004007f, 0x400008007f,
    0x400010007f, 0x400020007f]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 mask
set 1 part 15 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MaskSet1Part15 : Array ℕ :=
  #[0x400040007f, 0x400080007f, 0x400100007f, 0x400200007f, 0x400400007f, 0x400800007f,
    0x401000007f, 0x402000007f, 0x404000007f, 0x408000007f, 0x410000007f, 0x420000007f,
    0x440000007f, 0x480000007f, 0x500000007f, 0x600000007f]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 mask
set 1 chunks genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MaskSet1Chunks : Array (Array ℕ) :=
  #[candidate25BundledGrouped310Genus2Q31MaskSet1Part0,
    candidate25BundledGrouped310Genus2Q31MaskSet1Part1,
    candidate25BundledGrouped310Genus2Q31MaskSet1Part2,
    candidate25BundledGrouped310Genus2Q31MaskSet1Part3,
    candidate25BundledGrouped310Genus2Q31MaskSet1Part4,
    candidate25BundledGrouped310Genus2Q31MaskSet1Part5,
    candidate25BundledGrouped310Genus2Q31MaskSet1Part6,
    candidate25BundledGrouped310Genus2Q31MaskSet1Part7,
    candidate25BundledGrouped310Genus2Q31MaskSet1Part8,
    candidate25BundledGrouped310Genus2Q31MaskSet1Part9,
    candidate25BundledGrouped310Genus2Q31MaskSet1Part10,
    candidate25BundledGrouped310Genus2Q31MaskSet1Part11,
    candidate25BundledGrouped310Genus2Q31MaskSet1Part12,
    candidate25BundledGrouped310Genus2Q31MaskSet1Part13,
    candidate25BundledGrouped310Genus2Q31MaskSet1Part14,
    candidate25BundledGrouped310Genus2Q31MaskSet1Part15]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 mask
set 1 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MaskSet1 : List ℕ :=
  groupedMaskChunkList candidate25BundledGrouped310Genus2Q31MaskSet1Chunks

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 mask
set 2 part 0 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MaskSet2Part0 : Array ℕ :=
  #[0x7f]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 mask
set 2 chunks genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MaskSet2Chunks : Array (Array ℕ) :=
  #[candidate25BundledGrouped310Genus2Q31MaskSet2Part0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 mask
set 2 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MaskSet2 : List ℕ :=
  groupedMaskChunkList candidate25BundledGrouped310Genus2Q31MaskSet2Chunks

/-- The residue classes or their indices for candidate 25 bundled grouped 310 genus 2 q 31 chunk
set.
-/
def candidate25BundledGrouped310Genus2Q31ChunkSet : ℕ → Array (Array ℕ)
  | 0 => candidate25BundledGrouped310Genus2Q31MaskSet0Chunks
  | 1 => candidate25BundledGrouped310Genus2Q31MaskSet1Chunks
  | 2 => candidate25BundledGrouped310Genus2Q31MaskSet2Chunks
  | _ => #[]

/-- The residue classes or their indices for candidate 25 bundled grouped 310 genus 2 q 31 set. -/
def candidate25BundledGrouped310Genus2Q31Set (r : ℕ) : List ℕ :=
  groupedMaskChunkList (candidate25BundledGrouped310Genus2Q31ChunkSet r)

/-- The residue classes or their indices for candidate 25 bundled grouped 310 genus 2 q 31 classes.
-/
def candidate25BundledGrouped310Genus2Q31Classes (r : ℕ) :=
  candidate25BundledGrouped310Genus2Q31Set (candidate25BundledGrouped310Genus2Q31Code r)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 words
genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31Words (j : ℕ) : ℕ :=
  (#[freelyPackedNat%[0x5d9c60003b4b8823,
            0x2c007600000000000005190c3dd600000000000001f8000e0245170c8006a980],
          freelyPackedNat%[0x467,
            0x68803740000000551f60012c0003a69000001bd000bd00000345310006b00181],
          freelyPackedNat%[0x1e810e09778006,
            0x8006000877387700000001125ccf0001372ac00368110000003c000000000186],
          freelyPackedNat%[0xb84ec00330d31,
            0x8c0052caf0013d00000295040008a0000000000478008019b0000007c006f996],
          freelyPackedNat%[0x68ce53b60b05c005,
            0x542b2880047c05001a780977000003a9c90001b0000030c000000016800001ee],
          freelyPackedNat%[0x1d15a00000000000,
            0x00006d80000094000c20010e000000007200059000290000050000001ea59989],
          freelyPackedNat%[0xef498001,
            0x3c002480000000000005b501361254b4fb6780005000001fc001e47080207987],
          freelyPackedNat%[0x13e00000811ba0,
            0x0000688004d4002d8001c208001b70007b0009e2fc00099e0000000016537d95],
          freelyPackedNat%[0x74000d4003cc000,
            0x00002a427000c4001750011000000004193b08119ddc45400001a60015200188],
          freelyPackedNat%[0x6a4000000c0,
            0x0000000dc0000045800001ae0000000060001d5000791513683d5b5b0b222d8f],
          freelyPackedNat%[0x3f001c3002070,
            0x000050451000005a0000b9cb7fd3a069dd304ee2ec0400156000950000000193],
          freelyPackedNat%[0x4c80015c000d0004,
            0xa8ac001a55a4000006200111001d60011a0000065d4e3903113170268000017c],
          freelyPackedNat%[0x2cc0000000000003,
            0xd80000000000007c000001e90f07100000001573e8006d044001f4000cf0017d],
          freelyPackedNat%[0x1c4000e1000008,
            0x140000172750730e51908902291f134147000d5000004e4005e0580419a1d58b],
          freelyPackedNat%[0x17918000aa67c000,
            0xbd4375c000008f14c005750f4d1b10000015400000f4000b400033000000017e],
          freelyPackedNat%[0x3500000013000867,
            0x84005c43871c0753c00414c7000003980000000700000016f000ca7e80000182],
          freelyPackedNat%[0xb17988c0,
            0x02014ac00529990000044c00000007ec0000121034006b40000000000a800194],
          freelyPackedNat%[0x6c78c00000001,
            0x01635407d000000002c5100027c00000001d8000013f5ac001742300037159d0],
          freelyPackedNat%[0x7480000000000005,
            0x7c006e0eb280e3000c0435220004b838496d40000069000fc000004a206001b3],
          freelyPackedNat%[0x31520560006,
            0xc8087f8000000e060bc41c001a00000000198b7001620000000000000160a98c],
          freelyPackedNat%[0x5052000000002,
            0xc00036c6a3c8000005f3f885001bf000000000000000000003f400261bc7ad85],
          freelyPackedNat%[0x5440000000001646,
            0xe4000000048cc6001b0428280007f001f9000935e5290008e674007640080d84],
          freelyPackedNat%[0x321a1000001b9420,
            0x005c001f7000e800045424000009d2587e58400000e22700077ce9000000018e],
          freelyPackedNat%[0x15000095b8000,
            0x000000000090a7134003fdc52d524000d66ade20000079400001bb0000057983],
          freelyPackedNat%[0x6535c00705270,
            0x0000660d20004e3e40040c0000000001ed82820000830480000000571380020d],
          freelyPackedNat%[0x212b56a000000,
            0x0000000907f4004f00040000365db0000000000001497308453400000000018a],
          freelyPackedNat%[0x7d400094004bc002,
            0x24000f84800000475ca421ef000005d00000153000002846d2e800670f53358d],
          freelyPackedNat%[0x46c0073da8000000,
            0x00ce1280000000001e742c000000028d59001f20f46400030001301e80000190],
          freelyPackedNat%[0x264000002d02c420,
            0x005b00000002102f800450030017a001451e0007441c00000000e7000003e17f],
          freelyPackedNat%[0x14a0c22000000ae2,
            0x991c001d36b1cd000004194c324610004100000000000000000000234000297b],
          freelyPackedNat%[0x1f00000000000000,
            0x0000000360006f379673c400001af721f3001332e49b0000025dec11d9200191],
          1024] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 masks
part 0 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MasksPart0 : Array ℕ :=
  #[127, 255, 383, 511, 639, 767, 895, 1151, 1279, 1407, 1663, 2175, 2303, 2431, 2687,
    3199, 4223, 4351, 4479, 4735, 5247, 6271, 8319, 8447, 8575, 8831, 9343, 10367, 12415,
    16511, 16639, 16767, 17023, 17535, 18559, 20607, 24703, 32895, 33023, 33151, 33407,
    33919, 34943, 36991, 41087, 49279, 65663, 65791, 65919, 66175, 66687, 67711, 69759,
    73855, 82047, 98431, 131199, 131327, 131455, 131711, 132223, 133247, 135295, 139391]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 masks
part 1 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MasksPart1 : Array ℕ :=
  #[147583, 163967, 196735, 262271, 262399, 262527, 262783, 263295, 264319, 266367,
    270463, 278655, 295039, 327807, 393343, 524415, 524543, 524671, 524927, 525439,
    526463, 528511, 532607, 540799, 557183, 589951, 655487, 786559, 1048703, 1048831,
    1048959, 1049215, 1049727, 1050751, 1052799, 1056895, 1065087, 1081471, 1114239,
    1179775, 1310847, 1572991, 2097279, 2097407, 2097535, 2097791, 2098303, 2099327,
    2101375, 2105471, 2113663, 2130047, 2162815, 2228351, 2359423, 2621567, 3145855,
    4194431, 4194559, 4194687, 4194943, 4195455, 4196479, 4198527]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 masks
part 2 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MasksPart2 : Array ℕ :=
  #[4202623, 4210815, 4227199, 4259967, 4325503, 4456575, 4718719, 5243007, 6291583,
    8388735, 8388863, 8388991, 8389247, 8389759, 8390783, 8392831, 8396927, 8405119,
    8421503, 8454271, 8519807, 8650879, 8913023, 9437311, 10485887, 12583039, 16777343,
    16777471, 16777599, 16777855, 16778367, 16779391, 16781439, 16785535, 16793727,
    16810111, 16842879, 16908415, 17039487, 17301631, 17825919, 18874495, 20971647,
    25165951, 33554559, 33554687, 33554815, 33555071, 33555583, 33556607, 33558655,
    33562751, 33570943, 33587327, 33620095, 33685631, 33816703, 34078847, 34603135,
    35651711, 37748863, 41943167, 50331775, 67108991]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 masks
part 3 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MasksPart3 : Array ℕ :=
  #[67109119, 67109247, 67109503, 67110015, 67111039, 67113087, 67117183, 67125375,
    67141759, 67174527, 67240063, 67371135, 67633279, 68157567, 69206143, 71303295,
    75497599, 83886207, 100663423, 134217855, 134217983, 134218111, 134218367, 134218879,
    134219903, 134221951, 134226047, 134234239, 134250623, 134283391, 134348927,
    134479999, 134742143, 135266431, 136315007, 138412159, 142606463, 150995071,
    167772287, 201326719, 268435583, 268435711, 268435839, 268436095, 268436607,
    268437631, 268439679, 268443775, 268451967, 268468351, 268501119, 268566655,
    268697727, 268959871, 269484159, 270532735, 272629887, 276824191, 285212799,
    301990015, 335544447, 402653311, 536871039, 536871167]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 masks
part 4 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MasksPart4 : Array ℕ :=
  #[536871295, 536871551, 536872063, 536873087, 536875135, 536879231, 536887423,
    536903807, 536936575, 537002111, 537133183, 537395327, 537919615, 538968191,
    541065343, 545259647, 553648255, 570425471, 603979903, 671088767, 805306495,
    1073741951, 1073742079, 1073742207, 1073742463, 1073742975, 1073743999, 1073746047,
    1073750143, 1073758335, 1073774719, 1073807487, 1073873023, 1074004095, 1074266239,
    1074790527, 1075839103, 1077936255, 1082130559, 1090519167, 1107296383, 1140850815,
    1207959679, 1342177407, 1610612863, 2147483775, 2147483903, 2147484031, 2147484287,
    2147484799, 2147485823, 2147487871, 2147491967, 2147500159, 2147516543, 2147549311,
    2147614847, 2147745919, 2148008063, 2148532351, 2149580927, 2151678079, 2155872383,
    2164260991]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 masks
part 5 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MasksPart5 : Array ℕ :=
  #[2181038207, 2214592639, 2281701503, 2415919231, 2684354687, 3221225599, 4294967423,
    4294967551, 4294967679, 4294967935, 4294968447, 4294969471, 4294971519, 4294975615,
    4294983807, 4295000191, 4295032959, 4295098495, 4295229567, 4295491711, 4296015999,
    4297064575, 4299161727, 4303356031, 4311744639, 4328521855, 4362076287, 4429185151,
    4563402879, 4831838335, 5368709247, 6442451071, 8589934719, 8589934847, 8589934975,
    8589935231, 8589935743, 8589936767, 8589938815, 8589942911, 8589951103, 8589967487,
    8590000255, 8590065791, 8590196863, 8590459007, 8590983295, 8592031871, 8594129023,
    8598323327, 8606711935, 8623489151, 8657043583, 8724152447, 8858370175, 9126805631,
    9663676543, 10737418367, 12884902015, 17179869311, 17179869439, 17179869567,
    17179869823, 17179870335]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 masks
part 6 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MasksPart6 : Array ℕ :=
  #[17179871359, 17179873407, 17179877503, 17179885695, 17179902079, 17179934847,
    17180000383, 17180131455, 17180393599, 17180917887, 17181966463, 17184063615,
    17188257919, 17196646527, 17213423743, 17246978175, 17314087039, 17448304767,
    17716740223, 18253611135, 19327352959, 21474836607, 25769803903, 34359738495,
    34359738623, 34359738751, 34359739007, 34359739519, 34359740543, 34359742591,
    34359746687, 34359754879, 34359771263, 34359804031, 34359869567, 34360000639,
    34360262783, 34360787071, 34361835647, 34363932799, 34368127103, 34376515711,
    34393292927, 34426847359, 34493956223, 34628173951, 34896609407, 35433480319,
    36507222143, 38654705791, 42949673087, 51539607679, 68719476863, 68719476991,
    68719477119, 68719477375, 68719477887, 68719478911, 68719480959, 68719485055,
    68719493247, 68719509631, 68719542399, 68719607935]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 masks
part 7 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MasksPart7 : Array ℕ :=
  #[68719739007, 68720001151, 68720525439, 68721574015, 68723671167, 68727865471,
    68736254079, 68753031295, 68786585727, 68853694591, 68987912319, 69256347775,
    69793218687, 70866960511, 73014444159, 77309411455, 85899346047, 103079215231,
    137438953599, 137438953727, 137438953855, 137438954111, 137438954623, 137438955647,
    137438957695, 137438961791, 137438969983, 137438986367, 137439019135, 137439084671,
    137439215743, 137439477887, 137440002175, 137441050751, 137443147903, 137447342207,
    137455730815, 137472508031, 137506062463, 137573171327, 137707389055, 137975824511,
    138512695423, 139586437247, 141733920895, 146028888191, 154618822783, 171798691967,
    206158430335, 274877907071, 274877907199, 274877907327, 274877907583, 274877908095,
    274877909119, 274877911167, 274877915263, 274877923455, 274877939839, 274877972607,
    274878038143, 274878169215, 274878431359, 274878955647]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 masks
part 8 genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31MasksPart8 : Array ℕ :=
  #[274880004223, 274882101375, 274886295679, 274894684287, 274911461503, 274945015935,
    275012124799, 275146342527, 275414777983, 275951648895, 277025390719, 279172874367,
    283467841663, 292057776255, 309237645439, 343597383807, 412316860543]

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 masks
genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31Masks (j : ℕ) : ℕ :=
  let part :=
    match j / 64 with
    | 0 => candidate25BundledGrouped310Genus2Q31MasksPart0
    | 1 => candidate25BundledGrouped310Genus2Q31MasksPart1
    | 2 => candidate25BundledGrouped310Genus2Q31MasksPart2
    | 3 => candidate25BundledGrouped310Genus2Q31MasksPart3
    | 4 => candidate25BundledGrouped310Genus2Q31MasksPart4
    | 5 => candidate25BundledGrouped310Genus2Q31MasksPart5
    | 6 => candidate25BundledGrouped310Genus2Q31MasksPart6
    | 7 => candidate25BundledGrouped310Genus2Q31MasksPart7
    | 8 => candidate25BundledGrouped310Genus2Q31MasksPart8
    | _ => #[]
  part.getD (j % 64) 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 mask
genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31Mask (i : ℕ) :=
  candidate25BundledGrouped310Genus2Q31Masks
    (((candidate25BundledGrouped310Genus2Q31Words (i / 32)) >>> (10 * (i % 32))) % 1024)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 31 choice
genus certificate.
-/
def candidate25BundledGrouped310Genus2Q31Choice : SplitPrimeChart 31 → ℕ
  | .inl (a, b) => candidate25BundledGrouped310Genus2Q31Mask (31 * a.val + b.val)
  | .inr (.inl z) => candidate25BundledGrouped310Genus2Q31Mask (961 + z.val)
  | .inr (.inr b) => candidate25BundledGrouped310Genus2Q31Mask (if b then 992 else 993)

local instance candidate25BundledGrouped310Genus2Q2ChartPrime : Fact (Nat.Prime 2) :=
  ⟨by decide⟩

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 2 chart
check genus certificate.
-/
def candidate25BundledGrouped310Genus2Q2ChartCheck (r : SplitPrimeChart 2) :=
  groupedProjectiveCheck (detFiftyEightFamilySources 2)
    candidate25BundledGrouped310Genus2Frames candidate25BundledGrouped310Genus2Q2Classes
    (candidate25BundledGrouped310Genus2Q2Choice r) r

private theorem candidate25BundledGrouped310Genus2Q2Row0 :
    ∀ z : Fin 2, candidate25BundledGrouped310Genus2Q2ChartCheck (.inl (0, z)) = true := by
  decide +kernel
private theorem candidate25BundledGrouped310Genus2Q2Row1 :
    ∀ z : Fin 2, candidate25BundledGrouped310Genus2Q2ChartCheck (.inl (1, z)) = true := by
  decide +kernel

theorem candidate25BundledGrouped310Genus2Q2Supports :
    GroupedCosetSupports (detFiftyEightFamilySources 2)
      candidate25BundledGrouped310Genus2Frames 2
      candidate25BundledGrouped310Genus2Q2Classes :=
  by
  apply
    groupedCosetSupports_of_projective _ _ _ candidate25BundledGrouped310Genus2Q2Choice
  · have h :
      ∀ a k : Fin 2,
        a.val ≠ 0 →
          candidate25BundledGrouped310Genus2Q2Code ((a.val ^ 2 * k.val) % 2) =
            candidate25BundledGrouped310Genus2Q2Code k.val :=
      by decide +kernel
    intro a k ha
    exact congrArg candidate25BundledGrouped310Genus2Q2Set (h a k ha)
  · intro r
    cases r with
    | inl pair =>
      rcases pair with ⟨a, z⟩
      fin_cases a
      · exact candidate25BundledGrouped310Genus2Q2Row0 z
      · exact candidate25BundledGrouped310Genus2Q2Row1 z
    | inr tail =>
      exact
        (by decide +kernel :
            ∀ t, candidate25BundledGrouped310Genus2Q2ChartCheck (.inr t) = true)
          tail

local instance candidate25BundledGrouped310Genus2Q5ChartPrime : Fact (Nat.Prime 5) :=
  ⟨by decide⟩

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 2 q 5 chart
check genus certificate.
-/
def candidate25BundledGrouped310Genus2Q5ChartCheck (r : SplitPrimeChart 5) :=
  groupedProjectiveCheck (detFiftyEightFamilySources 2)
    candidate25BundledGrouped310Genus2Frames candidate25BundledGrouped310Genus2Q5Classes
    (candidate25BundledGrouped310Genus2Q5Choice r) r

private theorem candidate25BundledGrouped310Genus2Q5Row0 :
    ∀ z : Fin 5, candidate25BundledGrouped310Genus2Q5ChartCheck (.inl (0, z)) = true := by
  decide +kernel
private theorem candidate25BundledGrouped310Genus2Q5Row1 :
    ∀ z : Fin 5, candidate25BundledGrouped310Genus2Q5ChartCheck (.inl (1, z)) = true := by
  decide +kernel
private theorem candidate25BundledGrouped310Genus2Q5Row2 :
    ∀ z : Fin 5, candidate25BundledGrouped310Genus2Q5ChartCheck (.inl (2, z)) = true := by
  decide +kernel
private theorem candidate25BundledGrouped310Genus2Q5Row3 :
    ∀ z : Fin 5, candidate25BundledGrouped310Genus2Q5ChartCheck (.inl (3, z)) = true := by
  decide +kernel
private theorem candidate25BundledGrouped310Genus2Q5Row4 :
    ∀ z : Fin 5, candidate25BundledGrouped310Genus2Q5ChartCheck (.inl (4, z)) = true := by
  decide +kernel

theorem candidate25BundledGrouped310Genus2Q5Supports :
    GroupedCosetSupports (detFiftyEightFamilySources 2)
      candidate25BundledGrouped310Genus2Frames 5
      candidate25BundledGrouped310Genus2Q5Classes :=
  by
  apply
    groupedCosetSupports_of_projective _ _ _ candidate25BundledGrouped310Genus2Q5Choice
  · have h :
      ∀ a k : Fin 5,
        a.val ≠ 0 →
          candidate25BundledGrouped310Genus2Q5Code ((a.val ^ 2 * k.val) % 5) =
            candidate25BundledGrouped310Genus2Q5Code k.val :=
      by decide +kernel
    intro a k ha
    exact congrArg candidate25BundledGrouped310Genus2Q5Set (h a k ha)
  · intro r
    cases r with
    | inl pair =>
      rcases pair with ⟨a, z⟩
      fin_cases a
      · exact candidate25BundledGrouped310Genus2Q5Row0 z
      · exact candidate25BundledGrouped310Genus2Q5Row1 z
      · exact candidate25BundledGrouped310Genus2Q5Row2 z
      · exact candidate25BundledGrouped310Genus2Q5Row3 z
      · exact candidate25BundledGrouped310Genus2Q5Row4 z
    | inr tail =>
      exact
        (by decide +kernel :
            ∀ t, candidate25BundledGrouped310Genus2Q5ChartCheck (.inr t) = true)
          tail

end Freely290
