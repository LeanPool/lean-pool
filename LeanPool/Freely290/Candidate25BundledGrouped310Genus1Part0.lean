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

/-! # Candidate 25 bundled grouped 310 genus 1 part 0

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

/-- Certificate table entries 0 through 7. -/
def candidate25BundledGrouped310Genus1FramesRows00 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![124, 310, -248], ![124, 0, -558], ![-62, 0, -496]],
    ![![124, -186, 372], ![124, 124, 682], ![-62, -62, 434]],
    ![![310, 124, -62], ![0, 124, -682], ![0, -62, -434]],
    ![![62, 0, -930], ![93, -155, 155], ![-93, -155, -155]],
    ![![62, 62, 992], ![93, 248, -62], ![-93, 62, 62]],
    ![![0, -155, -775], ![248, 93, 93], ![62, -93, 217]],
    ![![0, -62, 992], ![155, -93, 93], ![155, 93, 217]],
    ![![0, 62, -992], ![155, 248, 62], ![155, 62, -62]]]

/-- Certificate table entries 8 through 15. -/
def candidate25BundledGrouped310Genus1FramesRows01 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![0, 155, 775], ![248, 155, 155], ![62, 155, -155]],
    ![![20, 270, -420], ![20, -40, -730], ![-130, -50, -370]],
    ![![20, -250, 440], ![20, 60, 750], ![-130, -80, 240]],
    ![![70, 120, 930], ![160, -80, 310], ![-50, -130, 310]],
    ![![70, -50, -860], ![160, 240, -150], ![-50, 80, -360]],
    ![![30, 230, -680], ![100, -60, -510], ![160, 90, -10]],
    ![![30, -200, 710], ![100, 160, 610], ![160, 70, 170]],
    ![![140, -130, -400], ![60, -100, 670], ![-90, -160, 80]]]

/-- Certificate table entries 16 through 23. -/
def candidate25BundledGrouped310Genus1FramesRows02 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![140, 270, 540], ![60, 160, -610], ![-90, 70, -170]],
    ![![170, -150, 120], ![60, 20, 790], ![-80, -130, 290]],
    ![![170, 320, 50], ![60, 40, -730], ![-80, 50, -370]],
    ![![310, 130, 400], ![0, 140, 550], ![0, -50, 490]],
    ![![130, 310, 220], ![140, 0, 690], ![-50, 0, 440]],
    ![![130, -180, -90], ![140, 140, -550], ![-50, -50, -490]],
    ![![120, 70, 980], ![-80, 160, 70], ![-130, -50, 230]],
    ![![120, 50, -860], ![-80, -240, -150], ![-130, -80, -360]]]

/-- Certificate table entries 24 through 31. -/
def candidate25BundledGrouped310Genus1FramesRows03 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![270, 20, -170], ![-40, 20, -790], ![-50, -130, -290]],
    ![![270, 250, 440], ![-40, -60, 750], ![-50, 80, 240]],
    ![![50, -70, 980], ![-240, -160, 70], ![-80, 50, 230]],
    ![![50, 120, -930], ![-240, -80, -310], ![-80, -130, -310]],
    ![![200, -30, -480], ![-160, -100, -670], ![-70, -160, -80]],
    ![![200, 230, 680], ![-160, -60, 510], ![-70, 90, 10]],
    ![![20, -225, 615], ![-60, 55, 635], ![-150, -95, 115]],
    ![![130, -170, -200], ![55, -60, 750], ![-95, -150, 170]]]

/-- Certificate table entries 32 through 39. -/
def candidate25BundledGrouped310Genus1FramesRows04 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![130, 300, 330], ![55, 115, -695], ![-95, 55, -265]],
    ![![20, 245, -595], ![-60, -115, -695], ![-150, -55, -265]],
    ![![295, 40, 130], ![-65, -240, 150], ![-5, -90, -370]],
    ![![295, 255, 165], ![-65, 175, -215], ![-5, 85, 365]],
    ![![40, 295, -125], ![-240, -65, -25], ![-90, -5, -455]],
    ![![245, 20, -370], ![-115, -60, -750], ![-55, -150, -170]],
    ![![245, 225, 615], ![-115, -55, 635], ![-55, 95, 115]],
    ![![40, -255, 165], ![-240, -175, -215], ![-90, -85, 365]]]

/-- Certificate table entries 40 through 47. -/
def candidate25BundledGrouped310Genus1FramesRows05 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![170, 300, -330], ![-175, 65, -25], ![-85, 5, -455]],
    ![![170, -130, 500], ![-175, -240, -150], ![-85, -90, 370]],
    ![![41, -159, -669], ![-39, 121, -649], ![-143, -73, -313]],
    ![![41, 200, 710], ![-39, -160, 610], ![-143, -70, 170]],
    ![![70, 22, -932], ![160, -87, 177], ![-50, -153, -127]],
    ![![62, 270, 420], ![93, -40, 730], ![-93, -50, 370]],
    ![![62, -208, -358], ![93, 133, -637], ![-93, -43, -463]],
    ![![70, 48, 1002], ![160, 247, -17], ![-50, 103, 77]]]

/-- Certificate table entries 48 through 55. -/
def candidate25BundledGrouped310Genus1FramesRows06 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![22, 70, -980], ![-87, 160, -70], ![-153, -50, -230]],
    ![![22, -48, 1002], ![-87, -247, -17], ![-153, -103, 77]],
    ![![310, 108, -18], ![0, 71, -761], ![0, -94, -346]],
    ![![108, 310, -220], ![71, 0, -690], ![-94, 0, -440]],
    ![![108, -202, 328], ![71, 71, 761], ![-94, -94, 346]],
    ![![270, 62, 628], ![-40, 93, 597], ![-50, -93, 413]],
    ![![86, -184, 626], ![121, -39, -489], ![-73, -143, -243]],
    ![![86, 270, -540], ![121, 160, 610], ![-73, 70, 170]]]

/-- Certificate table entries 56 through 62. -/
def candidate25BundledGrouped310Genus1FramesRows07 : Fin 7 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![270, 208, -358], ![-40, -133, -637], ![-50, 43, -463]],
    ![![165, -155, 215], ![133, 93, -597], ![-43, -93, -413]],
    ![![165, 320, -50], ![133, 40, 730], ![-43, 50, 370]],
    ![![200, 41, 869], ![-160, -39, 489], ![-70, -143, 243]],
    ![![48, -22, -932], ![247, 87, 177], ![103, 153, -127]],
    ![![48, 70, 980], ![247, 160, 70], ![103, -50, 230]],
    ![![200, 159, -669], ![-160, -121, -649], ![-70, 73, -313]]]

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 frames genus
certificate.
-/
def candidate25BundledGrouped310Genus1Frames (i : Fin 63) : Matrix (Fin 3) (Fin 3) ℤ :=
  (Fin.append
    (Fin.append
      (Fin.append
        candidate25BundledGrouped310Genus1FramesRows00
        candidate25BundledGrouped310Genus1FramesRows01)
      (Fin.append
        candidate25BundledGrouped310Genus1FramesRows02
        candidate25BundledGrouped310Genus1FramesRows03))
    (Fin.append
      (Fin.append
        candidate25BundledGrouped310Genus1FramesRows04
        candidate25BundledGrouped310Genus1FramesRows05)
      (Fin.append
        candidate25BundledGrouped310Genus1FramesRows06
        candidate25BundledGrouped310Genus1FramesRows07))) i

theorem candidate25BundledGrouped310Genus1Gram :
    ∀ i : Fin 63,
      scaledMatrixTransferCheck (detFiftyEightFamilySources 0)
          (detFiftyEightFamilySources 1) (candidate25BundledGrouped310Genus1Frames i)
          310 =
        true :=
  by decide +kernel

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 2 code
genus certificate.
-/
def candidate25BundledGrouped310Genus1Q2Code (j : ℕ) : ℕ :=
  (#[0, 0] : Array ℕ).getD j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 2 mask set
0 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q2MaskSet0 : List ℕ :=
  [1320193821681647183, 2632681794503179927, 5270496422817431335]
/-- The residue classes or their indices for candidate 25 bundled grouped 310 genus 1 q 2 set. -/
def candidate25BundledGrouped310Genus1Q2Set (r : ℕ) : List ℕ :=
  match r with
  | 0 => candidate25BundledGrouped310Genus1Q2MaskSet0
  | _ => []

/-- The residue classes or their indices for candidate 25 bundled grouped 310 genus 1 q 2 classes.
-/
def candidate25BundledGrouped310Genus1Q2Classes (r : ℕ) :=
  candidate25BundledGrouped310Genus1Q2Set (candidate25BundledGrouped310Genus1Q2Code r)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 2 words
genus certificate.
-/
def candidate25BundledGrouped310Genus1Q2Words (j : ℕ) : ℕ :=
  (#[4482] : Array ℕ).getD j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 2 masks
genus certificate.
-/
def candidate25BundledGrouped310Genus1Q2Masks (j : ℕ) : ℕ :=
  (#[1320193821681647183, 2632681794503179927, 5270496422817431335] : Array ℕ).getD j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 2 mask
genus certificate.
-/
def candidate25BundledGrouped310Genus1Q2Mask (i : ℕ) :=
  candidate25BundledGrouped310Genus1Q2Masks
    (((candidate25BundledGrouped310Genus1Q2Words (i / 32)) >>> (2 * (i % 32))) % 4)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 2 choice
genus certificate.
-/
def candidate25BundledGrouped310Genus1Q2Choice : SplitPrimeChart 2 → ℕ
  | .inl (a, b) => candidate25BundledGrouped310Genus1Q2Mask (2 * a.val + b.val)
  | .inr (.inl z) => candidate25BundledGrouped310Genus1Q2Mask (4 + z.val)
  | .inr (.inr b) => candidate25BundledGrouped310Genus1Q2Mask (if b then 6 else 7)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 5 code
genus certificate.
-/
def candidate25BundledGrouped310Genus1Q5Code (j : ℕ) : ℕ :=
  (#[0, 1, 2, 2, 1] : Array ℕ).getD j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 5 mask set
0 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q5MaskSet0 : List ℕ :=
  [4398046510593, 4398046510594, 4398046510596, 1320196805610176048, 2632683835686387464,
    5270500191651233472]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 5 mask set
1 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q5MaskSet1 : List ℕ :=
  [4398046510595, 4398046510597, 4398046510598, 1320196805610176049, 1320196805610176050,
    1320196805610176052, 2632683835686387465, 2632683835686387466, 2632683835686387468,
    5270500191651233473, 5270500191651233474, 5270500191651233476, 3952876243250052920,
    6590692599214898928, 7903179629291110344]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 5 mask set
2 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q5MaskSet2 : List ℕ :=
  [0]
/-- The residue classes or their indices for candidate 25 bundled grouped 310 genus 1 q 5 set. -/
def candidate25BundledGrouped310Genus1Q5Set (r : ℕ) : List ℕ :=
  match r with
  | 0 => candidate25BundledGrouped310Genus1Q5MaskSet0
  | 1 => candidate25BundledGrouped310Genus1Q5MaskSet1
  | 2 => candidate25BundledGrouped310Genus1Q5MaskSet2
  | _ => []

/-- The residue classes or their indices for candidate 25 bundled grouped 310 genus 1 q 5 classes.
-/
def candidate25BundledGrouped310Genus1Q5Classes (r : ℕ) :=
  candidate25BundledGrouped310Genus1Q5Set (candidate25BundledGrouped310Genus1Q5Code r)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 5 words
genus certificate.
-/
def candidate25BundledGrouped310Genus1Q5Words (j : ℕ) : ℕ :=
  (#[62059431399405245009909915939101066665265299475] : Array ℕ).getD j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 5 masks
genus certificate.
-/
def candidate25BundledGrouped310Genus1Q5Masks (j : ℕ) : ℕ :=
  (#[0, 4398046510593, 4398046510594, 4398046510595, 4398046510596, 4398046510597,
          4398046510598, 1320196805610176048, 1320196805610176049, 1320196805610176050,
          1320196805610176052, 2632683835686387464, 2632683835686387465,
          2632683835686387466, 2632683835686387468, 3952876243250052920,
          5270500191651233472, 5270500191651233473, 5270500191651233474,
          5270500191651233476, 6590692599214898928, 7903179629291110344] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 5 mask
genus certificate.
-/
def candidate25BundledGrouped310Genus1Q5Mask (i : ℕ) :=
  candidate25BundledGrouped310Genus1Q5Masks
    (((candidate25BundledGrouped310Genus1Q5Words (i / 32)) >>> (5 * (i % 32))) % 32)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 5 choice
genus certificate.
-/
def candidate25BundledGrouped310Genus1Q5Choice : SplitPrimeChart 5 → ℕ
  | .inl (a, b) => candidate25BundledGrouped310Genus1Q5Mask (5 * a.val + b.val)
  | .inr (.inl z) => candidate25BundledGrouped310Genus1Q5Mask (25 + z.val)
  | .inr (.inr b) => candidate25BundledGrouped310Genus1Q5Mask (if b then 30 else 31)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 code
genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31Code (j : ℕ) : ℕ :=
  (#[0, 1, 1, 2, 1, 1, 2, 1, 1, 1, 1, 2, 2, 2, 1, 2, 1, 2, 1, 1, 1, 2, 2, 2, 2, 1, 2, 2,
          1, 2, 2] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 mask
set 0 part 0 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MaskSet0Part0 : Array ℕ :=
  #[0x3ff, 0x5ff, 0x9ff, 0x11ff, 0x21ff, 0x41ff, 0x81ff, 0x101ff, 0x201ff, 0x401ff,
    0x801ff, 0x1001ff, 0x2001ff, 0x4001ff, 0x8001ff, 0x10001ff, 0x20001ff, 0x40001ff,
    0x80001ff, 0x100001ff, 0x200001ff, 0x600400001ff, 0x902000001ff, 0x46000000001ff,
    0x400080800001ff, 0x800011000001ff, 0x2280000000001ff, 0x5100000000001ff,
    0x8000028000001ff, 0x10018000000001ff, 0x20021000000001ff, 0x40000044000001ff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 mask
set 0 chunks genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MaskSet0Chunks : Array (Array ℕ) :=
  #[candidate25BundledGrouped310Genus1Q31MaskSet0Part0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 mask
set 0 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MaskSet0 : List ℕ :=
  groupedMaskChunkList candidate25BundledGrouped310Genus1Q31MaskSet0Chunks

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 mask
set 1 part 0 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MaskSet1Part0 : Array ℕ :=
  #[0x7ff, 0xbff, 0xdff, 0x13ff, 0x15ff, 0x19ff, 0x23ff, 0x25ff, 0x29ff, 0x31ff, 0x43ff,
    0x45ff, 0x49ff, 0x51ff, 0x61ff, 0x83ff, 0x85ff, 0x89ff, 0x91ff, 0xa1ff, 0xc1ff,
    0x103ff, 0x105ff, 0x109ff, 0x111ff, 0x121ff, 0x141ff, 0x181ff, 0x203ff, 0x205ff,
    0x209ff, 0x211ff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 mask
set 1 part 1 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MaskSet1Part1 : Array ℕ :=
  #[0x221ff, 0x241ff, 0x281ff, 0x301ff, 0x403ff, 0x405ff, 0x409ff, 0x411ff, 0x421ff,
    0x441ff, 0x481ff, 0x501ff, 0x601ff, 0x803ff, 0x805ff, 0x809ff, 0x811ff, 0x821ff,
    0x841ff, 0x881ff, 0x901ff, 0xa01ff, 0xc01ff, 0x1003ff, 0x1005ff, 0x1009ff, 0x1011ff,
    0x1021ff, 0x1041ff, 0x1081ff, 0x1101ff, 0x1201ff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 mask
set 1 part 2 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MaskSet1Part2 : Array ℕ :=
  #[0x1401ff, 0x1801ff, 0x2003ff, 0x2005ff, 0x2009ff, 0x2011ff, 0x2021ff, 0x2041ff,
    0x2081ff, 0x2101ff, 0x2201ff, 0x2401ff, 0x2801ff, 0x3001ff, 0x4003ff, 0x4005ff,
    0x4009ff, 0x4011ff, 0x4021ff, 0x4041ff, 0x4081ff, 0x4101ff, 0x4201ff, 0x4401ff,
    0x4801ff, 0x5001ff, 0x6001ff, 0x8003ff, 0x8005ff, 0x8009ff, 0x8011ff, 0x8021ff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 mask
set 1 part 3 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MaskSet1Part3 : Array ℕ :=
  #[0x8041ff, 0x8081ff, 0x8101ff, 0x8201ff, 0x8401ff, 0x8801ff, 0x9001ff, 0xa001ff,
    0xc001ff, 0x10003ff, 0x10005ff, 0x10009ff, 0x10011ff, 0x10021ff, 0x10041ff, 0x10081ff,
    0x10101ff, 0x10201ff, 0x10401ff, 0x10801ff, 0x11001ff, 0x12001ff, 0x14001ff,
    0x18001ff, 0x20003ff, 0x20005ff, 0x20009ff, 0x20011ff, 0x20021ff, 0x20041ff,
    0x20081ff, 0x20101ff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 mask
set 1 part 4 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MaskSet1Part4 : Array ℕ :=
  #[0x20201ff, 0x20401ff, 0x20801ff, 0x21001ff, 0x22001ff, 0x24001ff, 0x28001ff,
    0x30001ff, 0x40003ff, 0x40005ff, 0x40009ff, 0x40011ff, 0x40021ff, 0x40041ff,
    0x40081ff, 0x40101ff, 0x40201ff, 0x40401ff, 0x40801ff, 0x41001ff, 0x42001ff,
    0x44001ff, 0x48001ff, 0x50001ff, 0x60001ff, 0x80003ff, 0x80005ff, 0x80009ff,
    0x80011ff, 0x80021ff, 0x80041ff, 0x80081ff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 mask
set 1 part 5 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MaskSet1Part5 : Array ℕ :=
  #[0x80101ff, 0x80201ff, 0x80401ff, 0x80801ff, 0x81001ff, 0x82001ff, 0x84001ff,
    0x88001ff, 0x90001ff, 0xa0001ff, 0xc0001ff, 0x100003ff, 0x100005ff, 0x100009ff,
    0x100011ff, 0x100021ff, 0x100041ff, 0x100081ff, 0x100101ff, 0x100201ff, 0x100401ff,
    0x100801ff, 0x101001ff, 0x102001ff, 0x104001ff, 0x108001ff, 0x110001ff, 0x120001ff,
    0x140001ff, 0x180001ff, 0x200003ff, 0x200005ff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 mask
set 1 part 6 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MaskSet1Part6 : Array ℕ :=
  #[0x200009ff, 0x200011ff, 0x200021ff, 0x200041ff, 0x200081ff, 0x200101ff, 0x200201ff,
    0x200401ff, 0x200801ff, 0x201001ff, 0x202001ff, 0x204001ff, 0x208001ff, 0x210001ff,
    0x220001ff, 0x240001ff, 0x280001ff, 0x300001ff, 0x600400003ff, 0x600400005ff,
    0x600400009ff, 0x600400011ff, 0x600400021ff, 0x600400041ff, 0x600400081ff,
    0x600400101ff, 0x600400201ff, 0x600400401ff, 0x600400801ff, 0x600401001ff,
    0x600402001ff, 0x600404001ff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 mask
set 1 part 7 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MaskSet1Part7 : Array ℕ :=
  #[0x600408001ff, 0x600410001ff, 0x600420001ff, 0x600440001ff, 0x600480001ff,
    0x600500001ff, 0x600600001ff, 0x902000003ff, 0x902000005ff, 0x902000009ff,
    0x902000011ff, 0x902000021ff, 0x902000041ff, 0x902000081ff, 0x902000101ff,
    0x902000201ff, 0x902000401ff, 0x902000801ff, 0x902001001ff, 0x902002001ff,
    0x902004001ff, 0x902008001ff, 0x902010001ff, 0x902020001ff, 0x902040001ff,
    0x902080001ff, 0x902100001ff, 0x902200001ff, 0x46000000003ff, 0x46000000005ff,
    0x46000000009ff, 0x46000000011ff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 mask
set 1 part 8 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MaskSet1Part8 : Array ℕ :=
  #[0x46000000021ff, 0x46000000041ff, 0x46000000081ff, 0x46000000101ff, 0x46000000201ff,
    0x46000000401ff, 0x46000000801ff, 0x46000001001ff, 0x46000002001ff, 0x46000004001ff,
    0x46000008001ff, 0x46000010001ff, 0x46000020001ff, 0x46000040001ff, 0x46000080001ff,
    0x46000100001ff, 0x46000200001ff, 0x400080800003ff, 0x400080800005ff,
    0x400080800009ff, 0x400080800011ff, 0x400080800021ff, 0x400080800041ff,
    0x400080800081ff, 0x400080800101ff, 0x400080800201ff, 0x400080800401ff,
    0x400080800801ff, 0x400080801001ff, 0x400080802001ff, 0x400080804001ff,
    0x400080808001ff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 mask
set 1 part 9 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MaskSet1Part9 : Array ℕ :=
  #[0x400080810001ff, 0x400080820001ff, 0x400080840001ff, 0x400080880001ff,
    0x400080900001ff, 0x400080a00001ff, 0x800011000003ff, 0x800011000005ff,
    0x800011000009ff, 0x800011000011ff, 0x800011000021ff, 0x800011000041ff,
    0x800011000081ff, 0x800011000101ff, 0x800011000201ff, 0x800011000401ff,
    0x800011000801ff, 0x800011001001ff, 0x800011002001ff, 0x800011004001ff,
    0x800011008001ff, 0x800011010001ff, 0x800011020001ff, 0x800011040001ff,
    0x800011080001ff, 0x800011100001ff, 0x800011200001ff, 0x2280000000003ff,
    0x2280000000005ff, 0x2280000000009ff, 0x2280000000011ff, 0x2280000000021ff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 mask
set 1 part 10 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MaskSet1Part10 : Array ℕ :=
  #[0x2280000000041ff, 0x2280000000081ff, 0x2280000000101ff, 0x2280000000201ff,
    0x2280000000401ff, 0x2280000000801ff, 0x2280000001001ff, 0x2280000002001ff,
    0x2280000004001ff, 0x2280000008001ff, 0x2280000010001ff, 0x2280000020001ff,
    0x2280000040001ff, 0x2280000080001ff, 0x2280000100001ff, 0x2280000200001ff,
    0x5100000000003ff, 0x5100000000005ff, 0x5100000000009ff, 0x5100000000011ff,
    0x5100000000021ff, 0x5100000000041ff, 0x5100000000081ff, 0x5100000000101ff,
    0x5100000000201ff, 0x5100000000401ff, 0x5100000000801ff, 0x5100000001001ff,
    0x5100000002001ff, 0x5100000004001ff, 0x5100000008001ff, 0x5100000010001ff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 mask
set 1 part 11 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MaskSet1Part11 : Array ℕ :=
  #[0x5100000020001ff, 0x5100000040001ff, 0x5100000080001ff, 0x5100000100001ff,
    0x5100000200001ff, 0x8000028000003ff, 0x8000028000005ff, 0x8000028000009ff,
    0x8000028000011ff, 0x8000028000021ff, 0x8000028000041ff, 0x8000028000081ff,
    0x8000028000101ff, 0x8000028000201ff, 0x8000028000401ff, 0x8000028000801ff,
    0x8000028001001ff, 0x8000028002001ff, 0x8000028004001ff, 0x8000028008001ff,
    0x8000028010001ff, 0x8000028020001ff, 0x8000028040001ff, 0x8000028080001ff,
    0x8000028100001ff, 0x8000028200001ff, 0x10018000000003ff, 0x10018000000005ff,
    0x10018000000009ff, 0x10018000000011ff, 0x10018000000021ff, 0x10018000000041ff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 mask
set 1 part 12 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MaskSet1Part12 : Array ℕ :=
  #[0x10018000000081ff, 0x10018000000101ff, 0x10018000000201ff, 0x10018000000401ff,
    0x10018000000801ff, 0x10018000001001ff, 0x10018000002001ff, 0x10018000004001ff,
    0x10018000008001ff, 0x10018000010001ff, 0x10018000020001ff, 0x10018000040001ff,
    0x10018000080001ff, 0x10018000100001ff, 0x10018000200001ff, 0x20021000000003ff,
    0x20021000000005ff, 0x20021000000009ff, 0x20021000000011ff, 0x20021000000021ff,
    0x20021000000041ff, 0x20021000000081ff, 0x20021000000101ff, 0x20021000000201ff,
    0x20021000000401ff, 0x20021000000801ff, 0x20021000001001ff, 0x20021000002001ff,
    0x20021000004001ff, 0x20021000008001ff, 0x20021000010001ff, 0x20021000020001ff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 mask
set 1 part 13 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MaskSet1Part13 : Array ℕ :=
  #[0x20021000040001ff, 0x20021000080001ff, 0x20021000100001ff, 0x20021000200001ff,
    0x40000044000003ff, 0x40000044000005ff, 0x40000044000009ff, 0x40000044000011ff,
    0x40000044000021ff, 0x40000044000041ff, 0x40000044000081ff, 0x40000044000101ff,
    0x40000044000201ff, 0x40000044000401ff, 0x40000044000801ff, 0x40000044001001ff,
    0x40000044002001ff, 0x40000044004001ff, 0x40000044008001ff, 0x40000044010001ff,
    0x40000044020001ff, 0x40000044040001ff, 0x40000044080001ff, 0x40000044100001ff,
    0x40000044200001ff, 0xf02400001ff, 0x46600400001ff, 0x46902000001ff, 0x400680c00001ff,
    0x400982800001ff, 0x446080800001ff, 0x800611400001ff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 mask
set 1 part 14 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MaskSet1Part14 : Array ℕ :=
  #[0x800913000001ff, 0x846011000001ff, 0xc00091800001ff, 0x2280600400001ff,
    0x2280902000001ff, 0x22c6000000001ff, 0x2680080800001ff, 0x2a80011000001ff,
    0x5100600400001ff, 0x5100902000001ff, 0x5146000000001ff, 0x5500080800001ff,
    0x5900011000001ff, 0x7380000000001ff, 0x8000628400001ff, 0x800092a000001ff,
    0x8046028000001ff, 0x84000a8800001ff, 0x8800039000001ff, 0xa280028000001ff,
    0xd100028000001ff, 0x10018600400001ff, 0x10018902000001ff, 0x1005e000000001ff,
    0x10418080800001ff, 0x10818011000001ff, 0x12298000000001ff, 0x15118000000001ff,
    0x18018028000001ff, 0x20021600400001ff, 0x20021902000001ff, 0x20067000000001ff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 mask
set 1 part 15 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MaskSet1Part15 : Array ℕ :=
  #[0x20421080800001ff, 0x20821011000001ff, 0x222a1000000001ff, 0x25121000000001ff,
    0x28021028000001ff, 0x30039000000001ff, 0x40000644400001ff, 0x40000946000001ff,
    0x40046044000001ff, 0x404000c4800001ff, 0x40800055000001ff, 0x42280044000001ff,
    0x45100044000001ff, 0x4800006c000001ff, 0x50018044000001ff, 0x60021044000001ff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 mask
set 1 chunks genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MaskSet1Chunks : Array (Array ℕ) :=
  #[candidate25BundledGrouped310Genus1Q31MaskSet1Part0,
    candidate25BundledGrouped310Genus1Q31MaskSet1Part1,
    candidate25BundledGrouped310Genus1Q31MaskSet1Part2,
    candidate25BundledGrouped310Genus1Q31MaskSet1Part3,
    candidate25BundledGrouped310Genus1Q31MaskSet1Part4,
    candidate25BundledGrouped310Genus1Q31MaskSet1Part5,
    candidate25BundledGrouped310Genus1Q31MaskSet1Part6,
    candidate25BundledGrouped310Genus1Q31MaskSet1Part7,
    candidate25BundledGrouped310Genus1Q31MaskSet1Part8,
    candidate25BundledGrouped310Genus1Q31MaskSet1Part9,
    candidate25BundledGrouped310Genus1Q31MaskSet1Part10,
    candidate25BundledGrouped310Genus1Q31MaskSet1Part11,
    candidate25BundledGrouped310Genus1Q31MaskSet1Part12,
    candidate25BundledGrouped310Genus1Q31MaskSet1Part13,
    candidate25BundledGrouped310Genus1Q31MaskSet1Part14,
    candidate25BundledGrouped310Genus1Q31MaskSet1Part15]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 mask
set 1 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MaskSet1 : List ℕ :=
  groupedMaskChunkList candidate25BundledGrouped310Genus1Q31MaskSet1Chunks

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 mask
set 2 part 0 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MaskSet2Part0 : Array ℕ :=
  #[0x1ff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 mask
set 2 chunks genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MaskSet2Chunks : Array (Array ℕ) :=
  #[candidate25BundledGrouped310Genus1Q31MaskSet2Part0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 mask
set 2 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MaskSet2 : List ℕ :=
  groupedMaskChunkList candidate25BundledGrouped310Genus1Q31MaskSet2Chunks

/-- The residue classes or their indices for candidate 25 bundled grouped 310 genus 1 q 31 chunk
set.
-/
def candidate25BundledGrouped310Genus1Q31ChunkSet : ℕ → Array (Array ℕ)
  | 0 => candidate25BundledGrouped310Genus1Q31MaskSet0Chunks
  | 1 => candidate25BundledGrouped310Genus1Q31MaskSet1Chunks
  | 2 => candidate25BundledGrouped310Genus1Q31MaskSet2Chunks
  | _ => #[]

/-- The residue classes or their indices for candidate 25 bundled grouped 310 genus 1 q 31 set. -/
def candidate25BundledGrouped310Genus1Q31Set (r : ℕ) : List ℕ :=
  groupedMaskChunkList (candidate25BundledGrouped310Genus1Q31ChunkSet r)

/-- The residue classes or their indices for candidate 25 bundled grouped 310 genus 1 q 31 classes.
-/
def candidate25BundledGrouped310Genus1Q31Classes (r : ℕ) :=
  candidate25BundledGrouped310Genus1Q31Set (candidate25BundledGrouped310Genus1Q31Code r)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 words
genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31Words (j : ℕ) : ℕ :=
  (#[freelyPackedNat%[0x9e16c004d8006,
            0x0dcb0000000000002016a06f000000000000062540003540059de83000000120],
          freelyPackedNat%[0x17c7c000df00c960,
            0x414b00000000f60018d00000001dc001b800000000813f99e51569000001d605],
          freelyPackedNat%[0xc21199a0,
            0x29d514820404050c4d61b406011307d0285f91804d490649d3ac8c58c3b039b7],
          freelyPackedNat%[0xdd61000001fd3,
            0x443457c003a05871000000006bc002280000000184da01c0007d927756f00000],
          freelyPackedNat%[0x1e85c000006d0001,
            0x1400000d0001191910d15000000007900000000201f7738e9001a2000005e400],
          freelyPackedNat%[0x5e00000000000004,
            0x69a37615c8340039c00000000005100000001340000000000104001d02144171],
          freelyPackedNat%[0x36d774c400000000,
            0x000011000000aa4f000000c7409d06800015800390663b951000007cdd700000],
          freelyPackedNat%[0x1fa5b8ab000000,
            0x00003a84953c0000097001f200000325d90007e000a76180000124001d100000],
          freelyPackedNat%[0x16840c006,
            0x4432001ef700e200033000000000009100000c3458f30013354c00000000018b],
          freelyPackedNat%[0x13c006f800584008,
            0x28000006c1fd5200000000004fd1c00000838d36fc0033425260000005075000],
          freelyPackedNat%[0x69001764,
            0x750f28de767400484006240005892000007884045000000000515a27c00001ac],
          freelyPackedNat%[0x9d2900000000005,
            0xb40022000001f651c47001bb00000000000f57d0000000200000000013733c00],
          freelyPackedNat%[0x1a9001803f0000,
            0x01cf000575101253400128000000000039508fa65c000d90c001ba65400225d6],
          freelyPackedNat%[0x12e00000180000,
            0x00ce5d4007b890690a400068000000f083001e3000001cc00004004540081800],
          freelyPackedNat%[0x7c00022e07000000,
            0x00820bd603180008d5d00000131fc00000728000011700000000224115600000],
          freelyPackedNat%[0x1a1000002,
            0xa4000001a59400730c14e05d1684364cd8000000006e6c0002a0000000000000],
          freelyPackedNat%[0x5ec003b4000013b0,
            0x012a7e000001ed0003e6c49144800214f500000840000018c00000000d953907],
          freelyPackedNat%[0x1da4b000009c32,
            0x658200000000005ac000a400000fd000a6000001dc26001b6000001f4000b800],
          freelyPackedNat%[0xec00000001980,
            0xb00000000000a50020c6054821db94d40032c000000000059671ff4b40004558],
          freelyPackedNat%[0x82c00000001c9053,
            0x8400001320e00074c005a8006b4000008d42076001e600000000003812600000],
          freelyPackedNat%[0x50c0b77c00284790,
            0x24000004271400000000016656c008246b0000061c0049c002fc7b000006f455],
          freelyPackedNat%[0x3155700071615fe0,
            0x019f42400000000011e000f85c85e00000000000b50a00000000006958f00000],
          freelyPackedNat%[0x5dc8000dc0,
            0x0067488000017f001eb000000557a6980000000001cd7780f000d40000000000],
          freelyPackedNat%[0x1c555ea4f4003,
            0x28000349b7e50b000003e5c9000006580000000000008084b438000009c000f2],
          freelyPackedNat%[0x6c0000000000940,
            0x0000001ab00000000002180002070551620dc9a0000074800134000006566c00],
          freelyPackedNat%[0x18a2814a378000,
            0x00007080000000320f07a5fb0013a000006c8000000c49400641396f2084ac00],
          freelyPackedNat%[0x6b8007c48476c000,
            0x0000650000c00000000394c41a80023d5e705640000000000000002540000018],
          freelyPackedNat%[0x2edc72dcb2564b62,
            0xb4b12c0bd2b1aa3ecbc4a18e2d111348ba810ae5ccb9399e52f8b5000f418c1e],
          freelyPackedNat%[0x24c3a07513000000,
            0x02030012300000001b5001e1000000002b519416cd700000014cef000b32e140],
          freelyPackedNat%[0x1380069c0046dec0,
            0x000000000000f14bcd70000000000000a23fc00238005d20f0d4000018800048],
          freelyPackedNat%[0xcc000000017c0,
            0x000038d9971800000f7531067d400001e04f82a0000047c00000000fc005b078],
          1199] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 masks
part 0 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MasksPart0 : Array ℕ :=
  #[511, 1023, 1535, 2047, 2559, 3071, 3583, 4607, 5119, 5631, 6655, 8703, 9215, 9727,
    10751, 12799, 16895, 17407, 17919, 18943, 20991, 25087, 33279, 33791, 34303, 35327,
    37375, 41471, 49663, 66047, 66559, 67071, 68095, 70143, 74239, 82431, 98815, 131583,
    132095, 132607, 133631, 135679, 139775, 147967, 164351, 197119, 262655, 263167,
    263679, 264703, 266751, 270847, 279039, 295423, 328191, 393727, 524799, 525311,
    525823, 526847, 528895, 532991, 541183, 557567]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 masks
part 1 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MasksPart1 : Array ℕ :=
  #[590335, 655871, 786943, 1049087, 1049599, 1050111, 1051135, 1053183, 1057279, 1065471,
    1081855, 1114623, 1180159, 1311231, 1573375, 2097663, 2098175, 2098687, 2099711,
    2101759, 2105855, 2114047, 2130431, 2163199, 2228735, 2359807, 2621951, 3146239,
    4194815, 4195327, 4195839, 4196863, 4198911, 4203007, 4211199, 4227583, 4260351,
    4325887, 4456959, 4719103, 5243391, 6291967, 8389119, 8389631, 8390143, 8391167,
    8393215, 8397311, 8405503, 8421887, 8454655, 8520191, 8651263, 8913407, 9437695,
    10486271, 12583423, 16777727, 16778239, 16778751, 16779775, 16781823, 16785919,
    16794111]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 masks
part 2 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MasksPart2 : Array ℕ :=
  #[16810495, 16843263, 16908799, 17039871, 17302015, 17826303, 18874879, 20972031,
    25166335, 33554943, 33555455, 33555967, 33556991, 33559039, 33563135, 33571327,
    33587711, 33620479, 33686015, 33817087, 34079231, 34603519, 35652095, 37749247,
    41943551, 50332159, 67109375, 67109887, 67110399, 67111423, 67113471, 67117567,
    67125759, 67142143, 67174911, 67240447, 67371519, 67633663, 68157951, 69206527,
    71303679, 75497983, 83886591, 100663807, 134218239, 134218751, 134219263, 134220287,
    134222335, 134226431, 134234623, 134251007, 134283775, 134349311, 134480383,
    134742527, 135266815, 136315391, 138412543, 142606847, 150995455, 167772671,
    201327103, 268435967]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 masks
part 3 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MasksPart3 : Array ℕ :=
  #[268436479, 268436991, 268438015, 268440063, 268444159, 268452351, 268468735,
    268501503, 268567039, 268698111, 268960255, 269484543, 270533119, 272630271,
    276824575, 285213183, 301990399, 335544831, 402653695, 536871423, 536871935,
    536872447, 536873471, 536875519, 536879615, 536887807, 536904191, 536936959,
    537002495, 537133567, 537395711, 537919999, 538968575, 541065727, 545260031,
    553648639, 570425855, 603980287, 671089151, 805306879, 6598143508991, 6598143509503,
    6598143510015, 6598143511039, 6598143513087, 6598143517183, 6598143525375,
    6598143541759, 6598143574527, 6598143640063, 6598143771135, 6598144033279,
    6598144557567, 6598145606143, 6598147703295, 6598151897599, 6598160286207,
    6598177063423, 6598210617855, 6598277726719, 6598411944447, 6598680379903,
    9904194585087, 9904194585599]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 masks
part 4 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MasksPart4 : Array ℕ :=
  #[9904194586111, 9904194587135, 9904194589183, 9904194593279, 9904194601471,
    9904194617855, 9904194650623, 9904194716159, 9904194847231, 9904195109375,
    9904195633663, 9904196682239, 9904198779391, 9904202973695, 9904211362303,
    9904228139519, 9904261693951, 9904328802815, 9904463020543, 9904731455999,
    16502338093567, 1231453023109631, 1231453023110143, 1231453023110655,
    1231453023111679, 1231453023113727, 1231453023117823, 1231453023126015,
    1231453023142399, 1231453023175167, 1231453023240703, 1231453023371775,
    1231453023633919, 1231453024158207, 1231453025206783, 1231453027303935,
    1231453031498239, 1231453039886847, 1231453056664063, 1231453090218495,
    1231453157327359, 1231453291545087, 1231453559980543, 1238051166618111,
    1241357217694207, 18014950412780031, 18014950412780543, 18014950412781055,
    18014950412782079, 18014950412784127, 18014950412788223, 18014950412796415,
    18014950412812799, 18014950412845567, 18014950412911103, 18014950413042175,
    18014950413304319, 18014950413828607, 18014950414877183, 18014950416974335,
    18014950421168639, 18014950429557247, 18014950446334463, 18014950479888895]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 masks
part 5 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MasksPart5 : Array ℕ :=
  #[18014950546997759, 18014950681215487, 18014950949650943, 18021548556288511,
    18024854607364607, 19246403435889151, 36028870033408511, 36028870033409023,
    36028870033409535, 36028870033410559, 36028870033412607, 36028870033416703,
    36028870033424895, 36028870033441279, 36028870033474047, 36028870033539583,
    36028870033670655, 36028870033932799, 36028870034457087, 36028870035505663,
    36028870037602815, 36028870041797119, 36028870050185727, 36028870066962943,
    36028870100517375, 36028870167626239, 36028870301843967, 36028870570279423,
    36035468176916991, 36038774227993087, 37260323056517631, 54043820446188031,
    155374187144282623, 155374187144283135, 155374187144283647, 155374187144284671,
    155374187144286719, 155374187144290815, 155374187144299007, 155374187144315391,
    155374187144348159, 155374187144413695, 155374187144544767, 155374187144806911,
    155374187145331199, 155374187146379775, 155374187148476927, 155374187152671231,
    155374187161059839, 155374187177837055, 155374187211391487, 155374187278500351,
    155374187412718079, 155374187681153535, 155380785287791103, 155384091338867199,
    156605640167391743, 173389137557062143, 191403057177690623, 364791569817010687,
    364791569817011199, 364791569817011711, 364791569817012735, 364791569817014783]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 masks
part 6 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MasksPart6 : Array ℕ :=
  #[364791569817018879, 364791569817027071, 364791569817043455, 364791569817076223,
    364791569817141759, 364791569817272831, 364791569817534975, 364791569818059263,
    364791569819107839, 364791569821204991, 364791569825399295, 364791569833787903,
    364791569850565119, 364791569884119551, 364791569951228415, 364791570085446143,
    364791570353881599, 364798167960519167, 364801474011595263, 366023022840119807,
    382806520229790207, 400820439850418687, 520165756961292799, 576460924102115839,
    576460924102116351, 576460924102116863, 576460924102117887, 576460924102119935,
    576460924102124031, 576460924102132223, 576460924102148607, 576460924102181375,
    576460924102246911, 576460924102377983, 576460924102640127, 576460924103164415,
    576460924104212991, 576460924106310143, 576460924110504447, 576460924118893055,
    576460924135670271, 576460924169224703, 576460924236333567, 576460924370551295,
    576460924638986751, 576467522245624319, 576470828296700415, 577692377125224959,
    594475874514895359, 612489794135523839, 731835111246397951, 941252493919126015,
    1153343717071913471, 1153343717071913983, 1153343717071914495, 1153343717071915519,
    1153343717071917567, 1153343717071921663, 1153343717071929855, 1153343717071946239,
    1153343717071979007, 1153343717072044543, 1153343717072175615, 1153343717072437759]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 masks
part 7 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MasksPart7 : Array ℕ :=
  #[1153343717072962047, 1153343717074010623, 1153343717076107775, 1153343717080302079,
    1153343717088690687, 1153343717105467903, 1153343717139022335, 1153343717206131199,
    1153343717340348927, 1153343717608784383, 1153350315215421951, 1153353621266498047,
    1154575170095022591, 1171358667484692991, 1189372587105321471, 1308717904216195583,
    1518135286888923647, 1729804641174028799, 2306423551353160191, 2306423551353160703,
    2306423551353161215, 2306423551353162239, 2306423551353164287, 2306423551353168383,
    2306423551353176575, 2306423551353192959, 2306423551353225727, 2306423551353291263,
    2306423551353422335, 2306423551353684479, 2306423551354208767, 2306423551355257343,
    2306423551357354495, 2306423551361548799, 2306423551369937407, 2306423551386714623,
    2306423551420269055, 2306423551487377919, 2306423551621595647, 2306423551890031103,
    2306430149496668671, 2306433455547744767, 2307655004376269311, 2324438501765939711,
    2342452421386568191, 2461797738497442303, 2671215121170170367, 2882884475455275519,
    3459767268425073151, 4611686310485164543, 4611686310485165055, 4611686310485165567,
    4611686310485166591, 4611686310485168639, 4611686310485172735, 4611686310485180927,
    4611686310485197311, 4611686310485230079, 4611686310485295615, 4611686310485426687,
    4611686310485688831, 4611686310486213119, 4611686310487261695, 4611686310489358847]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 masks
part 8 genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31MasksPart8 : Array ℕ :=
  #[4611686310493553151, 4611686310501941759, 4611686310518718975, 4611686310552273407,
    4611686310619382271, 4611686310753599999, 4611686311022035455, 4611692908628673023,
    4611696214679749119, 4612917763508273663, 4629701260897944063, 4647715180518572543,
    4767060497629446655, 4976477880302174719, 5188147234587279871, 5765030027557077503,
    6918109861838324223]

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 masks
genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31Masks (j : ℕ) : ℕ :=
  let part :=
    match j / 64 with
    | 0 => candidate25BundledGrouped310Genus1Q31MasksPart0
    | 1 => candidate25BundledGrouped310Genus1Q31MasksPart1
    | 2 => candidate25BundledGrouped310Genus1Q31MasksPart2
    | 3 => candidate25BundledGrouped310Genus1Q31MasksPart3
    | 4 => candidate25BundledGrouped310Genus1Q31MasksPart4
    | 5 => candidate25BundledGrouped310Genus1Q31MasksPart5
    | 6 => candidate25BundledGrouped310Genus1Q31MasksPart6
    | 7 => candidate25BundledGrouped310Genus1Q31MasksPart7
    | 8 => candidate25BundledGrouped310Genus1Q31MasksPart8
    | _ => #[]
  part.getD (j % 64) 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 mask
genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31Mask (i : ℕ) :=
  candidate25BundledGrouped310Genus1Q31Masks
    (((candidate25BundledGrouped310Genus1Q31Words (i / 32)) >>> (10 * (i % 32))) % 1024)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 31 choice
genus certificate.
-/
def candidate25BundledGrouped310Genus1Q31Choice : SplitPrimeChart 31 → ℕ
  | .inl (a, b) => candidate25BundledGrouped310Genus1Q31Mask (31 * a.val + b.val)
  | .inr (.inl z) => candidate25BundledGrouped310Genus1Q31Mask (961 + z.val)
  | .inr (.inr b) => candidate25BundledGrouped310Genus1Q31Mask (if b then 992 else 993)

local instance candidate25BundledGrouped310Genus1Q2ChartPrime : Fact (Nat.Prime 2) :=
  ⟨by decide⟩

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 2 chart
check genus certificate.
-/
def candidate25BundledGrouped310Genus1Q2ChartCheck (r : SplitPrimeChart 2) :=
  groupedProjectiveCheck (detFiftyEightFamilySources 1)
    candidate25BundledGrouped310Genus1Frames candidate25BundledGrouped310Genus1Q2Classes
    (candidate25BundledGrouped310Genus1Q2Choice r) r

private theorem candidate25BundledGrouped310Genus1Q2Row0 :
    ∀ z : Fin 2, candidate25BundledGrouped310Genus1Q2ChartCheck (.inl (0, z)) = true := by
  decide +kernel
private theorem candidate25BundledGrouped310Genus1Q2Row1 :
    ∀ z : Fin 2, candidate25BundledGrouped310Genus1Q2ChartCheck (.inl (1, z)) = true := by
  decide +kernel

theorem candidate25BundledGrouped310Genus1Q2Supports :
    GroupedCosetSupports (detFiftyEightFamilySources 1)
      candidate25BundledGrouped310Genus1Frames 2
      candidate25BundledGrouped310Genus1Q2Classes :=
  by
  apply
    groupedCosetSupports_of_projective _ _ _ candidate25BundledGrouped310Genus1Q2Choice
  · have h :
      ∀ a k : Fin 2,
        a.val ≠ 0 →
          candidate25BundledGrouped310Genus1Q2Code ((a.val ^ 2 * k.val) % 2) =
            candidate25BundledGrouped310Genus1Q2Code k.val :=
      by decide +kernel
    intro a k ha
    exact congrArg candidate25BundledGrouped310Genus1Q2Set (h a k ha)
  · intro r
    cases r with
    | inl pair =>
      rcases pair with ⟨a, z⟩
      fin_cases a
      · exact candidate25BundledGrouped310Genus1Q2Row0 z
      · exact candidate25BundledGrouped310Genus1Q2Row1 z
    | inr tail =>
      exact
        (by decide +kernel :
            ∀ t, candidate25BundledGrouped310Genus1Q2ChartCheck (.inr t) = true)
          tail

local instance candidate25BundledGrouped310Genus1Q5ChartPrime : Fact (Nat.Prime 5) :=
  ⟨by decide⟩

/-- The residue or lattice data checked by the candidate 25 bundled grouped 310 genus 1 q 5 chart
check genus certificate.
-/
def candidate25BundledGrouped310Genus1Q5ChartCheck (r : SplitPrimeChart 5) :=
  groupedProjectiveCheck (detFiftyEightFamilySources 1)
    candidate25BundledGrouped310Genus1Frames candidate25BundledGrouped310Genus1Q5Classes
    (candidate25BundledGrouped310Genus1Q5Choice r) r

private theorem candidate25BundledGrouped310Genus1Q5Row0 :
    ∀ z : Fin 5, candidate25BundledGrouped310Genus1Q5ChartCheck (.inl (0, z)) = true := by
  decide +kernel
private theorem candidate25BundledGrouped310Genus1Q5Row1 :
    ∀ z : Fin 5, candidate25BundledGrouped310Genus1Q5ChartCheck (.inl (1, z)) = true := by
  decide +kernel
private theorem candidate25BundledGrouped310Genus1Q5Row2 :
    ∀ z : Fin 5, candidate25BundledGrouped310Genus1Q5ChartCheck (.inl (2, z)) = true := by
  decide +kernel
private theorem candidate25BundledGrouped310Genus1Q5Row3 :
    ∀ z : Fin 5, candidate25BundledGrouped310Genus1Q5ChartCheck (.inl (3, z)) = true := by
  decide +kernel
private theorem candidate25BundledGrouped310Genus1Q5Row4 :
    ∀ z : Fin 5, candidate25BundledGrouped310Genus1Q5ChartCheck (.inl (4, z)) = true := by
  decide +kernel

theorem candidate25BundledGrouped310Genus1Q5Supports :
    GroupedCosetSupports (detFiftyEightFamilySources 1)
      candidate25BundledGrouped310Genus1Frames 5
      candidate25BundledGrouped310Genus1Q5Classes :=
  by
  apply
    groupedCosetSupports_of_projective _ _ _ candidate25BundledGrouped310Genus1Q5Choice
  · have h :
      ∀ a k : Fin 5,
        a.val ≠ 0 →
          candidate25BundledGrouped310Genus1Q5Code ((a.val ^ 2 * k.val) % 5) =
            candidate25BundledGrouped310Genus1Q5Code k.val :=
      by decide +kernel
    intro a k ha
    exact congrArg candidate25BundledGrouped310Genus1Q5Set (h a k ha)
  · intro r
    cases r with
    | inl pair =>
      rcases pair with ⟨a, z⟩
      fin_cases a
      · exact candidate25BundledGrouped310Genus1Q5Row0 z
      · exact candidate25BundledGrouped310Genus1Q5Row1 z
      · exact candidate25BundledGrouped310Genus1Q5Row2 z
      · exact candidate25BundledGrouped310Genus1Q5Row3 z
      · exact candidate25BundledGrouped310Genus1Q5Row4 z
    | inr tail =>
      exact
        (by decide +kernel :
            ∀ t, candidate25BundledGrouped310Genus1Q5ChartCheck (.inr t) = true)
          tail

end Freely290
