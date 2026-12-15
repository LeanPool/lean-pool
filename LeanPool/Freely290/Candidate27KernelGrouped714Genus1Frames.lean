/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.DetSeventyFourPeriodicFamily
public import LeanPool.Freely290.GroupedCosetSignatures

/-! # Candidate 27 kernel grouped 714 genus 1 frames

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- Certificate table entries 0 through 7. -/
def candidate27KernelGrouped714Genus1FramesRows00 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![0, -714, -714], ![714, 238, 238], ![0, 238, -476]],
    ![![0, -714, -714], ![357, -357, 714], ![-357, -357, 0]],
    ![![357, 714, -714], ![595, -238, 238], ![-119, -238, -476]],
    ![![918, 612, 714], ![102, 306, -714], ![-102, 408, 0]],
    ![![612, -612, 714], ![-102, 102, 714], ![-306, -408, 0]],
    ![![816, 306, -306], ![306, -510, 510], ![-102, -306, -408]],
    ![![918, -153, 204], ![102, -255, 816], ![-102, -459, -102]],
    ![![816, 102, 1122], ![306, 663, -204], ![-102, 255, 306]]]

/-- Certificate table entries 8 through 15. -/
def candidate27KernelGrouped714Genus1FramesRows01 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![204, 1020, 170], ![-306, -102, 578], ![-408, 102, -340]],
    ![![204, -918, 34], ![102, -102, 850], ![-408, -306, -68]],
    ![![612, 918, -102], ![-102, -153, -816], ![-306, 255, -306]],
    ![![850, 612, -102], ![34, 510, 510], ![-170, 306, -408]],
    ![![102, 816, 646], ![663, 306, 34], ![255, -102, 544]],
    ![![544, -612, -102], ![-221, -510, 510], ![-323, -306, -408]],
    ![![306, 816, -646], ![-510, 306, -34], ![-306, -102, -544]],
    ![![612, -612, 102], ![-561, -510, -510], ![-51, -306, 408]]]

/-- Certificate table entries 16 through 23. -/
def candidate27KernelGrouped714Genus1FramesRows02 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![966, -84, 714], ![126, -42, -714], ![-42, -462, 0]],
    ![![126, 1008, -294], ![630, 42, -42], ![294, 210, 504]],
    ![![588, 882, 630], ![-462, 378, -546], ![-210, 42, 336]],
    ![![756, -210, -210], ![-462, -546, -546], ![-42, 210, -504]],
    ![![966, 567, 252], ![126, 105, 840], ![-42, 441, -42]],
    ![![168, 882, -630], ![-98, 378, 546], ![-434, 42, -336]],
    ![![756, 588, 966], ![-462, 315, 84], ![-42, -231, 462]],
    ![![588, -588, -42], ![-462, -609, 84], ![-210, -147, -546]]]

/-- Certificate table entries 24 through 31. -/
def candidate27KernelGrouped714Genus1FramesRows03 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![138, -507, -816], ![402, 603, -204], ![426, -75, 306]],
    ![![138, 576, 954], ![402, -402, 606], ![426, 288, 120]],
    ![![462, 672, 966], ![518, -350, 434], ![-154, -224, 392]],
    ![![120, -666, -666], ![-138, -555, 516], ![438, -39, 318]],
    ![![798, 567, -252], ![-434, 105, -840], ![-14, 441, 42]],
    ![![120, 726, 786], ![-138, 486, -654], ![438, 258, 120]],
    ![![798, -168, 1050], ![-434, -322, 406], ![-14, -448, -56]],
    ![![112, -532, 1078], ![-518, -574, -434], ![-350, 56, 112]]]

/-- Certificate table entries 32 through 39. -/
def candidate27KernelGrouped714Genus1FramesRows04 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![24, -888, 654], ![-645, -54, 6], ![141, 138, 540]],
    ![![462, -441, -504], ![518, 609, 84], ![-154, 147, -546]],
    ![![35, 798, -798], ![637, -42, 42], ![-147, -210, -504]],
    ![![182, -840, -294], ![287, 378, -546], ![455, 42, 336]],
    ![![32, 888, -654], ![-622, 54, -6], ![-288, -138, -540]],
    ![![192, -552, 1074], ![654, -6, 66], ![-96, -438, -180]],
    ![![112, 588, -966], ![-518, 315, -84], ![-350, -231, -462]],
    ![![72, -432, -930], ![498, 582, -66], ![384, -162, 276]]]

/-- Certificate table entries 40 through 47. -/
def candidate27KernelGrouped714Genus1FramesRows05 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![507, 990, 306], ![-147, -42, 714], ![-345, 222, -204]],
    ![![193, 1026, 114], ![-649, -54, -6], ![-219, 138, -540]],
    ![![396, 1026, 114], ![618, -54, -6], ![-72, 138, -540]],
    ![![318, -633, 984], ![-138, 369, 516], ![-402, -291, -18]],
    ![![248, -552, 1074], ![-613, -6, 66], ![-243, -438, -180]],
    ![![318, 792, -666], ![-138, -438, -654], ![-402, 90, -384]],
    ![![602, 721, 896], ![98, -497, 644], ![-294, 63, 210]],
    ![![345, 114, 1254], ![-657, -6, -66], ![-123, -438, 180]]]

/-- Certificate table entries 48 through 55. -/
def candidate27KernelGrouped714Genus1FramesRows06 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![498, -576, 954], ![2, 402, 606], ![-346, -288, 120]],
    ![![498, 825, -456], ![2, -401, -604], ![-346, 115, -466]],
    ![![404, 928, -382], ![-298, 337, 356], ![-358, 79, -478]],
    ![![404, -726, 786], ![-298, -486, -654], ![-358, -258, 120]],
    ![![524, 552, 1074], ![-610, 6, 66], ![-24, 438, -180]],
    ![![338, -627, 984], ![482, 555, 516], ![-226, 39, 318]],
    ![![338, 796, -646], ![482, -314, -34], ![-226, -152, -544]],
    ![![378, 1008, 294], ![-609, 42, 42], ![-189, 210, -504]]]

/-- Certificate table entries 56 through 57. -/
def candidate27KernelGrouped714Genus1FramesRows07 : Fin 2 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![762, -411, 96], ![298, 587, -356], ![-146, -163, -530]],
    ![![762, 792, 666], ![298, -438, 654], ![-146, 90, 384]]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 714 genus 1 frames genus
certificate.
-/
def candidate27KernelGrouped714Genus1Frames (i : Fin 58) : Matrix (Fin 3) (Fin 3) ℤ :=
  (Fin.append
    (Fin.append
      (Fin.append
        candidate27KernelGrouped714Genus1FramesRows00
        candidate27KernelGrouped714Genus1FramesRows01)
      (Fin.append
        candidate27KernelGrouped714Genus1FramesRows02
        candidate27KernelGrouped714Genus1FramesRows03))
    (Fin.append
      (Fin.append
        candidate27KernelGrouped714Genus1FramesRows04
        candidate27KernelGrouped714Genus1FramesRows05)
      (Fin.append
        candidate27KernelGrouped714Genus1FramesRows06
        candidate27KernelGrouped714Genus1FramesRows07))) i

theorem candidate27KernelGrouped714Genus1Gram :
    ∀ i,
      scaledMatrixTransferCheck (detSeventyFourFamilySources 0)
          (detSeventyFourFamilySources 1) (candidate27KernelGrouped714Genus1Frames i)
          714 =
        true :=
  by decide +kernel

end Freely290
