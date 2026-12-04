/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped5278Genus1Classes
public import LeanPool.Freely290.Candidate27KernelGrouped5278Genus1FrameData
public import LeanPool.Freely290.GroupedFrameKernels
public import LeanPool.Freely290.CompactGroupedCosetTransfer
public import LeanPool.Freely290.GroupedResidueOrbits014
public import LeanPool.Freely290.TiledFiniteBool

/-! # Candidate 27 kernel grouped 5278 genus 1 q14 data

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 14 n genus
certificate.
-/
def candidate27KernelGrouped5278Genus1Q14N (i : Fin 23) : Fin 3 → ℤ :=
  (#[![0, 0, 0], ![0, 7, 0], ![7, 7, 0], ![8, 8, 8], ![8, 6, 6], ![1, 12, 2], ![1, 10, 4],
          ![8, 8, 4], ![1, 12, 8], ![1, 6, 0], ![8, 10, 0], ![7, 0, 0], ![1, 8, 4],
          ![8, 12, 8], ![8, 12, 2], ![8, 1, 8], ![1, 8, 8], ![8, 6, 0], ![8, 5, 8],
          ![8, 10, 4], ![8, 1, 4], ![8, 5, 2], ![8, 13, 6]] :
        Array (Fin 3 → ℤ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 14 w genus
certificate.
-/
def candidate27KernelGrouped5278Genus1Q14W (i : Fin 119) : Fin 3 → ℤ :=
  (#[![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![7, 7, 7], ![0, 7, 7], ![6, 6, 4],
          ![2, 6, 12], ![10, 3, 9], ![5, 13, 1], ![6, 4, 8], ![13, 5, 3], ![0, 0, 0],
          ![2, 1, 6], ![10, 12, 2], ![0, 7, 7], ![0, 7, 7], ![8, 4, 10], ![4, 1, 9],
          ![4, 1, 6], ![6, 10, 4], ![8, 8, 10], ![4, 8, 6], ![3, 5, 9], ![3, 5, 9],
          ![2, 2, 6], ![0, 7, 7], ![2, 9, 13], ![12, 8, 2], ![0, 7, 7], ![2, 2, 6],
          ![12, 1, 9], ![6, 11, 1], ![0, 0, 0], ![7, 7, 7], ![4, 0, 10], ![0, 7, 0],
          ![0, 0, 0], ![0, 0, 0], ![10, 6, 8], ![0, 0, 0], ![0, 0, 0], ![0, 7, 7],
          ![7, 7, 7], ![8, 7, 13], ![12, 10, 6], ![0, 0, 0], ![12, 0, 6], ![12, 5, 8],
          ![0, 0, 0], ![0, 0, 0], ![0, 7, 7], ![2, 0, 8], ![0, 0, 0], ![2, 6, 12],
          ![0, 7, 7], ![5, 3, 11], ![2, 11, 1], ![6, 3, 11], ![8, 3, 13], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![7, 7, 7], ![7, 7, 7], ![6, 4, 8], ![4, 2, 6],
          ![9, 1, 3], ![6, 12, 2], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 7, 7], ![7, 7, 7], ![7, 7, 7], ![0, 7, 7],
          ![0, 7, 7], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![8, 10, 6],
          ![0, 7, 7], ![0, 0, 0], ![0, 0, 0], ![7, 7, 7], ![8, 10, 6], ![0, 7, 0],
          ![7, 7, 7], ![0, 0, 0], ![0, 7, 0], ![7, 7, 7], ![0, 0, 0], ![0, 0, 0],
          ![0, 7, 7], ![0, 0, 0], ![0, 7, 0], ![7, 7, 7], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![7, 7, 7], ![11, 5, 3], ![0, 7, 0], ![12, 8, 2], ![12, 12, 8],
          ![0, 7, 0], ![1, 3, 13], ![0, 7, 0], ![9, 13, 5], ![7, 7, 7], ![7, 7, 7],
          ![0, 0, 0], ![0, 7, 7], ![0, 7, 7], ![0, 0, 0]] :
        Array (Fin 3 → ℤ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 14 labels
part 0 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q14LabelsPart0 : Array ℕ :=
  #[0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 0, 9, 10, 1, 11, 4, 6, 12, 13, 14, 14, 15, 16, 17,
    11, 18, 19, 11, 17, 20, 21, 0, 1, 4, 1, 0, 0, 4, 0, 0, 1, 1, 22, 4, 0, 4, 22, 0, 0, 1,
    4, 0, 4, 1, 22, 22, 22, 22, 0, 0, 0, 11]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 14 labels
part 1 genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q14LabelsPart1 : Array ℕ :=
  #[1, 4, 3, 5, 4, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 14, 1, 0, 0, 1, 14, 11,
    11, 0, 11, 11, 0, 0, 11, 0, 1, 11, 0, 0, 0, 11, 8, 1, 7, 14, 11, 12, 1, 21, 1, 11, 0,
    1, 1, 0]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 14 labels
genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q14Labels (j : ℕ) : ℕ :=
  let part :=
    match j / 64 with
    | 0 => candidate27KernelGrouped5278Genus1Q14LabelsPart0
    | 1 => candidate27KernelGrouped5278Genus1Q14LabelsPart1
    | _ => #[]
  part.getD (j % 64) 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 14 kind
genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q14Kind (i : Fin 119) : Fin 23 :=
  ⟨candidate27KernelGrouped5278Genus1Q14Labels i.val % 23, Nat.mod_lt _ (by decide)⟩

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 14 cols
genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q14Cols (i : Fin 23) : ℕ :=
  (#[0x4800e590cf07e0702643620000100f, 0x3284080120f80100880c1400008010, 0x20,
          0x40000000000000040, 0x120050a08800020080, 0x80000000000000100, 0x40200,
          0x800000000000000000000000400, 0x200000000000000000000000800, 0x2000, 0x4000,
          0x421126c0000008000000024010000, 0x4000000000000000000000080000, 0x100000,
          0x1000021000000000000000600000, 0x800000, 0x1000000, 0x42000000, 0x8000000,
          0x10000000, 0x80000000, 0x10000000000000000000100000000, 0xf01100000000000] :
        Array (ℕ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 14 k genus
certificate.
-/
def candidate27KernelGrouped5278Genus1Q14K :
    GroupedFrameKernels 14 23 candidate27KernelGrouped5278Genus1Frames
    where
  normal := candidate27KernelGrouped5278Genus1Q14N
  weight := candidate27KernelGrouped5278Genus1Q14W
  kind := candidate27KernelGrouped5278Genus1Q14Kind
  column := candidate27KernelGrouped5278Genus1Q14Cols
  member := by decide +kernel
  factor := by decide +kernel

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 14 val
genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q14Val (i : Fin 109) : ℕ :=
  (#[0x0, 0x4800e590cf07e0702643620000502f, 0x4800e590cf07e0702643620010102f,
          0x4800e590cf07e0702643620010502f, 0x4800e590cf07e0702643621000102f,
          0x4800e590cf07e0702643621000502f, 0x4800e590cf07e0702643621010102f,
          0x4800e590cf07e0702643624200102f, 0x4800e590cf07e0702643624200502f,
          0x4800e590cf07e0702643624210102f, 0x4800e590cf07e0702643625200102f,
          0x4800e590cf07e4702643620000106f, 0x4800e590cf07e4702643620000506f,
          0x4800e590cf07e4702643620010106f, 0x4800e590cf07e4702643621000106f,
          0x4800e590cf07e4702643624200106f, 0x4800e590cf07f27076e3ea000210af,
          0x4800e590cf07f27076e3ea000250af, 0x4800e590cf07f27076e3ea001210af,
          0x4800e590cf07f27076e3ea100210af, 0x4800e590cf07f27076e3ea420210af,
          0x4800e590cf07f67076e3ea000210ef, 0x4808e590cf07e0702643620000142f,
          0x4808e590cf07e0702643620000542f, 0x4808e590cf07e0702643620010142f,
          0x4808e590cf07e0702643621000142f, 0x4808e590cf07e0702643624200142f,
          0x4808e590cf07e4702643620000146f, 0x4808e590cf07f27076e3ea000214af,
          0x4810e592df07e0702643620060102f, 0x4810e592df07e0702643620060502f,
          0x4810e592df07e0702643620070102f, 0x4810e592df07e0702643621060102f,
          0x4810e592df07e0702643624260102f, 0x4810e592df07e4702643620060106f,
          0x4810e592df07f27076e3ea006210af, 0x4818e592df07e0702643620060142f,
          0x4c21f7fccf07e0f02643622401500f, 0x4c21f7fccf07e0f02643623405120f,
          0x4c21f7fccf07e0f02643623405520f, 0x4c21f7fccf07e0f02643626601300f,
          0x4c21f7fccf07e0f02643626601700f, 0x4c21f7fccf07e0f02643627605320f,
          0x4c21f7fccf07e4f02643622501104f, 0x4c21f7fccf07e4f02643622501504f,
          0x4c21f7fccf07e4f02643623505124f, 0x4c21f7fccf07e4f02643626701304f,
          0x4c21f7fccf07f2f076e3ea2403108f, 0x4c21f7fccf07f2f076e3ea2403508f,
          0x4c21f7fccf07f2f076e3ea3407128f, 0x4c21f7fccf07f2f076e3ea6603308f,
          0x4c21f7fccf07f6f076e3ea250310cf, 0x4c23f7fccf07e0f02643622411180f,
          0x4c23f7fccf07e0f02643622411580f, 0x4c23f7fccf07e0f026436234151a0f,
          0x4c23f7fccf07e0f02643626611380f, 0x4c23f7fccf07e4f02643622511184f,
          0x4c23f7fccf07f2f076e3ea2413188f, 0x4c31f7fedf07e8f02643622461110f,
          0x4c31f7fedf07e8f02643622461510f, 0x4c31f7fedf07e8f02643623465130f,
          0x4c31f7fedf07e8f02643626661310f, 0x4c31f7fedf07ecf02643622561114f,
          0x4c31f7fedf07faf076e3ea2463118f, 0x4c33f7fedf07e8f02643622471190f,
          0x4c69f7fccf07e0f02643622409140f, 0x4c69f7fccf07e0f02643622409540f,
          0x4c69f7fccf07e0f0264362340d160f, 0x4c69f7fccf07e0f02643626609340f,
          0x4c69f7fccf07e4f02643622509144f, 0x4c69f7fccf07f2f076e3ea240b148f,
          0x4c6bf7fccf07e0f026436224191c0f, 0x4c79f7fedf07e8f02643622469150f,
          0x7a84ed91efffe170ae4f760000d01f, 0x7a84ed91efffe170ae4f760810901f,
          0x7a84ed91efffe170ae4f760810d01f, 0x7a84ed91efffe170ae4f761000901f,
          0x7a84ed91efffe170ae4f761000d01f, 0x7a84ed91efffe170ae4f761810901f,
          0x7a84ed91efffe170ae4f764200901f, 0x7a84ed91efffe170ae4f764200d01f,
          0x7a84ed91efffe170ae4f764a10901f, 0x7a84ed91efffe170ae4f765200901f,
          0x7a84ed91efffe570ae4f760080905f, 0x7a84ed91efffe570ae4f760080d05f,
          0x7a84ed91efffe570ae4f760890905f, 0x7a84ed91efffe570ae4f761080905f,
          0x7a84ed91efffe570ae4f764280905f, 0x7a84ed91effff37ffffffe0002909f,
          0x7a84ed91effff37ffffffe0002d09f, 0x7a84ed91effff37ffffffe0812909f,
          0x7a84ed91effff37ffffffe1002909f, 0x7a84ed91effff37ffffffe4202909f,
          0x7a84ed91effff77ffffffe008290df, 0x7a8ced91efffe170ae4f768000941f,
          0x7a8ced91efffe170ae4f768000d41f, 0x7a8ced91efffe170ae4f768810941f,
          0x7a8ced91efffe170ae4f769000941f, 0x7a8ced91efffe170ae4f76c200941f,
          0x7a8ced91efffe570ae4f768080945f, 0x7a8ced91effff37ffffffe8002949f,
          0x7b94ed93ffffe170ae4f770060901f, 0x7b94ed93ffffe170ae4f770060d01f,
          0x7b94ed93ffffe170ae4f770870901f, 0x7b94ed93ffffe170ae4f771060901f,
          0x7b94ed93ffffe170ae4f774260901f, 0x7b94ed93ffffe570ae4f7700e0905f,
          0x7b94ed93fffff37fffffff0062909f, 0x7b9ced93ffffe170ae4f778060941f] :
        Array (ℕ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 14 active
genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q14Active (i : Fin 109) : List (Fin 23) :=
  (#[[], [0, 2, 10], [0, 2, 13], [0, 2, 10, 13], [0, 2, 19], [0, 2, 10, 19],
          [0, 2, 13, 19], [0, 2, 17], [0, 2, 10, 17], [0, 2, 13, 17], [0, 2, 17, 19],
          [0, 2, 3], [0, 2, 3, 10], [0, 2, 3, 13], [0, 2, 3, 19], [0, 2, 3, 17],
          [0, 2, 4], [0, 2, 4, 10], [0, 2, 4, 13], [0, 2, 4, 19], [0, 2, 4, 17],
          [0, 2, 3, 4], [0, 2, 7], [0, 2, 7, 10], [0, 2, 7, 13], [0, 2, 7, 19],
          [0, 2, 7, 17], [0, 2, 3, 7], [0, 2, 4, 7], [0, 2, 14], [0, 2, 10, 14],
          [0, 2, 13, 14], [0, 2, 14, 19], [0, 2, 14, 17], [0, 2, 3, 14], [0, 2, 4, 14],
          [0, 2, 7, 14], [0, 10, 11], [0, 6, 11, 19], [0, 6, 10, 11, 19], [0, 9, 11, 17],
          [0, 9, 10, 11, 17], [0, 6, 9, 11, 17, 19], [0, 3, 11, 16], [0, 3, 10, 11, 16],
          [0, 3, 6, 11, 16, 19], [0, 3, 9, 11, 16, 17], [0, 4, 11], [0, 4, 10, 11],
          [0, 4, 6, 11, 19], [0, 4, 9, 11, 17], [0, 3, 4, 11, 16], [0, 8, 11, 13],
          [0, 8, 10, 11, 13], [0, 6, 8, 11, 13, 19], [0, 8, 9, 11, 13, 17],
          [0, 3, 8, 11, 13, 16], [0, 4, 8, 11, 13], [0, 5, 11, 14], [0, 5, 10, 11, 14],
          [0, 5, 6, 11, 14, 19], [0, 5, 9, 11, 14, 17], [0, 3, 5, 11, 14, 16],
          [0, 4, 5, 11, 14], [0, 5, 8, 11, 13, 14], [0, 7, 11, 12], [0, 7, 10, 11, 12],
          [0, 6, 7, 11, 12, 19], [0, 7, 9, 11, 12, 17], [0, 3, 7, 11, 12, 16],
          [0, 4, 7, 11, 12], [0, 7, 8, 11, 12, 13], [0, 5, 7, 11, 12, 14], [0, 1, 10],
          [0, 1, 13, 18], [0, 1, 10, 13, 18], [0, 1, 19], [0, 1, 10, 19],
          [0, 1, 13, 18, 19], [0, 1, 17], [0, 1, 10, 17], [0, 1, 13, 17, 18],
          [0, 1, 17, 19], [0, 1, 3, 15], [0, 1, 3, 10, 15], [0, 1, 3, 13, 15, 18],
          [0, 1, 3, 15, 19], [0, 1, 3, 15, 17], [0, 1, 4, 22], [0, 1, 4, 10, 22],
          [0, 1, 4, 13, 18, 22], [0, 1, 4, 19, 22], [0, 1, 4, 17, 22],
          [0, 1, 3, 4, 15, 22], [0, 1, 7, 20], [0, 1, 7, 10, 20], [0, 1, 7, 13, 18, 20],
          [0, 1, 7, 19, 20], [0, 1, 7, 17, 20], [0, 1, 3, 7, 15, 20],
          [0, 1, 4, 7, 20, 22], [0, 1, 14, 21], [0, 1, 10, 14, 21],
          [0, 1, 13, 14, 18, 21], [0, 1, 14, 19, 21], [0, 1, 14, 17, 21],
          [0, 1, 3, 14, 15, 21], [0, 1, 4, 14, 21, 22], [0, 1, 7, 14, 20, 21]] :
        Array (List (Fin 23))).getD
    i.val []

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 14 m genus
certificate.
-/
def candidate27KernelGrouped5278Genus1Q14M :
    GroupedKernelMasks candidate27KernelGrouped5278Genus1Q14K 109
    where
  mask := candidate27KernelGrouped5278Genus1Q14Val
  active := candidate27KernelGrouped5278Genus1Q14Active
  covered := by decide +kernel

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 14 words
genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q14Words (j : ℕ) : ℕ :=
  (#[34583541360671329820725176512301026121569936060649233912768365569,
          2131355250197563572577660653010590304409568194634077026273691587749,
          141523764950585240737638534986205030837365739565463414999501402061,
          20851841584853233860553486440577058413388857417032186792588643139684,
          22277864489675842681725907420639307157683281960728300266924227442048,
          52408075282513068750844687845296461210775587402696637612797552983,
          9876542686408573303020915169415671111804860297375071835756363790,
          116008071566994429404708079911038679352840542072854168838978145664,
          10321517372975300186817228940360673031182932333850519915695574095488,
          3797824518300360647135200615239245693798090845849059050453371045381,
          6529363489522687004775758085605800706526344838744813712552040256000,
          5055427087355262048203303545694324469058578939713670644754683002908,
          27462322416104380480801470497373065891330462472536605706624,
          272175131354120554117208735299333576974114430156299609214819494,
          43119946901685861787434512199528] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 5278 genus 1 q 14 id
genus certificate.
-/
def candidate27KernelGrouped5278Genus1Q14Id (j : Fin 464) : Fin 109 :=
  ⟨(((candidate27KernelGrouped5278Genus1Q14Words (j.val / 32)) >>> (7 * (j.val % 32))) %
        128) %
      109,
    Nat.mod_lt _ (by decide)⟩

end Freely290
