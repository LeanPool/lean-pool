/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27Grouped4930Genus1ColumnBasis2

/-! # Candidate 27 grouped 4930 genus 1 column basis 2 merged windows 192

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 192
in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW192 : List ℕ :=
  [0xf802107000202d980000004c04001fe000070240080003ff,
    0xf802107000202d980080004a04001fe000070042000003ff,
    0xf802107080202d980000004804001fe000070840800003ff,
    0xf802107100202d980000004884001fe000070044000003ff,
    0xf802507040202d980000004804001fe000070040008003ff,
    0xf803107800202d980000004804001fe000078040000003ff,
    0xf804106401220398000000404c005fe000070000000483ff,
    0xf80810601220019e0041004004401fe000070001000803ff,
    0xf80a107002202d980000004804001fe000070041000003ff,
    0xf84010601820019e0041004004401fe000070000000823ff,
    0xf842107008202d980000004804001fe000070040000023ff,
    0x8f8001060002001b88000404004203fe000a70008004003ff,
    0x8f8001060002001b88000404004203fe000a70008010003ff,
    0x10f81010e4002203980000004044005fe0000700000000c3ff,
    0x20fa04176001200198000000400c001fe000070000000503ff,
    0x30fa1017e0002001980000004004001fe000070000000143ff]
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 192
c in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW192C (i : Fin 16) : ℕ :=
  (#[0xf802107000202d980000004c04001fe000070240080003ff,
          0xf802107000202d980080004a04001fe000070042000003ff,
          0xf802107080202d980000004804001fe000070840800003ff,
          0xf802107100202d980000004884001fe000070044000003ff,
          0xf802507040202d980000004804001fe000070040008003ff,
          0xf803107800202d980000004804001fe000078040000003ff,
          0xf804106401220398000000404c005fe000070000000483ff,
          0xf80810601220019e0041004004401fe000070001000803ff,
          0xf80a107002202d980000004804001fe000070041000003ff,
          0xf84010601820019e0041004004401fe000070000000823ff,
          0xf842107008202d980000004804001fe000070040000023ff,
          0x8f8001060002001b88000404004203fe000a70008004003ff,
          0x8f8001060002001b88000404004203fe000a70008010003ff,
          0x10f81010e4002203980000004044005fe0000700000000c3ff,
          0x20fa04176001200198000000400c001fe000070000000503ff,
          0x30fa1017e0002001980000004004001fe000070000000143ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 192
code in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW192Code (i : Fin 16) : ℕ :=
  (#[537, 717, 657, 747, 417, 839, 158, 292, 687, 99, 117, 385, 445, 125, 188, 126] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4930Genus1ColumnBasis2MergedW192L (i : Fin 16) : Fin 30 :=
  ⟨(candidate27Grouped4930Genus1ColumnBasis2MergedW192Code i / 30) % 30,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4930Genus1ColumnBasis2MergedW192R (i : Fin 16) : Fin 30 :=
  ⟨candidate27Grouped4930Genus1ColumnBasis2MergedW192Code i % 30,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW192Common :
    candidate27Grouped4930Genus1ColumnBasis2MergedW192.all
        (fun c ↦
          (candidate27Grouped4930Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped4930Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW192Enough :
    candidate27Grouped4930Genus1ColumnBasis2MergedW192.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4930Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4930Genus1ColumnBasis2MergedW192
    candidate27Grouped4930Genus1ColumnBasis2Cols
    candidate27Grouped4930Genus1ColumnBasis2MergedW192C
    candidate27Grouped4930Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped4930Genus1ColumnBasis2Coords
    candidate27Grouped4930Genus1ColumnBasis2MergedW192L
    candidate27Grouped4930Genus1ColumnBasis2MergedW192R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 208
in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW208 : List ℕ :=
  [0xf8003060002001980400004036001fe043072000202003ff,
    0xf8003060002001980400004416001fe043070200082003ff,
    0xf8003060002001980480004216001fe043070002002003ff,
    0xf8003060802001980400004016001fe043070800802003ff,
    0xf8003061002001980400004096001fe043070004002003ff,
    0xf8007060402001980400004016001fe04307000000a003ff,
    0xf8009060002041980210144024101fe000072000200007ff,
    0xf8009060002041980210144404101fe000070200080007ff,
    0xf8009060002041980290144204101fe000070002000007ff,
    0xf8009060802041980210144004101fe000070800800007ff,
    0xf8009061002041980210144084101fe000070004000007ff,
    0xf800d060402041980210144004101fe000070000008007ff,
    0xf8013068002001980400004016001fe043078000002003ff,
    0xf8019068002041980210144004101fe000078000000007ff,
    0xf80410601120019e004100400c401fe000070000000c03ff,
    0xf806107001202d98000000480c001fe000070040000403ff]
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 208
c in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW208C (i : Fin 16) : ℕ :=
  (#[0xf8003060002001980400004036001fe043072000202003ff,
          0xf8003060002001980400004416001fe043070200082003ff,
          0xf8003060002001980480004216001fe043070002002003ff,
          0xf8003060802001980400004016001fe043070800802003ff,
          0xf8003061002001980400004096001fe043070004002003ff,
          0xf8007060402001980400004016001fe04307000000a003ff,
          0xf8009060002041980210144024101fe000072000200007ff,
          0xf8009060002041980210144404101fe000070200080007ff,
          0xf8009060002041980290144204101fe000070002000007ff,
          0xf8009060802041980210144004101fe000070800800007ff,
          0xf8009061002041980210144084101fe000070004000007ff,
          0xf800d060402041980210144004101fe000070000008007ff,
          0xf8013068002001980400004016001fe043078000002003ff,
          0xf8019068002041980210144004101fe000078000000007ff,
          0xf80410601120019e004100400c401fe000070000000c03ff,
          0xf806107001202d98000000480c001fe000070040000403ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 208
code in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW208Code (i : Fin 16) : ℕ :=
  (#[349, 347, 353, 351, 354, 343, 19, 17, 23, 21, 24, 13, 359, 29, 249, 267] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4930Genus1ColumnBasis2MergedW208L (i : Fin 16) : Fin 30 :=
  ⟨(candidate27Grouped4930Genus1ColumnBasis2MergedW208Code i / 30) % 30,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4930Genus1ColumnBasis2MergedW208R (i : Fin 16) : Fin 30 :=
  ⟨candidate27Grouped4930Genus1ColumnBasis2MergedW208Code i % 30,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW208Common :
    candidate27Grouped4930Genus1ColumnBasis2MergedW208.all
        (fun c ↦
          (candidate27Grouped4930Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped4930Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW208Enough :
    candidate27Grouped4930Genus1ColumnBasis2MergedW208.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4930Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4930Genus1ColumnBasis2MergedW208
    candidate27Grouped4930Genus1ColumnBasis2Cols
    candidate27Grouped4930Genus1ColumnBasis2MergedW208C
    candidate27Grouped4930Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped4930Genus1ColumnBasis2Coords
    candidate27Grouped4930Genus1ColumnBasis2MergedW208L
    candidate27Grouped4930Genus1ColumnBasis2MergedW208R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 224
in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW224 : List ℕ :=
  [0xf8083060022001980400004016001fe043070001002003ff,
    0xf8089060022041980210144004101fe000070001000007ff,
    0xf8201064042203980020004044015fe000070000000093ff,
    0xf8403060082001980400004016001fe043070000002023ff,
    0xf8409060082041980210144004101fe000070000000027ff,
    0xf900106000a001982000006004801fe2804f0000024003ff,
    0xf900106000a001982000006004801fe2804f0000030003ff,
    0xfc001860002001980800005004021fe504070030004003ff,
    0xfc001860002001980800005004021fe504070030010003ff,
    0x8f8001060002001b88000404004203fe000a70408100003ff,
    0x8f8001060002001b88000404004203fe000a71008040003ff,
    0x8f8001060002001b88000404004203fe000a74008001003ff,
    0x10f81010e01020019e0041004004401fe000070000000843ff,
    0x10f81210f000202d980000004804001fe000070040000043ff,
    0x20fa201760042001980020004004011fe000070000000113ff,
    0xf804306001200198040000401e001fe043070000002403ff]
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 224
c in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW224C (i : Fin 16) : ℕ :=
  (#[0xf8083060022001980400004016001fe043070001002003ff,
          0xf8089060022041980210144004101fe000070001000007ff,
          0xf8201064042203980020004044015fe000070000000093ff,
          0xf8403060082001980400004016001fe043070000002023ff,
          0xf8409060082041980210144004101fe000070000000027ff,
          0xf900106000a001982000006004801fe2804f0000024003ff,
          0xf900106000a001982000006004801fe2804f0000030003ff,
          0xfc001860002001980800005004021fe504070030004003ff,
          0xfc001860002001980800005004021fe504070030010003ff,
          0x8f8001060002001b88000404004203fe000a70408100003ff,
          0x8f8001060002001b88000404004203fe000a71008040003ff,
          0x8f8001060002001b88000404004203fe000a74008001003ff,
          0x10f81010e01020019e0041004004401fe000070000000843ff,
          0x10f81210f000202d980000004804001fe000070040000043ff,
          0x20fa201760042001980020004004011fe000070000000113ff,
          0xf804306001200198040000401e001fe043070000002403ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 224
code in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW224Code (i : Fin 16) : ℕ :=
  (#[352, 22, 65, 101, 3, 375, 435, 386, 446, 565, 505, 325, 129, 147, 66, 251] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4930Genus1ColumnBasis2MergedW224L (i : Fin 16) : Fin 30 :=
  ⟨(candidate27Grouped4930Genus1ColumnBasis2MergedW224Code i / 30) % 30,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4930Genus1ColumnBasis2MergedW224R (i : Fin 16) : Fin 30 :=
  ⟨candidate27Grouped4930Genus1ColumnBasis2MergedW224Code i % 30,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW224Common :
    candidate27Grouped4930Genus1ColumnBasis2MergedW224.all
        (fun c ↦
          (candidate27Grouped4930Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped4930Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW224Enough :
    candidate27Grouped4930Genus1ColumnBasis2MergedW224.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4930Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4930Genus1ColumnBasis2MergedW224
    candidate27Grouped4930Genus1ColumnBasis2Cols
    candidate27Grouped4930Genus1ColumnBasis2MergedW224C
    candidate27Grouped4930Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped4930Genus1ColumnBasis2Coords
    candidate27Grouped4930Genus1ColumnBasis2MergedW224L
    candidate27Grouped4930Genus1ColumnBasis2MergedW224R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 240
in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW240 : List ℕ :=
  [0xf804906001204198021014400c101fe000070000000407ff,
    0xf82010601420019e0061004004411fe000070000000813ff,
    0xf822107004202d980020004804011fe000070040000013ff,
    0xf900106000a001982000006004801fe2804f0400120003ff,
    0xf900106000a001982000006004801fe2804f1000060003ff,
    0xf900106000a001982000006004801fe2804f4000021003ff,
    0xfc001860002001980800005004021fe504070430100003ff,
    0xfc001860002001980800005004021fe504071030040003ff,
    0xfc001860002001980800005004021fe504074030001003ff,
    0x8f8001060002001b88000404024203fe000a72008200003ff,
    0x8f8001060002001b88000404404203fe000a70208080003ff,
    0x8f8001060002001b88080404204203fe000a7000a000003ff,
    0x8f8001060802001b88000404004203fe000a70808800003ff,
    0x8f8001061002001b88000404084203fe000a7000c000003ff,
    0x8f8005060402001b88000404004203fe000a70008008003ff,
    0x8f8011068002001b88000404004203fe000a78008000003ff]
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 240
c in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW240C (i : Fin 16) : ℕ :=
  (#[0xf804906001204198021014400c101fe000070000000407ff,
          0xf82010601420019e0061004004411fe000070000000813ff,
          0xf822107004202d980020004804011fe000070040000013ff,
          0xf900106000a001982000006004801fe2804f0400120003ff,
          0xf900106000a001982000006004801fe2804f1000060003ff,
          0xf900106000a001982000006004801fe2804f4000021003ff,
          0xfc001860002001980800005004021fe504070430100003ff,
          0xfc001860002001980800005004021fe504071030040003ff,
          0xfc001860002001980800005004021fe504074030001003ff,
          0x8f8001060002001b88000404024203fe000a72008200003ff,
          0x8f8001060002001b88000404404203fe000a70208080003ff,
          0x8f8001060002001b88080404204203fe000a7000a000003ff,
          0x8f8001060802001b88000404004203fe000a70808800003ff,
          0x8f8001061002001b88000404084203fe000a7000c000003ff,
          0x8f8005060402001b88000404004203fe000a70008008003ff,
          0x8f8011068002001b88000404004203fe000a78008000003ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 240
code in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW240Code (i : Fin 16) : ℕ :=
  (#[8, 69, 87, 468, 466, 315, 566, 506, 326, 595, 535, 715, 655, 745, 415, 779] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4930Genus1ColumnBasis2MergedW240L (i : Fin 16) : Fin 30 :=
  ⟨(candidate27Grouped4930Genus1ColumnBasis2MergedW240Code i / 30) % 30,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4930Genus1ColumnBasis2MergedW240R (i : Fin 16) : Fin 30 :=
  ⟨candidate27Grouped4930Genus1ColumnBasis2MergedW240Code i % 30,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW240Common :
    candidate27Grouped4930Genus1ColumnBasis2MergedW240.all
        (fun c ↦
          (candidate27Grouped4930Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped4930Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW240Enough :
    candidate27Grouped4930Genus1ColumnBasis2MergedW240.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4930Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4930Genus1ColumnBasis2MergedW240
    candidate27Grouped4930Genus1ColumnBasis2Cols
    candidate27Grouped4930Genus1ColumnBasis2MergedW240C
    candidate27Grouped4930Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped4930Genus1ColumnBasis2Coords
    candidate27Grouped4930Genus1ColumnBasis2MergedW240L
    candidate27Grouped4930Genus1ColumnBasis2MergedW240R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 256
in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW256 : List ℕ :=
  [0x8f8081060022001b88000404004203fe000a70009000003ff,
    0x8f8401060082001b88000404004203fe000a70008000023ff,
    0x10f81030e0002001980400004016001fe043070000002043ff,
    0x10f81090e0002041980210144004101fe000070000000047ff,
    0x20fa001764002203980000004044005fe000070000000183ff,
    0xf8001060202801d8100280c004001ff830070000404003ff,
    0xf8001060202801d8100280c004001ff830070000410003ff,
    0xf80010641022039e0041004044405fe000070000000883ff,
    0xf802107400222f980000004844005fe000070040000083ff,
    0xf8203060042001980420004016011fe043070000002013ff,
    0xf8209060042041980230144004111fe000070000000017ff,
    0xf880106000300198400c084004089fe008170180004003ff,
    0xf880106000300198400c084004089fe008170180010003ff,
    0xf900106000a001982000006024801fe2804f2000220003ff,
    0xf900106000a001982000006404801fe2804f02000a0003ff,
    0xf900106000a001982080006204801fe2804f0002020003ff]
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 256
c in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW256C (i : Fin 16) : ℕ :=
  (#[0x8f8081060022001b88000404004203fe000a70009000003ff,
          0x8f8401060082001b88000404004203fe000a70008000023ff,
          0x10f81030e0002001980400004016001fe043070000002043ff,
          0x10f81090e0002041980210144004101fe000070000000047ff,
          0x20fa001764002203980000004044005fe000070000000183ff,
          0xf8001060202801d8100280c004001ff830070000404003ff,
          0xf8001060202801d8100280c004001ff830070000410003ff,
          0xf80010641022039e0041004044405fe000070000000883ff,
          0xf802107400222f980000004844005fe000070040000083ff,
          0xf8203060042001980420004016011fe043070000002013ff,
          0xf8209060042041980230144004111fe000070000000017ff,
          0xf880106000300198400c084004089fe008170180004003ff,
          0xf880106000300198400c084004089fe008170180010003ff,
          0xf900106000a001982000006024801fe2804f2000220003ff,
          0xf900106000a001982000006404801fe2804f02000a0003ff,
          0xf900106000a001982080006204801fe2804f0002020003ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 256
code in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW256Code (i : Fin 16) : ℕ :=
  (#[685, 115, 131, 4, 156, 380, 440, 159, 177, 71, 2, 388, 448, 469, 467, 473] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4930Genus1ColumnBasis2MergedW256L (i : Fin 16) : Fin 30 :=
  ⟨(candidate27Grouped4930Genus1ColumnBasis2MergedW256Code i / 30) % 30,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4930Genus1ColumnBasis2MergedW256R (i : Fin 16) : Fin 30 :=
  ⟨candidate27Grouped4930Genus1ColumnBasis2MergedW256Code i % 30,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW256Common :
    candidate27Grouped4930Genus1ColumnBasis2MergedW256.all
        (fun c ↦
          (candidate27Grouped4930Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped4930Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW256Enough :
    candidate27Grouped4930Genus1ColumnBasis2MergedW256.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4930Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4930Genus1ColumnBasis2MergedW256
    candidate27Grouped4930Genus1ColumnBasis2Cols
    candidate27Grouped4930Genus1ColumnBasis2MergedW256C
    candidate27Grouped4930Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped4930Genus1ColumnBasis2Coords
    candidate27Grouped4930Genus1ColumnBasis2MergedW256L
    candidate27Grouped4930Genus1ColumnBasis2MergedW256R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 272
in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW272 : List ℕ :=
  [0xf900106080a001982000006004801fe2804f0800820003ff,
    0xf900106100a001982000006084801fe2804f0004020003ff,
    0xf900506040a001982000006004801fe2804f0000028003ff,
    0xf901106800a001982000006004801fe2804f8000020003ff,
    0xf908106002a001982000006004801fe2804f0001020003ff,
    0xf940106008a001982000006004801fe2804f0000020023ff,
    0xfc001860002001980800005024021fe504072030200003ff,
    0xfc001860002001980800005404021fe504070230080003ff,
    0xfc001860002001980880005204021fe504070032000003ff,
    0xfc001860802001980800005004021fe504070830800003ff,
    0xfc001861002001980800005084021fe504070034000003ff,
    0xfc005860402001980800005004021fe504070030008003ff,
    0xfc011868002001980800005004021fe504078030000003ff,
    0xfc081860022001980800005004021fe504070031000003ff,
    0xfc401860082001980800005004021fe504070030000023ff,
    0x8f8041060012001b8800040400c203fe000a70008000403ff]
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 272
c in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW272C (i : Fin 16) : ℕ :=
  (#[0xf900106080a001982000006004801fe2804f0800820003ff,
          0xf900106100a001982000006084801fe2804f0004020003ff,
          0xf900506040a001982000006004801fe2804f0000028003ff,
          0xf901106800a001982000006004801fe2804f8000020003ff,
          0xf908106002a001982000006004801fe2804f0001020003ff,
          0xf940106008a001982000006004801fe2804f0000020023ff,
          0xfc001860002001980800005024021fe504072030200003ff,
          0xfc001860002001980800005404021fe504070230080003ff,
          0xfc001860002001980880005204021fe504070032000003ff,
          0xfc001860802001980800005004021fe504070830800003ff,
          0xfc001861002001980800005084021fe504070034000003ff,
          0xfc005860402001980800005004021fe504070030008003ff,
          0xfc011868002001980800005004021fe504078030000003ff,
          0xfc081860022001980800005004021fe504070031000003ff,
          0xfc401860082001980800005004021fe504070030000023ff,
          0x8f8041060012001b8800040400c203fe000a70008000403ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 272
code in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW272Code (i : Fin 16) : ℕ :=
  (#[471, 474, 405, 479, 472, 105, 596, 536, 716, 656, 746, 416, 809, 686, 116, 265] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4930Genus1ColumnBasis2MergedW272L (i : Fin 16) : Fin 30 :=
  ⟨(candidate27Grouped4930Genus1ColumnBasis2MergedW272Code i / 30) % 30,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4930Genus1ColumnBasis2MergedW272R (i : Fin 16) : Fin 30 :=
  ⟨candidate27Grouped4930Genus1ColumnBasis2MergedW272Code i % 30,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW272Common :
    candidate27Grouped4930Genus1ColumnBasis2MergedW272.all
        (fun c ↦
          (candidate27Grouped4930Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped4930Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW272Enough :
    candidate27Grouped4930Genus1ColumnBasis2MergedW272.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4930Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4930Genus1ColumnBasis2MergedW272
    candidate27Grouped4930Genus1ColumnBasis2Cols
    candidate27Grouped4930Genus1ColumnBasis2MergedW272C
    candidate27Grouped4930Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped4930Genus1ColumnBasis2Coords
    candidate27Grouped4930Genus1ColumnBasis2MergedW272L
    candidate27Grouped4930Genus1ColumnBasis2MergedW272R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 288
in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW288 : List ℕ :=
  [0x18f81010e0002001b88000404004203fe000a70008000043ff,
    0x20fa0017601020019e0041004004401fe000070000000903ff,
    0x20fa02177000202d980000004804001fe000070040000103ff,
    0xf8001060202801d8100280c004001ff830070400500003ff,
    0xf8001060202801d8100280c004001ff830071000440003ff,
    0xf8001060202801d8100280c004001ff830074000401003ff,
    0xf8003064002203980400004056005fe043070000002083ff,
    0xf8009064002243980210144044105fe000070000000087ff,
    0xf802107010202d9e0041004804401fe000070040000803ff,
    0xf880106000300198400c084004089fe008170580100003ff,
    0xf880106000300198400c084004089fe008171180040003ff,
    0xf880106000300198400c084004089fe008174180001003ff,
    0xf904106001a00198200000600c801fe2804f0000020403ff,
    0xfc04186001200198080000500c021fe504070030000403ff,
    0x8f8201060042001b88020404004213fe000a70008000013ff,
    0x10f91010e000a001982000006004801fe2804f0000020043ff]
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 288
c in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW288C (i : Fin 16) : ℕ :=
  (#[0x18f81010e0002001b88000404004203fe000a70008000043ff,
          0x20fa0017601020019e0041004004401fe000070000000903ff,
          0x20fa02177000202d980000004804001fe000070040000103ff,
          0xf8001060202801d8100280c004001ff830070400500003ff,
          0xf8001060202801d8100280c004001ff830071000440003ff,
          0xf8001060202801d8100280c004001ff830074000401003ff,
          0xf8003064002203980400004056005fe043070000002083ff,
          0xf8009064002243980210144044105fe000070000000087ff,
          0xf802107010202d9e0041004804401fe000070040000803ff,
          0xf880106000300198400c084004089fe008170580100003ff,
          0xf880106000300198400c084004089fe008171180040003ff,
          0xf880106000300198400c084004089fe008174180001003ff,
          0xf904106001a00198200000600c801fe2804f0000020403ff,
          0xfc04186001200198080000500c021fe504070030000403ff,
          0x8f8201060042001b88020404004213fe000a70008000013ff,
          0x10f91010e000a001982000006004801fe2804f0000020043ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 288
code in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW288Code (i : Fin 16) : ℕ :=
  (#[145, 189, 207, 560, 500, 320, 161, 5, 297, 568, 508, 328, 255, 266, 85, 135] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4930Genus1ColumnBasis2MergedW288L (i : Fin 16) : Fin 30 :=
  ⟨(candidate27Grouped4930Genus1ColumnBasis2MergedW288Code i / 30) % 30,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4930Genus1ColumnBasis2MergedW288R (i : Fin 16) : Fin 30 :=
  ⟨candidate27Grouped4930Genus1ColumnBasis2MergedW288Code i % 30,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW288Common :
    candidate27Grouped4930Genus1ColumnBasis2MergedW288.all
        (fun c ↦
          (candidate27Grouped4930Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped4930Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW288Enough :
    candidate27Grouped4930Genus1ColumnBasis2MergedW288.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4930Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4930Genus1ColumnBasis2MergedW288
    candidate27Grouped4930Genus1ColumnBasis2Cols
    candidate27Grouped4930Genus1ColumnBasis2MergedW288C
    candidate27Grouped4930Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped4930Genus1ColumnBasis2Coords
    candidate27Grouped4930Genus1ColumnBasis2MergedW288L
    candidate27Grouped4930Genus1ColumnBasis2MergedW288R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 304
in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW304 : List ℕ :=
  [0x10fc1018e0002001980800005004021fe504070030000043ff,
    0x20fa003760002001980400004016001fe043070000002103ff,
    0x20fa009760002041980210144004101fe000070000000107ff,
    0x641f8001062002011990100234005001fe000070000004203ff,
    0x641f8001062002011990100234005001fe000070000010203ff,
    0x1986f8001060006581980000004104041fe00007000000400bff,
    0x1986f8001060006581980000004104041fe00007000001000bff,
    0xf8001060202801d8100280c024001ff830072000600003ff,
    0xf8001060202801d8100280c404001ff830070200480003ff,
    0xf8001060202801d8108280c204001ff830070002400003ff,
    0xf8001060a02801d8100280c004001ff830070800c00003ff,
    0xf8001061202801d8100280c084001ff830070004400003ff,
    0xf80030601020019e0441004016401fe043070000002803ff,
    0xf8005060602801d8100280c004001ff830070000408003ff,
    0xf80090601020419e0251144004501fe000070000000807ff,
    0xf8011068202801d8100280c004001ff830078000400003ff]
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 304
c in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW304C (i : Fin 16) : ℕ :=
  (#[0x10fc1018e0002001980800005004021fe504070030000043ff,
          0x20fa003760002001980400004016001fe043070000002103ff,
          0x20fa009760002041980210144004101fe000070000000107ff,
          0x641f8001062002011990100234005001fe000070000004203ff,
          0x641f8001062002011990100234005001fe000070000010203ff,
          0x1986f8001060006581980000004104041fe00007000000400bff,
          0x1986f8001060006581980000004104041fe00007000001000bff,
          0xf8001060202801d8100280c024001ff830072000600003ff,
          0xf8001060202801d8100280c404001ff830070200480003ff,
          0xf8001060202801d8108280c204001ff830070002400003ff,
          0xf8001060a02801d8100280c004001ff830070800c00003ff,
          0xf8001061202801d8100280c084001ff830070004400003ff,
          0xf80030601020019e0441004016401fe043070000002803ff,
          0xf8005060602801d8100280c004001ff830070000408003ff,
          0xf80090601020419e0251144004501fe000070000000807ff,
          0xf8011068202801d8100280c004001ff830078000400003ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 304
code in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW304Code (i : Fin 16) : ℕ :=
  (#[146, 191, 6, 222, 224, 42, 44, 590, 530, 623, 621, 624, 281, 410, 9, 629] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4930Genus1ColumnBasis2MergedW304L (i : Fin 16) : Fin 30 :=
  ⟨(candidate27Grouped4930Genus1ColumnBasis2MergedW304Code i / 30) % 30,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4930Genus1ColumnBasis2MergedW304R (i : Fin 16) : Fin 30 :=
  ⟨candidate27Grouped4930Genus1ColumnBasis2MergedW304Code i % 30,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW304Common :
    candidate27Grouped4930Genus1ColumnBasis2MergedW304.all
        (fun c ↦
          (candidate27Grouped4930Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped4930Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW304Enough :
    candidate27Grouped4930Genus1ColumnBasis2MergedW304.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4930Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4930Genus1ColumnBasis2MergedW304
    candidate27Grouped4930Genus1ColumnBasis2Cols
    candidate27Grouped4930Genus1ColumnBasis2MergedW304C
    candidate27Grouped4930Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped4930Genus1ColumnBasis2Coords
    candidate27Grouped4930Genus1ColumnBasis2MergedW304L
    candidate27Grouped4930Genus1ColumnBasis2MergedW304R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 320
in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW320 : List ℕ :=
  [0xf802307000202d980400004816001fe043070040002003ff,
    0xf802907000206d980210144804101fe000070040000007ff,
    0xf8081060222801d8100280c004001ff830070001400003ff,
    0xf8401060282801d8100280c004001ff830070000400023ff,
    0xf880106000300198400c084024089fe008172180200003ff,
    0xf880106000300198400c084404089fe008170380080003ff,
    0xf880106000300198408c084204089fe008170182000003ff,
    0xf880106080300198400c084004089fe008170980800003ff,
    0xf880106100300198400c084084089fe008170184000003ff,
    0xf880506040300198400c084004089fe008170180008003ff,
    0xf881106800300198400c084004089fe008178180000003ff,
    0xf888106002300198400c084004089fe008170181000003ff,
    0xf8c0106008300198400c084004089fe008170180000023ff,
    0xf920106004a001982020006004811fe2804f0000020013ff,
    0xfc201860042001980820005004031fe504070030000013ff,
    0x8f8001064002203b88000404044207fe000a70008000083ff]
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 320
c in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW320C (i : Fin 16) : ℕ :=
  (#[0xf802307000202d980400004816001fe043070040002003ff,
          0xf802907000206d980210144804101fe000070040000007ff,
          0xf8081060222801d8100280c004001ff830070001400003ff,
          0xf8401060282801d8100280c004001ff830070000400023ff,
          0xf880106000300198400c084024089fe008172180200003ff,
          0xf880106000300198400c084404089fe008170380080003ff,
          0xf880106000300198408c084204089fe008170182000003ff,
          0xf880106080300198400c084004089fe008170980800003ff,
          0xf880106100300198400c084084089fe008170184000003ff,
          0xf880506040300198400c084004089fe008170180008003ff,
          0xf881106800300198400c084004089fe008178180000003ff,
          0xf888106002300198400c084004089fe008170181000003ff,
          0xf8c0106008300198400c084004089fe008170180000023ff,
          0xf920106004a001982020006004811fe2804f0000020013ff,
          0xfc201860042001980820005004031fe504070030000013ff,
          0x8f8001064002203b88000404044207fe000a70008000083ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 320
code in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW320Code (i : Fin 16) : ℕ :=
  (#[357, 27, 622, 110, 598, 538, 718, 658, 748, 418, 869, 688, 118, 75, 86, 175] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4930Genus1ColumnBasis2MergedW320L (i : Fin 16) : Fin 30 :=
  ⟨(candidate27Grouped4930Genus1ColumnBasis2MergedW320Code i / 30) % 30,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4930Genus1ColumnBasis2MergedW320R (i : Fin 16) : Fin 30 :=
  ⟨candidate27Grouped4930Genus1ColumnBasis2MergedW320Code i % 30,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW320Common :
    candidate27Grouped4930Genus1ColumnBasis2MergedW320.all
        (fun c ↦
          (candidate27Grouped4930Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped4930Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW320Enough :
    candidate27Grouped4930Genus1ColumnBasis2MergedW320.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4930Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4930Genus1ColumnBasis2MergedW320
    candidate27Grouped4930Genus1ColumnBasis2Cols
    candidate27Grouped4930Genus1ColumnBasis2MergedW320C
    candidate27Grouped4930Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped4930Genus1ColumnBasis2Coords
    candidate27Grouped4930Genus1ColumnBasis2MergedW320L
    candidate27Grouped4930Genus1ColumnBasis2MergedW320R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 336
in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW336 : List ℕ :=
  [0x28fa001760002001b88000404004203fe000a70008000103ff,
    0x641f8001062002011990100234005001fe000070400100203ff,
    0x641f8001062002011990100234005001fe000071000040203ff,
    0x641f8001062002011990100234005001fe000074000001203ff,
    0x1986f8001060006581980000004104041fe00007040010000bff,
    0x1986f8001060006581980000004104041fe00007100004000bff,
    0x1986f8001060006581980000004104041fe00007400000100bff,
    0xf800b060002041980610144016101fe043070000002007ff,
    0xf8041060212801d8100280c00c001ff830070000400403ff,
    0xf884106001300198400c08400c089fe008170180000403ff,
    0xf900106400a203982000006044805fe2804f0000020083ff,
    0xfc001864002203980800005044025fe504070030000083ff,
    0x8f8001060102001be8041404004603fe000a70008000803ff,
    0x8f802107000202db88000404804203fe000a70048000003ff,
    0x10f81010e0202801d8100280c004001ff830070000400043ff,
    0x10f89010e000300198400c084004089fe008170180000043ff]
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 336
c in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW336C (i : Fin 16) : ℕ :=
  (#[0x28fa001760002001b88000404004203fe000a70008000103ff,
          0x641f8001062002011990100234005001fe000070400100203ff,
          0x641f8001062002011990100234005001fe000071000040203ff,
          0x641f8001062002011990100234005001fe000074000001203ff,
          0x1986f8001060006581980000004104041fe00007040010000bff,
          0x1986f8001060006581980000004104041fe00007100004000bff,
          0x1986f8001060006581980000004104041fe00007400000100bff,
          0xf800b060002041980610144016101fe043070000002007ff,
          0xf8041060212801d8100280c00c001ff830070000400403ff,
          0xf884106001300198400c08400c089fe008170180000403ff,
          0xf900106400a203982000006044805fe2804f0000020083ff,
          0xfc001864002203980800005044025fe504070030000083ff,
          0x8f8001060102001be8041404004603fe000a70008000803ff,
          0x8f802107000202db88000404804203fe000a70048000003ff,
          0x10f81010e0202801d8100280c004001ff830070000400043ff,
          0x10f89010e000300198400c084004089fe008170180000043ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 336
code in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW336Code (i : Fin 16) : ℕ :=
  (#[205, 228, 226, 220, 48, 46, 40, 11, 260, 268, 165, 176, 295, 777, 140, 148] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4930Genus1ColumnBasis2MergedW336L (i : Fin 16) : Fin 30 :=
  ⟨(candidate27Grouped4930Genus1ColumnBasis2MergedW336Code i / 30) % 30,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4930Genus1ColumnBasis2MergedW336R (i : Fin 16) : Fin 30 :=
  ⟨candidate27Grouped4930Genus1ColumnBasis2MergedW336Code i % 30,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW336Common :
    candidate27Grouped4930Genus1ColumnBasis2MergedW336.all
        (fun c ↦
          (candidate27Grouped4930Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped4930Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW336Enough :
    candidate27Grouped4930Genus1ColumnBasis2MergedW336.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4930Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4930Genus1ColumnBasis2MergedW336
    candidate27Grouped4930Genus1ColumnBasis2Cols
    candidate27Grouped4930Genus1ColumnBasis2MergedW336C
    candidate27Grouped4930Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped4930Genus1ColumnBasis2Coords
    candidate27Grouped4930Genus1ColumnBasis2MergedW336L
    candidate27Grouped4930Genus1ColumnBasis2MergedW336R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 352
in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW352 : List ℕ :=
  [0x20fb00176000a001982000006004801fe2804f0000020103ff,
    0x20fe001f60002001980800005004021fe504070030000103ff,
    0x641f8001062002011990100234025001fe000072000200203ff,
    0x641f8001062002011990100234405001fe000070200080203ff,
    0x641f8001062002011990180234205001fe000070002000203ff,
    0x641f8001062802011990100234005001fe000070800800203ff,
    0x641f8001063002011990100234085001fe000070004000203ff,
    0x641f8005062402011990100234005001fe000070000008203ff,
    0x641f801106a002011990100234005001fe000078000000203ff,
    0x641f8081062022011990100234005001fe000070001000203ff,
    0x641f8401062082011990100234005001fe000070000000223ff,
    0x1986f8001060006581980000004124041fe00007200020000bff,
    0x1986f8001060006581980000004504041fe00007020008000bff,
    0x1986f8001060006581980080004304041fe00007000200000bff,
    0x1986f8001060806581980000004104041fe00007080080000bff,
    0x1986f8001061006581980000004184041fe00007000400000bff]
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 352
c in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW352C (i : Fin 16) : ℕ :=
  (#[0x20fb00176000a001982000006004801fe2804f0000020103ff,
          0x20fe001f60002001980800005004021fe504070030000103ff,
          0x641f8001062002011990100234025001fe000072000200203ff,
          0x641f8001062002011990100234405001fe000070200080203ff,
          0x641f8001062002011990180234205001fe000070002000203ff,
          0x641f8001062802011990100234005001fe000070800800203ff,
          0x641f8001063002011990100234085001fe000070004000203ff,
          0x641f8005062402011990100234005001fe000070000008203ff,
          0x641f801106a002011990100234005001fe000078000000203ff,
          0x641f8081062022011990100234005001fe000070001000203ff,
          0x641f8401062082011990100234005001fe000070000000223ff,
          0x1986f8001060006581980000004124041fe00007200020000bff,
          0x1986f8001060006581980000004504041fe00007020008000bff,
          0x1986f8001060006581980080004304041fe00007000200000bff,
          0x1986f8001060806581980000004104041fe00007080080000bff,
          0x1986f8001061006581980000004184041fe00007000400000bff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 352
code in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW352Code (i : Fin 16) : ℕ :=
  (#[195, 206, 229, 227, 233, 231, 234, 223, 239, 232, 97, 49, 47, 53, 51, 54] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4930Genus1ColumnBasis2MergedW352L (i : Fin 16) : Fin 30 :=
  ⟨(candidate27Grouped4930Genus1ColumnBasis2MergedW352Code i / 30) % 30,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4930Genus1ColumnBasis2MergedW352R (i : Fin 16) : Fin 30 :=
  ⟨candidate27Grouped4930Genus1ColumnBasis2MergedW352Code i % 30,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW352Common :
    candidate27Grouped4930Genus1ColumnBasis2MergedW352.all
        (fun c ↦
          (candidate27Grouped4930Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped4930Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW352Enough :
    candidate27Grouped4930Genus1ColumnBasis2MergedW352.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4930Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4930Genus1ColumnBasis2MergedW352
    candidate27Grouped4930Genus1ColumnBasis2Cols
    candidate27Grouped4930Genus1ColumnBasis2MergedW352C
    candidate27Grouped4930Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped4930Genus1ColumnBasis2Coords
    candidate27Grouped4930Genus1ColumnBasis2MergedW352L
    candidate27Grouped4930Genus1ColumnBasis2MergedW352R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 368
in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW368 : List ℕ :=
  [0x1986f8005060406581980000004104041fe00007000000800bff,
    0x1986f8011068006581980000004104041fe00007800000000bff,
    0x1986f8081060026581980000004104041fe00007000100000bff,
    0x1986f8401060086581980000004104041fe00007000000002bff,
    0xf8201060242801d8102280c004011ff830070000400013ff,
    0xf8a0106004300198402c084004099fe008170180000013ff,
    0xf900106010a0019e2041006004c01fe2804f0000020803ff,
    0xf902107000a02d982000006804801fe2804f0040020003ff,
    0xfc0018601020019e0841005004421fe504070030000803ff,
    0xfc02187000202d980800005804021fe504070070000003ff,
    0x8f8003060002001b88400404016203fe043a70008002003ff,
    0x8f8009060002041b88210544004303fe000a70008000007ff,
    0x641f804106201201199010023400d001fe000070000000603ff,
    0x651f81010e2002011990100234005001fe000070000000243ff,
    0x1986f804106001658198000000410c041fe00007000000040bff,
    0x1996f81010e0006581980000004104041fe00007000000004bff]
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 368
c in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW368C (i : Fin 16) : ℕ :=
  (#[0x1986f8005060406581980000004104041fe00007000000800bff,
          0x1986f8011068006581980000004104041fe00007800000000bff,
          0x1986f8081060026581980000004104041fe00007000100000bff,
          0x1986f8401060086581980000004104041fe00007000000002bff,
          0xf8201060242801d8102280c004011ff830070000400013ff,
          0xf8a0106004300198402c084004099fe008170180000013ff,
          0xf900106010a0019e2041006004c01fe2804f0000020803ff,
          0xf902107000a02d982000006804801fe2804f0040020003ff,
          0xfc0018601020019e0841005004421fe504070030000803ff,
          0xfc02187000202d980800005804021fe504070070000003ff,
          0x8f8003060002001b88400404016203fe043a70008002003ff,
          0x8f8009060002041b88210544004303fe000a70008000007ff,
          0x641f804106201201199010023400d001fe000070000000603ff,
          0x651f81010e2002011990100234005001fe000070000000243ff,
          0x1986f804106001658198000000410c041fe00007000000040bff,
          0x1996f81010e0006581980000004104041fe00007000000004bff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 368
code in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW368Code (i : Fin 16) : ℕ :=
  (#[43, 59, 52, 33, 80, 88, 285, 477, 296, 807, 355, 25, 218, 127, 38, 34] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4930Genus1ColumnBasis2MergedW368L (i : Fin 16) : Fin 30 :=
  ⟨(candidate27Grouped4930Genus1ColumnBasis2MergedW368Code i / 30) % 30,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4930Genus1ColumnBasis2MergedW368R (i : Fin 16) : Fin 30 :=
  ⟨candidate27Grouped4930Genus1ColumnBasis2MergedW368Code i % 30,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW368Common :
    candidate27Grouped4930Genus1ColumnBasis2MergedW368.all
        (fun c ↦
          (candidate27Grouped4930Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped4930Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW368Enough :
    candidate27Grouped4930Genus1ColumnBasis2MergedW368.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4930Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4930Genus1ColumnBasis2MergedW368
    candidate27Grouped4930Genus1ColumnBasis2Cols
    candidate27Grouped4930Genus1ColumnBasis2MergedW368C
    candidate27Grouped4930Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped4930Genus1ColumnBasis2Coords
    candidate27Grouped4930Genus1ColumnBasis2MergedW368L
    candidate27Grouped4930Genus1ColumnBasis2MergedW368R (by decide +kernel)

end Freely290
