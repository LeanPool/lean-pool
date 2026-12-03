/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27Grouped4930Genus1ColumnBasis2

/-! # Candidate 27 grouped 4930 genus 1 column basis 2 merged windows 000

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 0 in
the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW0 : List ℕ :=
  [0xf8001060002001980000004004001fe000070000014003ff,
    0xf8001060002001980000004004001fe000070400104003ff,
    0xf8001060002001980000004004001fe000070400110003ff,
    0xf8001060002001980000004004001fe000071000044003ff,
    0xf8001060002001980000004004001fe000071000050003ff,
    0xf8001060002001980000004004001fe000074000005003ff,
    0xf8001060002001980000004004001fe000074000011003ff,
    0xf8001060002001980000004004001fe000071400140003ff,
    0xf8001060002001980000004004001fe000074400101003ff,
    0xf8001060002001980000004004001fe000075000041003ff,
    0xf8001060002001980000004024001fe000072000204003ff,
    0xf8001060002001980000004024001fe000072000210003ff,
    0xf8001060002001980000004404001fe000070200084003ff,
    0xf8001060002001980000004404001fe000070200090003ff,
    0xf8001060002001980080004204001fe000070002004003ff,
    0xf8001060002001980080004204001fe000070002010003ff]
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 0 c
in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW0C (i : Fin 16) : ℕ :=
  (#[0xf8001060002001980000004004001fe000070000014003ff,
          0xf8001060002001980000004004001fe000070400104003ff,
          0xf8001060002001980000004004001fe000070400110003ff,
          0xf8001060002001980000004004001fe000071000044003ff,
          0xf8001060002001980000004004001fe000071000050003ff,
          0xf8001060002001980000004004001fe000074000005003ff,
          0xf8001060002001980000004004001fe000074000011003ff,
          0xf8001060002001980000004004001fe000071400140003ff,
          0xf8001060002001980000004004001fe000074400101003ff,
          0xf8001060002001980000004004001fe000075000041003ff,
          0xf8001060002001980000004024001fe000072000204003ff,
          0xf8001060002001980000004024001fe000072000210003ff,
          0xf8001060002001980000004404001fe000070200084003ff,
          0xf8001060002001980000004404001fe000070200090003ff,
          0xf8001060002001980080004204001fe000070002004003ff,
          0xf8001060002001980080004204001fe000070002010003ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 0
code in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW0Code (i : Fin 16) : ℕ :=
  (#[374, 378, 438, 376, 436, 312, 314, 498, 318, 316, 379, 439, 377, 437, 383, 443] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4930Genus1ColumnBasis2MergedW0L (i : Fin 16) : Fin 30 :=
  ⟨(candidate27Grouped4930Genus1ColumnBasis2MergedW0Code i / 30) % 30,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4930Genus1ColumnBasis2MergedW0R (i : Fin 16) : Fin 30 :=
  ⟨candidate27Grouped4930Genus1ColumnBasis2MergedW0Code i % 30, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW0Common :
    candidate27Grouped4930Genus1ColumnBasis2MergedW0.all
        (fun c ↦
          (candidate27Grouped4930Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped4930Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW0Enough :
    candidate27Grouped4930Genus1ColumnBasis2MergedW0.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4930Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4930Genus1ColumnBasis2MergedW0
    candidate27Grouped4930Genus1ColumnBasis2Cols
    candidate27Grouped4930Genus1ColumnBasis2MergedW0C
    candidate27Grouped4930Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped4930Genus1ColumnBasis2Coords
    candidate27Grouped4930Genus1ColumnBasis2MergedW0L
    candidate27Grouped4930Genus1ColumnBasis2MergedW0R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 16
in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW16 : List ℕ :=
  [0xf8001060802001980000004004001fe000070800804003ff,
    0xf8001060802001980000004004001fe000070800810003ff,
    0xf8001061002001980000004084001fe000070004004003ff,
    0xf8001061002001980000004084001fe000070004010003ff,
    0xf8005060402001980000004004001fe00007000000c003ff,
    0xf8005060402001980000004004001fe000070000018003ff,
    0xf8011068002001980000004004001fe000078000004003ff,
    0xf8011068002001980000004004001fe000078000010003ff,
    0xf8081060022001980000004004001fe000070001004003ff,
    0xf8081060022001980000004004001fe000070001010003ff,
    0xf8401060082001980000004004001fe000070000004023ff,
    0xf8401060082001980000004004001fe000070000010023ff,
    0xf8001060002001980000004024001fe000072400300003ff,
    0xf8001060002001980000004024001fe000073000240003ff,
    0xf8001060002001980000004024001fe000076000201003ff,
    0xf8001060002001980000004404001fe000070600180003ff]
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 16 c
in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW16C (i : Fin 16) : ℕ :=
  (#[0xf8001060802001980000004004001fe000070800804003ff,
          0xf8001060802001980000004004001fe000070800810003ff,
          0xf8001061002001980000004084001fe000070004004003ff,
          0xf8001061002001980000004084001fe000070004010003ff,
          0xf8005060402001980000004004001fe00007000000c003ff,
          0xf8005060402001980000004004001fe000070000018003ff,
          0xf8011068002001980000004004001fe000078000004003ff,
          0xf8011068002001980000004004001fe000078000010003ff,
          0xf8081060022001980000004004001fe000070001004003ff,
          0xf8081060022001980000004004001fe000070001010003ff,
          0xf8401060082001980000004004001fe000070000004023ff,
          0xf8401060082001980000004004001fe000070000010023ff,
          0xf8001060002001980000004024001fe000072400300003ff,
          0xf8001060002001980000004024001fe000073000240003ff,
          0xf8001060002001980000004024001fe000076000201003ff,
          0xf8001060002001980000004404001fe000070600180003ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 16
code in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW16Code (i : Fin 16) : ℕ :=
  (#[381, 441, 384, 444, 373, 404, 389, 449, 382, 442, 102, 104, 559, 499, 319, 528] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4930Genus1ColumnBasis2MergedW16L (i : Fin 16) : Fin 30 :=
  ⟨(candidate27Grouped4930Genus1ColumnBasis2MergedW16Code i / 30) % 30,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4930Genus1ColumnBasis2MergedW16R (i : Fin 16) : Fin 30 :=
  ⟨candidate27Grouped4930Genus1ColumnBasis2MergedW16Code i % 30, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW16Common :
    candidate27Grouped4930Genus1ColumnBasis2MergedW16.all
        (fun c ↦
          (candidate27Grouped4930Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped4930Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW16Enough :
    candidate27Grouped4930Genus1ColumnBasis2MergedW16.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4930Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4930Genus1ColumnBasis2MergedW16
    candidate27Grouped4930Genus1ColumnBasis2Cols
    candidate27Grouped4930Genus1ColumnBasis2MergedW16C
    candidate27Grouped4930Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped4930Genus1ColumnBasis2Coords
    candidate27Grouped4930Genus1ColumnBasis2MergedW16L
    candidate27Grouped4930Genus1ColumnBasis2MergedW16R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 32
in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW32 : List ℕ :=
  [0xf8001060002001980000004404001fe0000712000c0003ff,
    0xf8001060002001980000004404001fe000074200081003ff,
    0xf8001060002001980080004204001fe000070402100003ff,
    0xf8001060002001980080004204001fe000071002040003ff,
    0xf8001060002001980080004204001fe000074002001003ff,
    0xf8001060802001980000004004001fe000070c00900003ff,
    0xf8001060802001980000004004001fe000071800840003ff,
    0xf8001060802001980000004004001fe000074800801003ff,
    0xf8001061002001980000004084001fe000070404100003ff,
    0xf8001061002001980000004084001fe000071004040003ff,
    0xf8001061002001980000004084001fe000074004001003ff,
    0xf8005060402001980000004004001fe000070400108003ff,
    0xf8005060402001980000004004001fe000071000048003ff,
    0xf8005060402001980000004004001fe000074000009003ff,
    0xf8011068002001980000004004001fe000078400100003ff,
    0xf8011068002001980000004004001fe000079000040003ff]
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 32 c
in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW32C (i : Fin 16) : ℕ :=
  (#[0xf8001060002001980000004404001fe0000712000c0003ff,
          0xf8001060002001980000004404001fe000074200081003ff,
          0xf8001060002001980080004204001fe000070402100003ff,
          0xf8001060002001980080004204001fe000071002040003ff,
          0xf8001060002001980080004204001fe000074002001003ff,
          0xf8001060802001980000004004001fe000070c00900003ff,
          0xf8001060802001980000004004001fe000071800840003ff,
          0xf8001060802001980000004004001fe000074800801003ff,
          0xf8001061002001980000004084001fe000070404100003ff,
          0xf8001061002001980000004084001fe000071004040003ff,
          0xf8001061002001980000004084001fe000074004001003ff,
          0xf8005060402001980000004004001fe000070400108003ff,
          0xf8005060402001980000004004001fe000071000048003ff,
          0xf8005060402001980000004004001fe000074000009003ff,
          0xf8011068002001980000004004001fe000078400100003ff,
          0xf8011068002001980000004004001fe000079000040003ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 32
code in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW32Code (i : Fin 16) : ℕ :=
  (#[497, 317, 563, 503, 323, 561, 501, 321, 564, 504, 324, 408, 406, 313, 569, 509] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4930Genus1ColumnBasis2MergedW32L (i : Fin 16) : Fin 30 :=
  ⟨(candidate27Grouped4930Genus1ColumnBasis2MergedW32Code i / 30) % 30,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4930Genus1ColumnBasis2MergedW32R (i : Fin 16) : Fin 30 :=
  ⟨candidate27Grouped4930Genus1ColumnBasis2MergedW32Code i % 30, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW32Common :
    candidate27Grouped4930Genus1ColumnBasis2MergedW32.all
        (fun c ↦
          (candidate27Grouped4930Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped4930Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW32Enough :
    candidate27Grouped4930Genus1ColumnBasis2MergedW32.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4930Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4930Genus1ColumnBasis2MergedW32
    candidate27Grouped4930Genus1ColumnBasis2Cols
    candidate27Grouped4930Genus1ColumnBasis2MergedW32C
    candidate27Grouped4930Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped4930Genus1ColumnBasis2Coords
    candidate27Grouped4930Genus1ColumnBasis2MergedW32L
    candidate27Grouped4930Genus1ColumnBasis2MergedW32R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 48
in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW48 : List ℕ :=
  [0xf8011068002001980000004004001fe00007c000001003ff,
    0xf804106001200198000000400c001fe000070000004403ff,
    0xf804106001200198000000400c001fe000070000010403ff,
    0xf8081060022001980000004004001fe000070401100003ff,
    0xf8081060022001980000004004001fe000071001040003ff,
    0xf8081060022001980000004004001fe000074001001003ff,
    0xf8401060082001980000004004001fe000070400100023ff,
    0xf8401060082001980000004004001fe000071000040023ff,
    0xf8401060082001980000004004001fe000074000001023ff,
    0x10f81010e0002001980000004004001fe000070000004043ff,
    0x10f81010e0002001980000004004001fe000070000010043ff,
    0xf8001060002001980000004424001fe000072200280003ff,
    0xf8001060002001980080004224001fe000072002200003ff,
    0xf8001060002001980080004604001fe000070202080003ff,
    0xf8001060802001980000004024001fe000072800a00003ff,
    0xf8001060802001980000004404001fe000070a00880003ff]
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 48 c
in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW48C (i : Fin 16) : ℕ :=
  (#[0xf8011068002001980000004004001fe00007c000001003ff,
          0xf804106001200198000000400c001fe000070000004403ff,
          0xf804106001200198000000400c001fe000070000010403ff,
          0xf8081060022001980000004004001fe000070401100003ff,
          0xf8081060022001980000004004001fe000071001040003ff,
          0xf8081060022001980000004004001fe000074001001003ff,
          0xf8401060082001980000004004001fe000070400100023ff,
          0xf8401060082001980000004004001fe000071000040023ff,
          0xf8401060082001980000004004001fe000074000001023ff,
          0x10f81010e0002001980000004004001fe000070000004043ff,
          0x10f81010e0002001980000004004001fe000070000010043ff,
          0xf8001060002001980000004424001fe000072200280003ff,
          0xf8001060002001980080004224001fe000072002200003ff,
          0xf8001060002001980080004604001fe000070202080003ff,
          0xf8001060802001980000004024001fe000072800a00003ff,
          0xf8001060802001980000004404001fe000070a00880003ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 48
code in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW48Code (i : Fin 16) : ℕ :=
  (#[329, 252, 254, 562, 502, 322, 108, 106, 100, 132, 134, 529, 593, 533, 591, 531] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4930Genus1ColumnBasis2MergedW48L (i : Fin 16) : Fin 30 :=
  ⟨(candidate27Grouped4930Genus1ColumnBasis2MergedW48Code i / 30) % 30,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4930Genus1ColumnBasis2MergedW48R (i : Fin 16) : Fin 30 :=
  ⟨candidate27Grouped4930Genus1ColumnBasis2MergedW48Code i % 30, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW48Common :
    candidate27Grouped4930Genus1ColumnBasis2MergedW48.all
        (fun c ↦
          (candidate27Grouped4930Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped4930Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW48Enough :
    candidate27Grouped4930Genus1ColumnBasis2MergedW48.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4930Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4930Genus1ColumnBasis2MergedW48
    candidate27Grouped4930Genus1ColumnBasis2Cols
    candidate27Grouped4930Genus1ColumnBasis2MergedW48C
    candidate27Grouped4930Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped4930Genus1ColumnBasis2Coords
    candidate27Grouped4930Genus1ColumnBasis2MergedW48L
    candidate27Grouped4930Genus1ColumnBasis2MergedW48R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 64
in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW64 : List ℕ :=
  [0xf8001060802001980080004204001fe000070802800003ff,
    0xf80010610020019800000040a4001fe000072004200003ff,
    0xf8001061002001980000004484001fe000070204080003ff,
    0xf8001061002001980080004284001fe000070006000003ff,
    0xf8001061802001980000004084001fe000070804800003ff,
    0xf8005060402001980000004024001fe000072000208003ff,
    0xf8005060402001980000004404001fe000070200088003ff,
    0xf8005060402001980080004204001fe000070002008003ff,
    0xf8005060c02001980000004004001fe000070800808003ff,
    0xf8005061402001980000004084001fe000070004008003ff,
    0xf8011068002001980000004024001fe00007a000200003ff,
    0xf8011068002001980000004404001fe000078200080003ff,
    0xf8011068002001980080004204001fe000078002000003ff,
    0xf8011068802001980000004004001fe000078800800003ff,
    0xf8011069002001980000004084001fe000078004000003ff,
    0xf8015068402001980000004004001fe000078000008003ff]
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 64 c
in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW64C (i : Fin 16) : ℕ :=
  (#[0xf8001060802001980080004204001fe000070802800003ff,
          0xf80010610020019800000040a4001fe000072004200003ff,
          0xf8001061002001980000004484001fe000070204080003ff,
          0xf8001061002001980080004284001fe000070006000003ff,
          0xf8001061802001980000004084001fe000070804800003ff,
          0xf8005060402001980000004024001fe000072000208003ff,
          0xf8005060402001980000004404001fe000070200088003ff,
          0xf8005060402001980080004204001fe000070002008003ff,
          0xf8005060c02001980000004004001fe000070800808003ff,
          0xf8005061402001980000004084001fe000070004008003ff,
          0xf8011068002001980000004024001fe00007a000200003ff,
          0xf8011068002001980000004404001fe000078200080003ff,
          0xf8011068002001980080004204001fe000078002000003ff,
          0xf8011068802001980000004004001fe000078800800003ff,
          0xf8011069002001980000004084001fe000078004000003ff,
          0xf8015068402001980000004004001fe000078000008003ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 64
code in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW64Code (i : Fin 16) : ℕ :=
  (#[653, 594, 534, 714, 654, 409, 407, 413, 411, 414, 599, 539, 719, 659, 749, 419] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4930Genus1ColumnBasis2MergedW64L (i : Fin 16) : Fin 30 :=
  ⟨(candidate27Grouped4930Genus1ColumnBasis2MergedW64Code i / 30) % 30,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4930Genus1ColumnBasis2MergedW64R (i : Fin 16) : Fin 30 :=
  ⟨candidate27Grouped4930Genus1ColumnBasis2MergedW64Code i % 30, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW64Common :
    candidate27Grouped4930Genus1ColumnBasis2MergedW64.all
        (fun c ↦
          (candidate27Grouped4930Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped4930Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW64Enough :
    candidate27Grouped4930Genus1ColumnBasis2MergedW64.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4930Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4930Genus1ColumnBasis2MergedW64
    candidate27Grouped4930Genus1ColumnBasis2Cols
    candidate27Grouped4930Genus1ColumnBasis2MergedW64C
    candidate27Grouped4930Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped4930Genus1ColumnBasis2Coords
    candidate27Grouped4930Genus1ColumnBasis2MergedW64L
    candidate27Grouped4930Genus1ColumnBasis2MergedW64R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 80
in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW80 : List ℕ :=
  [0xf804106001200198000000400c001fe000070400100403ff,
    0xf804106001200198000000400c001fe000071000040403ff,
    0xf804106001200198000000400c001fe000074000001403ff,
    0xf8081060022001980000004024001fe000072001200003ff,
    0xf8081060022001980000004404001fe000070201080003ff,
    0xf8081060022001980080004204001fe000070003000003ff,
    0xf8081060822001980000004004001fe000070801800003ff,
    0xf8081061022001980000004084001fe000070005000003ff,
    0xf8085060422001980000004004001fe000070001008003ff,
    0xf8091068022001980000004004001fe000078001000003ff,
    0xf8201060042001980020004004011fe000070000004013ff,
    0xf8201060042001980020004004011fe000070000010013ff,
    0xf8401060082001980000004024001fe000072000200023ff,
    0xf8401060082001980000004404001fe000070200080023ff,
    0xf8401060082001980080004204001fe000070002000023ff,
    0xf8401060882001980000004004001fe000070800800023ff]
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 80 c
in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW80C (i : Fin 16) : ℕ :=
  (#[0xf804106001200198000000400c001fe000070400100403ff,
          0xf804106001200198000000400c001fe000071000040403ff,
          0xf804106001200198000000400c001fe000074000001403ff,
          0xf8081060022001980000004024001fe000072001200003ff,
          0xf8081060022001980000004404001fe000070201080003ff,
          0xf8081060022001980080004204001fe000070003000003ff,
          0xf8081060822001980000004004001fe000070801800003ff,
          0xf8081061022001980000004084001fe000070005000003ff,
          0xf8085060422001980000004004001fe000070001008003ff,
          0xf8091068022001980000004004001fe000078001000003ff,
          0xf8201060042001980020004004011fe000070000004013ff,
          0xf8201060042001980020004004011fe000070000010013ff,
          0xf8401060082001980000004024001fe000072000200023ff,
          0xf8401060082001980000004404001fe000070200080023ff,
          0xf8401060082001980080004204001fe000070002000023ff,
          0xf8401060882001980000004004001fe000070800800023ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 80
code in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW80Code (i : Fin 16) : ℕ :=
  (#[258, 256, 250, 592, 532, 683, 652, 684, 412, 689, 72, 74, 109, 107, 113, 111] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4930Genus1ColumnBasis2MergedW80L (i : Fin 16) : Fin 30 :=
  ⟨(candidate27Grouped4930Genus1ColumnBasis2MergedW80Code i / 30) % 30,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4930Genus1ColumnBasis2MergedW80R (i : Fin 16) : Fin 30 :=
  ⟨candidate27Grouped4930Genus1ColumnBasis2MergedW80Code i % 30, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW80Common :
    candidate27Grouped4930Genus1ColumnBasis2MergedW80.all
        (fun c ↦
          (candidate27Grouped4930Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped4930Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW80Enough :
    candidate27Grouped4930Genus1ColumnBasis2MergedW80.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4930Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4930Genus1ColumnBasis2MergedW80
    candidate27Grouped4930Genus1ColumnBasis2Cols
    candidate27Grouped4930Genus1ColumnBasis2MergedW80C
    candidate27Grouped4930Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped4930Genus1ColumnBasis2Coords
    candidate27Grouped4930Genus1ColumnBasis2MergedW80L
    candidate27Grouped4930Genus1ColumnBasis2MergedW80R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 96
in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW96 : List ℕ :=
  [0xf8401061082001980000004084001fe000070004000023ff,
    0xf8405060482001980000004004001fe000070000008023ff,
    0xf8411068082001980000004004001fe000078000000023ff,
    0xf84810600a2001980000004004001fe000070001000023ff,
    0x10f81010e0002001980000004004001fe000070400100043ff,
    0x10f81010e0002001980000004004001fe000071000040043ff,
    0x10f81010e0002001980000004004001fe000074000001043ff,
    0xf8001064002203980000004044005fe000070000004083ff,
    0xf8001064002203980000004044005fe000070000010083ff,
    0xf804106001200198000000402c001fe000072000200403ff,
    0xf804106001200198000000440c001fe000070200080403ff,
    0xf804106001200198008000420c001fe000070002000403ff,
    0xf804106081200198000000400c001fe000070800800403ff,
    0xf804106101200198000000408c001fe000070004000403ff,
    0xf804506041200198000000400c001fe000070000008403ff,
    0xf805106801200198000000400c001fe000078000000403ff]
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 96 c
in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW96C (i : Fin 16) : ℕ :=
  (#[0xf8401061082001980000004084001fe000070004000023ff,
          0xf8405060482001980000004004001fe000070000008023ff,
          0xf8411068082001980000004004001fe000078000000023ff,
          0xf84810600a2001980000004004001fe000070001000023ff,
          0x10f81010e0002001980000004004001fe000070400100043ff,
          0x10f81010e0002001980000004004001fe000071000040043ff,
          0x10f81010e0002001980000004004001fe000074000001043ff,
          0xf8001064002203980000004044005fe000070000004083ff,
          0xf8001064002203980000004044005fe000070000010083ff,
          0xf804106001200198000000402c001fe000072000200403ff,
          0xf804106001200198000000440c001fe000070200080403ff,
          0xf804106001200198008000420c001fe000070002000403ff,
          0xf804106081200198000000400c001fe000070800800403ff,
          0xf804106101200198000000408c001fe000070004000403ff,
          0xf804506041200198000000400c001fe000070000008403ff,
          0xf805106801200198000000400c001fe000078000000403ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 96
code in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW96Code (i : Fin 16) : ℕ :=
  (#[114, 103, 119, 112, 138, 136, 130, 162, 164, 259, 257, 263, 261, 264, 253, 269] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4930Genus1ColumnBasis2MergedW96L (i : Fin 16) : Fin 30 :=
  ⟨(candidate27Grouped4930Genus1ColumnBasis2MergedW96Code i / 30) % 30,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4930Genus1ColumnBasis2MergedW96R (i : Fin 16) : Fin 30 :=
  ⟨candidate27Grouped4930Genus1ColumnBasis2MergedW96Code i % 30, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW96Common :
    candidate27Grouped4930Genus1ColumnBasis2MergedW96.all
        (fun c ↦
          (candidate27Grouped4930Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped4930Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW96Enough :
    candidate27Grouped4930Genus1ColumnBasis2MergedW96.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4930Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4930Genus1ColumnBasis2MergedW96
    candidate27Grouped4930Genus1ColumnBasis2Cols
    candidate27Grouped4930Genus1ColumnBasis2MergedW96C
    candidate27Grouped4930Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped4930Genus1ColumnBasis2Coords
    candidate27Grouped4930Genus1ColumnBasis2MergedW96L
    candidate27Grouped4930Genus1ColumnBasis2MergedW96R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 112
in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW112 : List ℕ :=
  [0xf80c106003200198000000400c001fe000070001000403ff,
    0xf8201060042001980020004004011fe000070400100013ff,
    0xf8201060042001980020004004011fe000071000040013ff,
    0xf8201060042001980020004004011fe000074000001013ff,
    0xf844106009200198000000400c001fe000070000000423ff,
    0x10f81010e0002001980000004024001fe000072000200043ff,
    0x10f81010e0002001980000004404001fe000070200080043ff,
    0x10f81010e0002001980080004204001fe000070002000043ff,
    0x10f81010e0802001980000004004001fe000070800800043ff,
    0x10f81010e1002001980000004084001fe000070004000043ff,
    0x10f81050e0402001980000004004001fe000070000008043ff,
    0x10f81110e8002001980000004004001fe000078000000043ff,
    0x10f81810e0022001980000004004001fe000070001000043ff,
    0x10f85010e0082001980000004004001fe000070000000063ff,
    0x20fa001760002001980000004004001fe000070000004103ff,
    0x20fa001760002001980000004004001fe000070000010103ff]
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 112
c in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW112C (i : Fin 16) : ℕ :=
  (#[0xf80c106003200198000000400c001fe000070001000403ff,
          0xf8201060042001980020004004011fe000070400100013ff,
          0xf8201060042001980020004004011fe000071000040013ff,
          0xf8201060042001980020004004011fe000074000001013ff,
          0xf844106009200198000000400c001fe000070000000423ff,
          0x10f81010e0002001980000004024001fe000072000200043ff,
          0x10f81010e0002001980000004404001fe000070200080043ff,
          0x10f81010e0002001980080004204001fe000070002000043ff,
          0x10f81010e0802001980000004004001fe000070800800043ff,
          0x10f81010e1002001980000004084001fe000070004000043ff,
          0x10f81050e0402001980000004004001fe000070000008043ff,
          0x10f81110e8002001980000004004001fe000078000000043ff,
          0x10f81810e0022001980000004004001fe000070001000043ff,
          0x10f85010e0082001980000004004001fe000070000000063ff,
          0x20fa001760002001980000004004001fe000070000004103ff,
          0x20fa001760002001980000004004001fe000070000010103ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 112
code in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW112Code (i : Fin 16) : ℕ :=
  (#[262, 78, 76, 70, 98, 139, 137, 143, 141, 144, 133, 149, 142, 94, 192, 194] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4930Genus1ColumnBasis2MergedW112L (i : Fin 16) : Fin 30 :=
  ⟨(candidate27Grouped4930Genus1ColumnBasis2MergedW112Code i / 30) % 30,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4930Genus1ColumnBasis2MergedW112R (i : Fin 16) : Fin 30 :=
  ⟨candidate27Grouped4930Genus1ColumnBasis2MergedW112Code i % 30,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW112Common :
    candidate27Grouped4930Genus1ColumnBasis2MergedW112.all
        (fun c ↦
          (candidate27Grouped4930Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped4930Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW112Enough :
    candidate27Grouped4930Genus1ColumnBasis2MergedW112.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4930Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4930Genus1ColumnBasis2MergedW112
    candidate27Grouped4930Genus1ColumnBasis2Cols
    candidate27Grouped4930Genus1ColumnBasis2MergedW112C
    candidate27Grouped4930Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped4930Genus1ColumnBasis2Coords
    candidate27Grouped4930Genus1ColumnBasis2MergedW112L
    candidate27Grouped4930Genus1ColumnBasis2MergedW112R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 128
in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW128 : List ℕ :=
  [0xf80010601020019e0041004004401fe000070000004803ff,
    0xf80010601020019e0041004004401fe000070000010803ff,
    0xf8001064002203980000004044005fe000070400100083ff,
    0xf8001064002203980000004044005fe000071000040083ff,
    0xf8001064002203980000004044005fe000074000001083ff,
    0xf802107000202d980000004804001fe000070040004003ff,
    0xf802107000202d980000004804001fe000070040010003ff,
    0xf8201060042001980020004024011fe000072000200013ff,
    0xf8201060042001980020004404011fe000070200080013ff,
    0xf82010600420019800a0004204011fe000070002000013ff,
    0xf8201060842001980020004004011fe000070800800013ff,
    0xf8201061042001980020004084011fe000070004000013ff,
    0xf8205060442001980020004004011fe000070000008013ff,
    0xf8211068042001980020004004011fe000078000000013ff,
    0xf8281060062001980020004004011fe000070001000013ff,
    0xf86010600c2001980020004004011fe000070000000033ff]
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 128
c in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW128C (i : Fin 16) : ℕ :=
  (#[0xf80010601020019e0041004004401fe000070000004803ff,
          0xf80010601020019e0041004004401fe000070000010803ff,
          0xf8001064002203980000004044005fe000070400100083ff,
          0xf8001064002203980000004044005fe000071000040083ff,
          0xf8001064002203980000004044005fe000074000001083ff,
          0xf802107000202d980000004804001fe000070040004003ff,
          0xf802107000202d980000004804001fe000070040010003ff,
          0xf8201060042001980020004024011fe000072000200013ff,
          0xf8201060042001980020004404011fe000070200080013ff,
          0xf82010600420019800a0004204011fe000070002000013ff,
          0xf8201060842001980020004004011fe000070800800013ff,
          0xf8201061042001980020004084011fe000070004000013ff,
          0xf8205060442001980020004004011fe000070000008013ff,
          0xf8211068042001980020004004011fe000078000000013ff,
          0xf8281060062001980020004004011fe000070001000013ff,
          0xf86010600c2001980020004004011fe000070000000033ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 128
code in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW128Code (i : Fin 16) : ℕ :=
  (#[282, 284, 168, 166, 160, 387, 447, 79, 77, 83, 81, 84, 73, 89, 82, 63] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4930Genus1ColumnBasis2MergedW128L (i : Fin 16) : Fin 30 :=
  ⟨(candidate27Grouped4930Genus1ColumnBasis2MergedW128Code i / 30) % 30,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4930Genus1ColumnBasis2MergedW128R (i : Fin 16) : Fin 30 :=
  ⟨candidate27Grouped4930Genus1ColumnBasis2MergedW128Code i % 30,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW128Common :
    candidate27Grouped4930Genus1ColumnBasis2MergedW128.all
        (fun c ↦
          (candidate27Grouped4930Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped4930Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW128Enough :
    candidate27Grouped4930Genus1ColumnBasis2MergedW128.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4930Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4930Genus1ColumnBasis2MergedW128
    candidate27Grouped4930Genus1ColumnBasis2Cols
    candidate27Grouped4930Genus1ColumnBasis2MergedW128C
    candidate27Grouped4930Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped4930Genus1ColumnBasis2Coords
    candidate27Grouped4930Genus1ColumnBasis2MergedW128L
    candidate27Grouped4930Genus1ColumnBasis2MergedW128R (by decide +kernel)

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 144
in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW144 : List ℕ :=
  [0x10f81410e001200198000000400c001fe000070000000443ff,
    0x20fa001760002001980000004004001fe000070400100103ff,
    0x20fa001760002001980000004004001fe000071000040103ff,
    0x20fa001760002001980000004004001fe000074000001103ff,
    0xf80010601020019e0041004004401fe000070400100803ff,
    0xf80010601020019e0041004004401fe000071000040803ff,
    0xf80010601020019e0041004004401fe000074000001803ff,
    0xf8001064002203980000004064005fe000072000200083ff,
    0xf8001064002203980000004444005fe000070200080083ff,
    0xf8001064002203980080004244005fe000070002000083ff,
    0xf8001064802203980000004044005fe000070800800083ff,
    0xf80010650022039800000040c4005fe000070004000083ff,
    0xf8003060002001980400004016001fe043070000006003ff,
    0xf8003060002001980400004016001fe043070000012003ff,
    0xf8005064402203980000004044005fe000070000008083ff,
    0xf8009060002041980210144004101fe000070000004007ff]
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 144
c in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW144C (i : Fin 16) : ℕ :=
  (#[0x10f81410e001200198000000400c001fe000070000000443ff,
          0x20fa001760002001980000004004001fe000070400100103ff,
          0x20fa001760002001980000004004001fe000071000040103ff,
          0x20fa001760002001980000004004001fe000074000001103ff,
          0xf80010601020019e0041004004401fe000070400100803ff,
          0xf80010601020019e0041004004401fe000071000040803ff,
          0xf80010601020019e0041004004401fe000074000001803ff,
          0xf8001064002203980000004064005fe000072000200083ff,
          0xf8001064002203980000004444005fe000070200080083ff,
          0xf8001064002203980080004244005fe000070002000083ff,
          0xf8001064802203980000004044005fe000070800800083ff,
          0xf80010650022039800000040c4005fe000070004000083ff,
          0xf8003060002001980400004016001fe043070000006003ff,
          0xf8003060002001980400004016001fe043070000012003ff,
          0xf8005064402203980000004044005fe000070000008083ff,
          0xf8009060002041980210144004101fe000070000004007ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 144
code in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW144Code (i : Fin 16) : ℕ :=
  (#[128, 198, 196, 190, 288, 286, 280, 169, 167, 173, 171, 174, 342, 344, 163, 12] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4930Genus1ColumnBasis2MergedW144L (i : Fin 16) : Fin 30 :=
  ⟨(candidate27Grouped4930Genus1ColumnBasis2MergedW144Code i / 30) % 30,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4930Genus1ColumnBasis2MergedW144R (i : Fin 16) : Fin 30 :=
  ⟨candidate27Grouped4930Genus1ColumnBasis2MergedW144Code i % 30,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW144Common :
    candidate27Grouped4930Genus1ColumnBasis2MergedW144.all
        (fun c ↦
          (candidate27Grouped4930Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped4930Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW144Enough :
    candidate27Grouped4930Genus1ColumnBasis2MergedW144.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4930Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4930Genus1ColumnBasis2MergedW144
    candidate27Grouped4930Genus1ColumnBasis2Cols
    candidate27Grouped4930Genus1ColumnBasis2MergedW144C
    candidate27Grouped4930Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped4930Genus1ColumnBasis2Coords
    candidate27Grouped4930Genus1ColumnBasis2MergedW144L
    candidate27Grouped4930Genus1ColumnBasis2MergedW144R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 160
in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW160 : List ℕ :=
  [0xf8009060002041980210144004101fe000070000010007ff,
    0xf801106c002203980000004044005fe000078000000083ff,
    0xf802107000202d980000004804001fe000070440100003ff,
    0xf802107000202d980000004804001fe000071040040003ff,
    0xf802107000202d980000004804001fe000074040001003ff,
    0xf8081064022203980000004044005fe000070001000083ff,
    0xf824106005200198002000400c011fe000070000000413ff,
    0xf8401064082203980000004044005fe0000700000000a3ff,
    0x10f83010e0042001980020004004011fe000070000000053ff,
    0x20fa001760002001980000004024001fe000072000200103ff,
    0x20fa001760002001980000004404001fe000070200080103ff,
    0x20fa001760002001980080004204001fe000070002000103ff,
    0x20fa001760802001980000004004001fe000070800800103ff,
    0x20fa001761002001980000004084001fe000070004000103ff,
    0x20fa005760402001980000004004001fe000070000008103ff,
    0x20fa011768002001980000004004001fe000078000000103ff]
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 160
c in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW160C (i : Fin 16) : ℕ :=
  (#[0xf8009060002041980210144004101fe000070000010007ff,
          0xf801106c002203980000004044005fe000078000000083ff,
          0xf802107000202d980000004804001fe000070440100003ff,
          0xf802107000202d980000004804001fe000071040040003ff,
          0xf802107000202d980000004804001fe000074040001003ff,
          0xf8081064022203980000004044005fe000070001000083ff,
          0xf824106005200198002000400c011fe000070000000413ff,
          0xf8401064082203980000004044005fe0000700000000a3ff,
          0x10f83010e0042001980020004004011fe000070000000053ff,
          0x20fa001760002001980000004024001fe000072000200103ff,
          0x20fa001760002001980000004404001fe000070200080103ff,
          0x20fa001760002001980080004204001fe000070002000103ff,
          0x20fa001760802001980000004004001fe000070800800103ff,
          0x20fa001761002001980000004084001fe000070004000103ff,
          0x20fa005760402001980000004004001fe000070000008103ff,
          0x20fa011768002001980000004004001fe000078000000103ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 160
code in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW160Code (i : Fin 16) : ℕ :=
  (#[14, 179, 567, 507, 327, 172, 68, 95, 64, 199, 197, 203, 201, 204, 193, 209] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4930Genus1ColumnBasis2MergedW160L (i : Fin 16) : Fin 30 :=
  ⟨(candidate27Grouped4930Genus1ColumnBasis2MergedW160Code i / 30) % 30,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4930Genus1ColumnBasis2MergedW160R (i : Fin 16) : Fin 30 :=
  ⟨candidate27Grouped4930Genus1ColumnBasis2MergedW160Code i % 30,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW160Common :
    candidate27Grouped4930Genus1ColumnBasis2MergedW160.all
        (fun c ↦
          (candidate27Grouped4930Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped4930Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW160Enough :
    candidate27Grouped4930Genus1ColumnBasis2MergedW160.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4930Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4930Genus1ColumnBasis2MergedW160
    candidate27Grouped4930Genus1ColumnBasis2Cols
    candidate27Grouped4930Genus1ColumnBasis2MergedW160C
    candidate27Grouped4930Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped4930Genus1ColumnBasis2Coords
    candidate27Grouped4930Genus1ColumnBasis2MergedW160L
    candidate27Grouped4930Genus1ColumnBasis2MergedW160R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 176
in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW176 : List ℕ :=
  [0x20fa081760022001980000004004001fe000070001000103ff,
    0x20fa401760082001980000004004001fe000070000000123ff,
    0xf80010601020019e0041004024401fe000072000200803ff,
    0xf80010601020019e0041004404401fe000070200080803ff,
    0xf80010601020019e00c1004204401fe000070002000803ff,
    0xf80010609020019e0041004004401fe000070800800803ff,
    0xf80010611020019e0041004084401fe000070004000803ff,
    0xf8003060002001980400004016001fe043070400102003ff,
    0xf8003060002001980400004016001fe043071000042003ff,
    0xf8003060002001980400004016001fe043074000003003ff,
    0xf80050605020019e0041004004401fe000070000008803ff,
    0xf8009060002041980210144004101fe000070400100007ff,
    0xf8009060002041980210144004101fe000071000040007ff,
    0xf8009060002041980210144004101fe000074000001007ff,
    0xf80110681020019e0041004004401fe000078000000803ff,
    0xf802107000202d980000004824001fe000072040200003ff]
/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 176
c in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW176C (i : Fin 16) : ℕ :=
  (#[0x20fa081760022001980000004004001fe000070001000103ff,
          0x20fa401760082001980000004004001fe000070000000123ff,
          0xf80010601020019e0041004024401fe000072000200803ff,
          0xf80010601020019e0041004404401fe000070200080803ff,
          0xf80010601020019e00c1004204401fe000070002000803ff,
          0xf80010609020019e0041004004401fe000070800800803ff,
          0xf80010611020019e0041004084401fe000070004000803ff,
          0xf8003060002001980400004016001fe043070400102003ff,
          0xf8003060002001980400004016001fe043071000042003ff,
          0xf8003060002001980400004016001fe043074000003003ff,
          0xf80050605020019e0041004004401fe000070000008803ff,
          0xf8009060002041980210144004101fe000070400100007ff,
          0xf8009060002041980210144004101fe000071000040007ff,
          0xf8009060002041980210144004101fe000074000001007ff,
          0xf80110681020019e0041004004401fe000078000000803ff,
          0xf802107000202d980000004824001fe000072040200003ff] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 4930 genus 1 column basis 2 merged w 176
code in the genus calculation.
-/
def candidate27Grouped4930Genus1ColumnBasis2MergedW176Code (i : Fin 16) : ℕ :=
  (#[202, 96, 289, 287, 293, 291, 294, 348, 346, 311, 283, 18, 16, 10, 299, 597] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped4930Genus1ColumnBasis2MergedW176L (i : Fin 16) : Fin 30 :=
  ⟨(candidate27Grouped4930Genus1ColumnBasis2MergedW176Code i / 30) % 30,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped4930Genus1ColumnBasis2MergedW176R (i : Fin 16) : Fin 30 :=
  ⟨candidate27Grouped4930Genus1ColumnBasis2MergedW176Code i % 30,
    Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW176Common :
    candidate27Grouped4930Genus1ColumnBasis2MergedW176.all
        (fun c ↦
          (candidate27Grouped4930Genus1ColumnBasis2Base &&& c) ==
            candidate27Grouped4930Genus1ColumnBasis2Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped4930Genus1ColumnBasis2MergedW176Enough :
    candidate27Grouped4930Genus1ColumnBasis2MergedW176.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped4930Genus1ColumnBasis2Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped4930Genus1ColumnBasis2MergedW176
    candidate27Grouped4930Genus1ColumnBasis2Cols
    candidate27Grouped4930Genus1ColumnBasis2MergedW176C
    candidate27Grouped4930Genus1ColumnBasis2V (by decide +kernel)
    candidate27Grouped4930Genus1ColumnBasis2Coords
    candidate27Grouped4930Genus1ColumnBasis2MergedW176L
    candidate27Grouped4930Genus1ColumnBasis2MergedW176R (by decide +kernel)

end Freely290
