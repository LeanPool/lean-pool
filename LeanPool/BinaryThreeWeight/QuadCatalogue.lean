/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import LeanPool.BinaryThreeWeight.QuadPart0
public import LeanPool.BinaryThreeWeight.QuadPart1
public import LeanPool.BinaryThreeWeight.QuadPart2
public import LeanPool.BinaryThreeWeight.QuadPart3
public import LeanPool.BinaryThreeWeight.QuadPart4
public import LeanPool.BinaryThreeWeight.QuadPart5
public import LeanPool.BinaryThreeWeight.QuadPart6
public import LeanPool.BinaryThreeWeight.QuadPart7

/-! Replay the exact four-point catalogue inside the kernel. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint.Anchor

/-- The concatenated lists of four-point origin sets, grouped by first positive value. -/
def catalogue : List (List ℕ) :=
  anchorList1 ++
  anchorList2 ++
  anchorList3 ++
  anchorList4 ++
  anchorList5 ++
  anchorList6 ++
  anchorList7 ++
  anchorList8 ++
  anchorList9 ++
  anchorList10 ++
  anchorList11 ++
  anchorList12 ++
  anchorList13 ++
  anchorList14 ++
  anchorList15 ++
  anchorList16 ++
  anchorList17 ++
  anchorList18 ++
  anchorList19 ++
  anchorList20 ++
  anchorList21 ++
  anchorList22 ++
  anchorList23 ++
  anchorList24 ++
  anchorList25 ++
  anchorList26 ++
  anchorList27 ++
  anchorList28 ++
  anchorList29 ++
  anchorList30 ++
  anchorList31 ++
  anchorList32 ++
  anchorList33 ++
  anchorList34 ++
  anchorList35 ++
  anchorList36 ++
  anchorList37 ++
  anchorList38 ++
  anchorList39 ++
  anchorList40 ++
  anchorList41 ++
  anchorList42 ++
  anchorList43 ++
  anchorList44 ++
  anchorList45 ++
  anchorList46 ++
  anchorList47 ++
  anchorList48 ++
  anchorList49 ++
  anchorList50 ++
  anchorList51 ++
  anchorList52 ++
  anchorList53 ++
  anchorList54 ++
  anchorList55 ++
  anchorList56 ++
  anchorList57 ++
  anchorList58 ++
  anchorList59 ++
  anchorList60 ++
  anchorList61 ++
  anchorList62 ++
  anchorList63

theorem catalogue_exact : anchors = catalogue := by
  rw [anchors,show List.range' 1 63 = [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,
      23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,
      53,54,55,56,57,58,59,60,61,62,63] by decide +kernel]
  simp only [catalogue,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,
      at_1_exact,at_2_exact,
      at_3_exact,at_4_exact,at_5_exact,at_6_exact,at_7_exact,at_8_exact,at_9_exact,at_10_exact,
      at_11_exact,at_12_exact,at_13_exact,at_14_exact,at_15_exact,at_16_exact,at_17_exact,
      at_18_exact,at_19_exact,at_20_exact,at_21_exact,at_22_exact,at_23_exact,at_24_exact,
      at_25_exact,at_26_exact,at_27_exact,at_28_exact,at_29_exact,at_30_exact,at_31_exact,
      at_32_exact,at_33_exact,at_34_exact,at_35_exact,at_36_exact,at_37_exact,at_38_exact,
      at_39_exact,at_40_exact,at_41_exact,at_42_exact,at_43_exact,at_44_exact,at_45_exact,
      at_46_exact,at_47_exact,at_48_exact,at_49_exact,at_50_exact,at_51_exact,at_52_exact,
      at_53_exact,at_54_exact,at_55_exact,at_56_exact,at_57_exact,at_58_exact,at_59_exact,
      at_60_exact,at_61_exact,at_62_exact,at_63_exact]

theorem catalogue_length : catalogue.length = 131 := by decide +kernel

theorem catalogue_covers {P : Prefix} (c : Candidate 1 P)
    (mn : ∀ (g : Sym) (a : Point), a ∈ P 0 → score P ≤ score (g.act a P)) :
    ∃ L ∈ catalogue, (P 0).image value = L.toFinset := by
  rw [← catalogue_exact]
  exact four_point_coverage c mn

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Anchor
