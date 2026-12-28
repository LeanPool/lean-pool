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

public import LeanPool.ShortBinaryCodes.Hyper32GraphCount
public import LeanPool.ShortBinaryCodes.Hyper32Defs

/-! A checked pair-sum graph and coordinate profiles for hyperplane 2. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Hyper32.Graph.M510
open Sep32 Sharp32.Orbit32
open Group32 (I)

/-- The ten generating rows used for the coordinate graph. -/
private def generators : Basis := row (axis rows5 first 0) 0
/-- The ten generator entries at each of the 32 labelled coordinates. -/
private def cols : Matrix := ![1,33,163,707,549,805,135,967,1001,777,587,235,653,845,303,687,401,
    209,755,499,533,629,887,343,473,89,955,123,285,445,383,927]
/-- Bit mask recording which ten-bit columns occur in this matrix. -/
private def mask : ℕ :=
  ((0x0000020000000080080000008000000000800000000020000000002000000200 <<< 768) +
   (0x0008000000000008000080000000200000200000000008000000002000200000 <<< 512) +
   (0x0008000002000000200000000002000080000000008000000000800020000000 <<< 256) +
   0x0000080000020000000000080000008008000000020000000000000200000002)
/-- Adjacency masks for the repeated pair-sum graph of this hyperplane. -/
private def adj : Edges := ![3019147968,1945650624,2502782176,1780391120,1488380808,2759447364,
    3307526191,3390628895,1038754866,1054152753,465785230,667132493,718128744,365873556,
    1201681654,2337290489,4188544548,4132711704,2960274013,1890660782,3557720763,3893182839,
    352763683,705265427,1279388999,2357386891,3276958564,3282147224,1079977751,2158959403,
    490422490,775389413]
/-- Graph weights with anchor 2, indexed by the second coordinate. -/
private def slice2 : I → ℕ := ![3288,3400,3671,3181,3287,3682,3633,3499,3373,3240,3460,3571,3343,
    3466,3622,3367,3473,3286,3506,3552,3278,3668,3344,3337,3704,3240,3679,3292,3507,3339,3467,
    3554]

private theorem columns : Packed generators cols := by decide +kernel
private theorem image : ImageTest cols mask := by decide +kernel
private theorem table : GraphTest adj cols mask := by decide +kernel
private theorem represents : Models (rowSpace generators) adj := models columns image table

/-- Graph weights in which the anchor and the second coordinate coincide. -/
private def diag : I → ℕ := ![3465,3465,3671,3671,3671,3671,3691,3691,3657,3657,3657,3657,3671,
    3671,3657,3657,3671,3671,3657,3657,3691,3691,3691,3691,3691,3691,3671,3671,3691,3691,3657,
    3657]

private theorem profiles : PairTest adj diag slice2 1 := by decide +kernel

theorem upper : Group32.order (model 2) ≤ 10 :=
  pair_bound represents profiles

end LeanPool.ShortBinaryCodes.General.Hyper32.Graph.M510
