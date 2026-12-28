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

/-! A checked pair-sum graph and coordinate profiles for hyperplane 3. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Hyper32.Graph.M511
open Sep32 Sharp32.Orbit32
open Group32 (I)

/-- The ten generating rows used for the coordinate graph. -/
private def generators : Basis := row (axis rows5 together 0) 0
/-- The ten generator entries at each of the 32 labelled coordinates. -/
private def cols : Matrix := ![1,1,163,739,549,773,135,999,1001,809,587,203,653,877,303,655,401,
    241,755,467,533,597,887,375,473,121,955,91,285,413,383,959]
/-- Bit mask recording which ten-bit columns occur in this matrix. -/
private def mask : ℕ :=
  ((0x0000028000000000880000000000000000802000000000000000020000000020 <<< 768) +
   (0x0008000800000000000000000000a00000000000002008000000002000200000 <<< 512) +
   (0x0000000002080000000000002002000080800000000000000000800020000000 <<< 256) +
   0x0002000000000800000000080000008002000000080000000000000000000002)
/-- Adjacency masks for the repeated pair-sum graph of this hyperplane. -/
private def adj : Edges := ![4294967292,4294967292,2250488099,1226012179,2617685067,1812560007,
    4106519827,4173875747,916854855,962143371,365990491,719348135,2584282431,1694894655,
    2811300011,1533150295,2358530607,1281925407,1706107219,2591167139,2211268107,1137608967,
    1211797187,2218085827,1882514955,2956515591,8873335,4954811,2198378451,1124363235,560373995,
    312037591]
/-- Graph weights with anchor 2, indexed by the second coordinate. -/
private def slice2 : I → ℕ := ![4624,4624,4264,3848,3901,4125,3887,3877,4237,3718,3773,4198,4150,
    4052,3944,4044,4034,4131,3956,3961,3805,4161,3824,3944,3758,4145,4142,3931,3885,3964,3848,
    4061]

private theorem columns : Packed generators cols := by decide +kernel
private theorem image : ImageTest cols mask := by decide +kernel
private theorem table : GraphTest adj cols mask := by decide +kernel
private theorem represents : Models (rowSpace generators) adj := models columns image table

/-- Graph weights in which the anchor and the second coordinate coincide. -/
private def diag : I → ℕ := ![19080,19080,4264,4264,4264,4264,4272,4272,4280,4280,4280,4280,4264,
    4264,4280,4280,4264,4264,4280,4280,4272,4272,4272,4272,4272,4272,4264,4264,4272,4272,4280,
    4280]

private theorem profiles : PairTest adj diag slice2 2 := by decide +kernel

theorem upper : Group32.order (model 3) ≤ 20 :=
  pair_bound represents profiles

end LeanPool.ShortBinaryCodes.General.Hyper32.Graph.M511
