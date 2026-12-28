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

/-! A checked pair-sum graph and coordinate profiles for hyperplane 0. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Hyper32.Graph.M310
open Sep32 Sharp32.Orbit32
open Group32 (I)

/-- The ten generating rows used for the coordinate graph. -/
private def generators : Basis := row (axis rows3 first 0) 0
/-- The ten generator entries at each of the 32 labelled coordinates. -/
private def cols : Matrix := ![1,33,259,483,325,997,743,135,841,809,107,203,301,973,175,655,465,
    593,723,403,789,533,695,887,89,921,379,635,445,253,575,959]
/-- Bit mask recording which ten-bit columns occur in this matrix. -/
private def mask : ℕ :=
  ((0x0000002000002000800000000200000000800000000002000000020000200000 <<< 768) +
   (0x0000008000080000008000000000800008000000000200008000000000200000 <<< 512) +
   (0x0000000800020000200000000008000008000000000000200000200000000008 <<< 256) +
   0x2000000000000800000080000000008000000800020000000000000200000002)
/-- Adjacency masks for the repeated pair-sum graph of this hyperplane. -/
private def adj : Edges := ![777203836,497234108,927603043,998581907,114464203,165767879,
    3256481845,3240555578,4124362772,4209558568,3821896344,3553509732,3098116311,1951809771,
    2204969952,1134434256,2804962411,1529915543,1953557896,3098598980,3960447313,3691991714,
    772042549,487104314,2223230382,1212403293,2448761111,1660555819,1152269070,2287810317,
    439791552,624517056]
/-- Graph weights with anchor 2, indexed by the second coordinate. -/
private def slice2 : I → ℕ := ![3503,3509,3523,3308,3284,3638,3575,3192,3548,3214,3156,3473,3517,
    3291,3331,3140,3258,3569,3277,3488,3336,3242,3546,3361,3483,3557,3598,3262,3463,3445,3268,
    3262]

private theorem columns : Packed generators cols := by decide +kernel
private theorem image : ImageTest cols mask := by decide +kernel
private theorem table : GraphTest adj cols mask := by decide +kernel
private theorem represents : Models (rowSpace generators) adj := models columns image table

/-- Graph weights in which the anchor and the second coordinate coincide. -/
private def diag : I → ℕ := ![4145,4145,3523,3523,3523,3523,3649,3649,3711,3711,3711,3711,3523,
    3523,3711,3711,3523,3523,3711,3711,3649,3649,3649,3649,3649,3649,3523,3523,3649,3649,3711,
    3711]

private theorem profiles : PairTest adj diag slice2 1 := by decide +kernel

theorem upper : Group32.order (model 0) ≤ 10 :=
  pair_bound represents profiles

end LeanPool.ShortBinaryCodes.General.Hyper32.Graph.M310
