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

/-! A checked pair-sum graph and coordinate profiles for hyperplane 1. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Hyper32.Graph.M311
open Sep32 Sharp32.Orbit32
open Group32 (I)

/-- The ten generating rows used for the coordinate graph. -/
private def generators : Basis := row (axis rows3 together 0) 0
/-- The ten generator entries at each of the 32 labelled coordinates. -/
private def cols : Matrix := ![1,1,259,451,325,965,743,167,841,777,107,235,301,1005,175,687,465,
    625,723,435,789,565,695,855,89,953,379,603,445,221,575,927]
/-- Bit mask recording which ten-bit columns occur in this matrix. -/
private def mask : ℕ :=
  ((0x0000200000000020020000008000000000000000008002000000000000200200 <<< 768) +
   (0x0000008000080000008080000000000000020000080000008020000000000000 <<< 512) +
   (0x0000000000020008200800000000000008000000000000200000200000000008 <<< 256) +
   0x0000080020000000000080800000000000000800020000000000000000000002)
/-- Adjacency masks for the repeated pair-sum graph of this hyperplane. -/
private def adj : Edges := ![4294967292,4294967292,1139353155,2211846531,454584771,656709315,
    2233666359,1242761019,1493518555,2785707239,1085907623,2155237723,1924433963,2977448983,
    3106547987,1981093411,1756399047,2490387147,1263573291,2275436055,268942491,537623655,
    3708168207,3993572367,72114559,143430335,2982838883,1925530003,1280504083,2359423523,
    415602055,617245259]
/-- Graph weights with anchor 2, indexed by the second coordinate. -/
private def slice2 : I → ℕ := ![4632,4632,4284,3757,3879,3989,4054,3929,3799,4197,4261,3754,3807,
    4168,3943,3933,4135,3796,3744,4239,3879,4214,3953,4218,4079,4076,3993,3828,3780,4006,4064,
    3978]

private theorem columns : Packed generators cols := by decide +kernel
private theorem image : ImageTest cols mask := by decide +kernel
private theorem table : GraphTest adj cols mask := by decide +kernel
private theorem represents : Models (rowSpace generators) adj := models columns image table

/-- Graph weights in which the anchor and the second coordinate coincide. -/
private def diag : I → ℕ := ![19080,19080,4284,4284,4284,4284,4092,4092,4440,4440,4440,4440,4284,
    4284,4440,4440,4284,4284,4440,4440,4092,4092,4092,4092,4092,4092,4284,4284,4092,4092,4440,
    4440]

private theorem profiles : PairTest adj diag slice2 2 := by decide +kernel

theorem upper : Group32.order (model 1) ≤ 20 :=
  pair_bound represents profiles

end LeanPool.ShortBinaryCodes.General.Hyper32.Graph.M311
