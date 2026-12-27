/-
Copyright (c) 2026 Multipass AI, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Nelson
-/

module

public import LeanPool.Gdd28.Defs
import LeanPool.Gdd28.Data.Case01
import LeanPool.Gdd28.Data.Case02
import LeanPool.Gdd28.Data.Case03
import LeanPool.Gdd28.Data.Case04
import LeanPool.Gdd28.Data.Case05
import LeanPool.Gdd28.Data.Case06
import LeanPool.Gdd28.Data.Case07
import LeanPool.Gdd28.Data.Case08
import LeanPool.Gdd28.Data.Case09
import LeanPool.Gdd28.Data.Case10
import LeanPool.Gdd28.Data.Case11
import LeanPool.Gdd28.Data.Case12
import LeanPool.Gdd28.Data.Case13
import LeanPool.Gdd28.Data.Case14
import LeanPool.Gdd28.Data.Case15
import LeanPool.Gdd28.Data.Case16
import LeanPool.Gdd28.Data.Case17
import LeanPool.Gdd28.Data.Case18
import LeanPool.Gdd28.Data.Case19
import LeanPool.Gdd28.Data.Case20
import LeanPool.Gdd28.Data.Case21
import LeanPool.Gdd28.Data.Case22
import LeanPool.Gdd28.Data.Case23
import LeanPool.Gdd28.Data.Case24
import LeanPool.Gdd28.Data.Case25
import LeanPool.Gdd28.Data.Case26
import LeanPool.Gdd28.Data.Case27
import LeanPool.Gdd28.Data.Case28
import LeanPool.Gdd28.Data.Case29
import LeanPool.Gdd28.Data.Case30
import LeanPool.Gdd28.Data.Case31
import LeanPool.Gdd28.Data.Case32
import LeanPool.Gdd28.Data.Case33
import LeanPool.Gdd28.Data.Case34
import LeanPool.Gdd28.Data.Case35
import LeanPool.Gdd28.Data.Case36
import LeanPool.Gdd28.Data.Case37
import LeanPool.Gdd28.Data.Case38
import LeanPool.Gdd28.Data.Case39
import LeanPool.Gdd28.Data.Case40
import LeanPool.Gdd28.Data.Case41
import LeanPool.Gdd28.Data.Case42
import LeanPool.Gdd28.Data.Case43
import LeanPool.Gdd28.Data.Case44
import LeanPool.Gdd28.Data.Case45
import LeanPool.Gdd28.Data.Case46
import LeanPool.Gdd28.Data.Case47
import LeanPool.Gdd28.Data.Case48
import LeanPool.Gdd28.Data.Case49
import LeanPool.Gdd28.Data.Case50
import LeanPool.Gdd28.Data.Case51

/-!
# Fifty-one group-divisible designs of type 2^t 8^s with blocks of size four

Source: url:https://hexagonmath.org/2612.08592v1
Authors: Christopher Nelson
Status: verified
Main declarations: `Gdd28.exists_all_fifty_one`, `Gdd28.certify`
Tags: combinatorial-designs, finite-certificates, group-divisible-designs
MSC: 05B05
-/


/-!
# Proved solution: existence of all 51 remaining 4-GDDs of type 2^t 8^s

Combines the 51 independently certified designs into the single theorem
`Gdd28.exists_all_fifty_one` matching `Challenge.lean`.
-/

@[expose] public section

namespace Gdd28

/-- Every one of the 51 possible exceptions `(t, s)` left by Abel et al. (2022),
    Theorem 14 admits an index-one `4-GDD` of type `2^t 8^s`. -/
theorem exists_all_fifty_one :
    Exists4GDD 26 2 ∧ Exists4GDD 22 3 ∧ Exists4GDD 18 4 ∧ Exists4GDD 14 5 ∧ Exists4GDD 6 7 ∧ Exists4GDD 2 8 ∧
    Exists4GDD 29 2 ∧ Exists4GDD 25 3 ∧ Exists4GDD 21 4 ∧ Exists4GDD 13 6 ∧ Exists4GDD 9 7 ∧ Exists4GDD 5 8 ∧
    Exists4GDD 32 2 ∧ Exists4GDD 28 3 ∧ Exists4GDD 24 4 ∧ Exists4GDD 16 6 ∧ Exists4GDD 12 7 ∧ Exists4GDD 8 8 ∧ Exists4GDD 4 9 ∧
    Exists4GDD 35 2 ∧ Exists4GDD 31 3 ∧ Exists4GDD 27 4 ∧ Exists4GDD 23 5 ∧ Exists4GDD 19 6 ∧ Exists4GDD 15 7 ∧ Exists4GDD 11 8 ∧ Exists4GDD 3 10 ∧
    Exists4GDD 38 2 ∧ Exists4GDD 34 3 ∧ Exists4GDD 30 4 ∧ Exists4GDD 26 5 ∧ Exists4GDD 22 6 ∧ Exists4GDD 18 7 ∧ Exists4GDD 14 8 ∧ Exists4GDD 6 10 ∧ Exists4GDD 2 11 ∧
    Exists4GDD 29 5 ∧ Exists4GDD 25 6 ∧ Exists4GDD 21 7 ∧ Exists4GDD 17 8 ∧ Exists4GDD 5 11 ∧
    Exists4GDD 4 12 ∧
    Exists4GDD 11 11 ∧ Exists4GDD 3 13 ∧
    Exists4GDD 14 11 ∧ Exists4GDD 6 13 ∧ Exists4GDD 2 14 ∧
    Exists4GDD 5 14 ∧
    Exists4GDD 4 15 ∧
    Exists4GDD 5 17 ∧
    Exists4GDD 4 18 :=
  ⟨exists_26_2, exists_22_3, exists_18_4, exists_14_5, exists_6_7, exists_2_8,
   exists_29_2, exists_25_3, exists_21_4, exists_13_6, exists_9_7, exists_5_8,
   exists_32_2, exists_28_3, exists_24_4, exists_16_6, exists_12_7, exists_8_8, exists_4_9,
   exists_35_2, exists_31_3, exists_27_4, exists_23_5, exists_19_6, exists_15_7, exists_11_8, exists_3_10,
   exists_38_2, exists_34_3, exists_30_4, exists_26_5, exists_22_6, exists_18_7, exists_14_8, exists_6_10, exists_2_11,
   exists_29_5, exists_25_6, exists_21_7, exists_17_8, exists_5_11,
   exists_4_12,
   exists_11_11, exists_3_13,
   exists_14_11, exists_6_13, exists_2_14,
   exists_5_14,
   exists_4_15,
   exists_5_17,
   exists_4_18⟩

end Gdd28

/-
MIT License

Copyright (c) 2026 Multipass AI, LLC

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
