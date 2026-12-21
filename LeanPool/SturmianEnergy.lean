/-
Copyright (c) 2026 Christian Rolando. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Rolando
-/

/- Modified for Lean Pool. The upstream source is MIT-licensed.
The original MIT copyright and permission notice is reproduced in LeanPool/SturmianEnergy.lean.
-/
module

public import LeanPool.SturmianEnergy.Classification
public import LeanPool.SturmianEnergy.Controls
public import LeanPool.SturmianEnergy.Discrepancy
public import LeanPool.SturmianEnergy.GraphEnergy
public import LeanPool.SturmianEnergy.SanderConjecture
public import LeanPool.SturmianEnergy.Threshold

/-!
# Sturmian minimizers and the sharp threshold for geometric pairwise energy

Source: url:https://github.com/LegatronX/sturmian-energy/tree/f18f2a91c61e24c1ccfcec87dd684143e2a1ab20
Authors: Christian Rolando
Status: verified
Main declarations: `SturmianEnergy.theorem_T1`, `SturmianEnergy.theorem_T3`,
  `SturmianEnergy.sander_sander_conjecture_6_1`
Tags: Sturmian words, graph energy, digit-sum variance, discrepancy
MSC: 05C50, 11A63, 11K38, 68R15
-/

/-
Upstream license

MIT License

Copyright (c) 2026 Christian Rolando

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
