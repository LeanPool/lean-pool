/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Aown1600001700001
public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Aown160000170000

/-! Closed arithmetic for the fan tails of checkpoint step 15. -/

/-
Adapted from https://github.com/AnanasClassic/conway-soifer-n3-lean
at b71b1d22b6f7ebb0f0173fc70a66075f44c86ce6 (public release: 11 September 2026).
The original MIT grant is retained below; the Lean Pool adaptation is released under Apache 2.0.

MIT License

Copyright (c) 2026 Vladislav Kuznetsov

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

public section

namespace ConwaySoifer.Simplified.Certificates
open ConwaySoifer.Certificates
namespace Aown160000170000

theorem checkedFan15Owner0Part0Arithmetic :
    fan15Owner0Part0.check (model15.B 0 ++ [step15.q]) 9000000000000
      (model15.caps 0) 0 740624 318861100 12
      ([-660000000000], [2100000000000]) = true := by
  decide +kernel

theorem checkedFan15Owner0Part2Arithmetic :
    fan15Owner0Part2.check (model15.B 0 ++ [step15.q]) 9000000000000
      (model15.caps 0) 740624 2083888 318861100 12
      ([-1533000000000], [4785000000000]) = true := by
  decide +kernel

theorem checkedFan15Owner0Part4Arithmetic :
    fan15Owner0Part4.check (model15.B 0 ++ [step15.q]) 9000000000000
      (model15.caps 0) 2224 3403 340300 12
      ([-1533000000000], [4785000000000]) = true := by
  decide +kernel

end Aown160000170000
end ConwaySoifer.Simplified.Certificates
