/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Aown1600001700005
public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Aown160000170000

/-! Closed arithmetic for the fan tails of checkpoint step 44. -/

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

theorem checkedFan44Owner2Part0Arithmetic :
    fan44Owner2Part0.check (model44.B 2 ++ [step44.q]) 9000000000000
      (model44.caps 2) 0 4464 2064600 12
      ([-1440000000000, -9000000000000], [9000000000000, 0]) = true := by
  decide +kernel

theorem checkedFan44Owner2Part2Arithmetic :
    fan44Owner2Part2.check (model44.B 2 ++ [step44.q]) 9000000000000
      (model44.caps 2) 4464 7533 2064600 12
      ([-45000000000, -9000000000000], [480000000000, 0]) = true := by
  decide +kernel

theorem checkedFan44Owner2Part4Arithmetic :
    fan44Owner2Part4.check (model44.B 2 ++ [step44.q]) 9000000000000
      (model44.caps 2) 7533 10619 2064600 12
      ([-1005000000000, -9000000000000], [8565000000000, 9000000000000]) = true := by
  decide +kernel

theorem checkedFan44Owner2Part6Arithmetic :
    fan44Owner2Part6.check (model44.B 2 ++ [step44.q]) 9000000000000
      (model44.caps 2) 287 558 55800 12
      ([-210000000000, -9000000000000], [6690000000000, 9000000000000]) = true := by
  decide +kernel

theorem checkedFan44Owner3Part0Arithmetic :
    fan44Owner3Part0.check (model44.B 3 ++ [step44.q]) 9000000000000
      (model44.caps 3) 0 1 100 12
      ([7815000000000], [0, 9000000000000]) = true := by
  decide +kernel

end Aown160000170000
end ConwaySoifer.Simplified.Certificates
