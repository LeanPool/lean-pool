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

public import LeanPool.ShortBinaryCodes.Peer32NearData

/-! Reachable orbits after 4 steps, rows 0 to 75. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Layer

theorem area4_0_19 : Area 4 stage4 0 19 0 176 2945 :=
  (scan_ok 4 stage4 19 0 0 176 2945 (by decide +kernel)).1

theorem area4_19_38 : Area 4 stage4 19 38 176 1000 2945 :=
  (scan_ok 4 stage4 19 19 176 1000 2945 (by decide +kernel)).1

theorem area4_0_38 : Area 4 stage4 0 38 0 1000 5890 :=
  area4_0_19.join area4_19_38
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem area4_38_57 : Area 4 stage4 38 57 1000 1171 2945 :=
  (scan_ok 4 stage4 19 38 1000 1171 2945 (by decide +kernel)).1

theorem area4_0_57 : Area 4 stage4 0 57 0 1171 8835 :=
  area4_0_38.join area4_38_57
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem area4_57_76 : Area 4 stage4 57 76 1171 1324 2945 :=
  (scan_ok 4 stage4 19 57 1171 1324 2945 (by decide +kernel)).1

theorem area4_0_76 : Area 4 stage4 0 76 0 1324 11780 :=
  area4_0_57.join area4_57_76
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end LeanPool.ShortBinaryCodes.General.Peer32.Layer
