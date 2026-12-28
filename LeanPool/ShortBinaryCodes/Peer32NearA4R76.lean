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

/-! Reachable orbits after 4 steps, rows 76 to 151. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Layer

theorem area4_76_95 : Area 4 stage4 76 95 1324 1419 2945 :=
  (scan_ok 4 stage4 19 76 1324 1419 2945 (by decide +kernel)).1

theorem area4_95_114 : Area 4 stage4 95 114 1419 1548 2945 :=
  (scan_ok 4 stage4 19 95 1419 1548 2945 (by decide +kernel)).1

theorem area4_76_114 : Area 4 stage4 76 114 1324 1548 5890 :=
  area4_76_95.join area4_95_114
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem area4_114_133 : Area 4 stage4 114 133 1548 1696 2945 :=
  (scan_ok 4 stage4 19 114 1548 1696 2945 (by decide +kernel)).1

theorem area4_76_133 : Area 4 stage4 76 133 1324 1696 8835 :=
  area4_76_114.join area4_114_133
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem area4_133_152 : Area 4 stage4 133 152 1696 1812 2945 :=
  (scan_ok 4 stage4 19 133 1696 1812 2945 (by decide +kernel)).1

theorem area4_76_152 : Area 4 stage4 76 152 1324 1812 11780 :=
  area4_76_133.join area4_133_152
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end LeanPool.ShortBinaryCodes.General.Peer32.Layer
