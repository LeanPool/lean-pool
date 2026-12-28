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

/-! Reachable orbits after 4 steps, rows 228 to 303. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Layer

theorem area4_228_247 : Area 4 stage4 228 247 3680 3957 2945 :=
  (scan_ok 4 stage4 19 228 3680 3957 2945 (by decide +kernel)).1

theorem area4_247_266 : Area 4 stage4 247 266 3957 5339 2945 :=
  (scan_ok 4 stage4 19 247 3957 5339 2945 (by decide +kernel)).1

theorem area4_228_266 : Area 4 stage4 228 266 3680 5339 5890 :=
  area4_228_247.join area4_247_266
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem area4_266_285 : Area 4 stage4 266 285 5339 7220 2945 :=
  (scan_ok 4 stage4 19 266 5339 7220 2945 (by decide +kernel)).1

theorem area4_228_285 : Area 4 stage4 228 285 3680 7220 8835 :=
  area4_228_266.join area4_266_285
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem area4_285_304 : Area 4 stage4 285 304 7220 32769 2791 :=
  (scan_ok 4 stage4 19 285 7220 32769 2791 (by decide +kernel)).1

theorem area4_228_304 : Area 4 stage4 228 304 3680 32769 11626 :=
  area4_228_285.join area4_285_304
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end LeanPool.ShortBinaryCodes.General.Peer32.Layer
