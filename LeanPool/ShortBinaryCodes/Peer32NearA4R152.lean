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

/-! Reachable orbits after 4 steps, rows 152 to 227. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Layer

theorem area4_152_171 : Area 4 stage4 152 171 1812 1951 2945 :=
  (scan_ok 4 stage4 19 152 1812 1951 2945 (by decide +kernel)).1

theorem area4_171_190 : Area 4 stage4 171 190 1951 3127 2945 :=
  (scan_ok 4 stage4 19 171 1951 3127 2945 (by decide +kernel)).1

theorem area4_152_190 : Area 4 stage4 152 190 1812 3127 5890 :=
  area4_152_171.join area4_171_190
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem area4_190_209 : Area 4 stage4 190 209 3127 3253 2821 :=
  (scan_ok 4 stage4 19 190 3127 3253 2821 (by decide +kernel)).1

theorem area4_152_209 : Area 4 stage4 152 209 1812 3253 8711 :=
  area4_152_190.join area4_190_209
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem area4_209_228 : Area 4 stage4 209 228 3253 3680 2945 :=
  (scan_ok 4 stage4 19 209 3253 3680 2945 (by decide +kernel)).1

theorem area4_152_228 : Area 4 stage4 152 228 1812 3680 11656 :=
  area4_152_209.join area4_209_228
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end LeanPool.ShortBinaryCodes.General.Peer32.Layer
