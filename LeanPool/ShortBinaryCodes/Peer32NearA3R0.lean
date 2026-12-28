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

/-! Reachable orbits after 3 steps, rows 0 to 53. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Layer

theorem area3_0_19 : Area 3 stage3 0 19 0 1639 2821 :=
  (scan_ok 3 stage3 19 0 0 1639 2821 (by decide +kernel)).1

theorem area3_19_38 : Area 3 stage3 19 38 1639 3343 2945 :=
  (scan_ok 3 stage3 19 19 1639 3343 2945 (by decide +kernel)).1

theorem area3_0_38 : Area 3 stage3 0 38 0 3343 5766 :=
  area3_0_19.join area3_19_38
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem area3_38_54 : Area 3 stage3 38 54 3343 6132 2480 :=
  (scan_ok 3 stage3 16 38 3343 6132 2480 (by decide +kernel)).1

theorem area3_0_54 : Area 3 stage3 0 54 0 6132 8246 :=
  area3_0_38.join area3_38_54
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end LeanPool.ShortBinaryCodes.General.Peer32.Layer
