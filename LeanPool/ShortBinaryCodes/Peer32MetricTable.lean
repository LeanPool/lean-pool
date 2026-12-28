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

public import LeanPool.ShortBinaryCodes.Peer32MetricBlock0
public import LeanPool.ShortBinaryCodes.Peer32MetricBlock85
public import LeanPool.ShortBinaryCodes.Peer32MetricBlock170
public import LeanPool.ShortBinaryCodes.Peer32MetricBlock255
public import LeanPool.ShortBinaryCodes.Peer32MetricBlock340

/-! The 64,511 non-exceptional positions are covered. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Metric

theorem part0_170 : Segment 0 1600 25978 :=
  glue part0_85 part85_170 (by decide +kernel) (by decide +kernel)

theorem part0_255 : Segment 0 2044 39029 :=
  glue part0_170 part170_255 (by decide +kernel) (by decide +kernel)

theorem part0_340 : Segment 0 3924 52080 :=
  glue part0_255 part255_340 (by decide +kernel) (by decide +kernel)

theorem part0_425 : Segment 0 32000 64511 :=
  glue part0_340 part340_425 (by decide +kernel) (by decide +kernel)

end LeanPool.ShortBinaryCodes.General.Peer32.Metric
