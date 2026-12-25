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

public import LeanPool.Distance42.Distance42
public import LeanPool.Distance42.HeavySpectrum

/-!
# Plane extensions at length 48 and weight-28 frequencies at length 42

Source: url:https://github.com/Ranbaixin/three-weight-code-involutions/tree/9751004c469015f77bfb67bb945adad39dc65884/results/distance42
Authors: Ranbaixin
Status: verified
Main declarations: `FlatPlane.gap`, `FlatPlane.both`, `FlatGap.doubles`, `FlatGap.fano`,
  `FlatGap.all_matched`, `FlatPlane.spectrum`, `FlatGap.high_weight_four`, `FlatGap.four_attained`,
  `FlatGap.four_attained_six`, `FlatGap.rigidity`, `FlatGap.distance_spectrum`,
  `HeavySpectrum.spectrum`, `HeavySpectrum.projected`, `HeavySpectrum.unique`
Tags: coding-theory, binary-codes, weight-distributions, finite-geometry
MSC: 94B05, 05B25
-/
