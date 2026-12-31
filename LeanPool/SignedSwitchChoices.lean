/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterShape

/-!
# Shortest two-edge switches, prescribed lengths and greedy scheduling of minimum signed sums

Source: url:https://github.com/Ranbaixin/signed-switch-choices/tree/44628daabf2d4ae7679f77f2c47c0891dacd2199
Authors: Ran Baixin
Status: verified
Main declarations: `TraceCounter.sharp`, `TraceCounter.correctedGain`,
  `TraceCounter.lemmaEightSharp`, `TraceCounter.partitionRounded`, `TraceCounter.liftOptimum`,
  `TraceCounter.replacementIff`, `TraceCounter.shortestChoices`, `TraceCounter.minSupport`,
  `TraceCounter.ExactCover.shape`
Tags: graph-theory, graph-reconfiguration, alternating-trails
MSC: 05C45, 05C07
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ran Baixin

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
