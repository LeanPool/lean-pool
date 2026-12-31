/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MixedParityCertificates.ParityProduct

/-!
# Sharp simple-path parity certificates under mixed vertex and edge failures

Source: url:https://github.com/Ranbaixin/split-parity-quotas/tree/c90191b1daaa6d270f3a4d2abca7abdc36625482
Authors: Ran Baixin
Status: verified
Main declarations: `ParityRaw.uniform_iff`, `ParityRaw.uncapped_iff`,
  `ParityExactSplit.good_iff_packets`, `ParityExactSplit.good_iff_counts`,
  `ParitySplitMinimum.fits_iff`, `ParitySplitMinimum.minimum_iff_irredundant`,
  `ParityProduct.Split.unordered_count`
Tags: graph-theory, extremal-combinatorics, fault-tolerance
MSC: 05C35, 05C40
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
