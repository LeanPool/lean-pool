/-
Copyright (c) 2026 Ziyang Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyang Jin
-/

module

public import LeanPool.MaximumMatching.BlockingPhase

/-!
# Verified blocking phases for maximum matching

Source: url:https://aixiv.online/abs/2611.02026
Authors: Ziyang Jin
Status: verified
Main declarations: `MaximumMatching.Search.blockingPhase_shortestBlocking`,
  `MaximumMatching.Search.maximumMatching_isMaximum`
Tags: matching, graph-algorithms, verified-algorithms
MSC: 05C70, 68R10
-/

/-
Original source license

MIT License

Copyright (c) 2026 Ziyang Jin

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
