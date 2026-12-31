/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.LabelledPathThresholds.LabelAll

/-!
# Fault thresholds for simple paths with prescribed values

Source: url:https://github.com/Ranbaixin/labelled-path-thresholds/tree/f32a93e0aa01b5bb36c91b95187157b51051a814
Authors: Ran Baixin
Status: verified
Main declarations: `LabelTransversal.full_after_deleting_internal_arcs`,
  `LabelTransversal.full_on_partition`, `LabelAll.finite_threshold`
Tags: graph-theory, fault-tolerance
MSC: 05C40, 05C20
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
