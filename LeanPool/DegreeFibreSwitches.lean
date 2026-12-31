/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.IsoMixed
public import LeanPool.DegreeFibreSwitches.BoxRepair

/-!
# Switch distances and the first disconnected layer in integer boxes

Source: url:https://github.com/Ranbaixin/degree-fibre-switches/tree/684774d1f8b96139e5ce5180602fb509eaecc5d9
Authors: Ran Baixin
Status: verified
Main declarations: `DegreeBox.finite_isometry`, `DegreeBox.mixed_isometry`,
  `DegreeBox.first_disconnection`, `DegreeBox.layer_consequences`, `DegreeBox.Figure.figure_one`
Tags: graph-theory, degree-sequences, switches
MSC: 05C07, 05C38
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
