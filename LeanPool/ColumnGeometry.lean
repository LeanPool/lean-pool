/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ColumnGeometry.ExactSolution
public import LeanPool.ColumnGeometry.PlaneSolution
public import LeanPool.ColumnGeometry.LineSharp
public import LeanPool.ColumnGeometry.FlagSolution
public import LeanPool.ColumnGeometry.TranslatedTriples
public import LeanPool.ColumnGeometry.PairLabelBounds

/-!
# Column bounds, triple counts and optimal flags at length 48 with a length-43 obstruction

Source: url:https://github.com/Ranbaixin/three-weight-code-involutions/tree/3934af210549baf2634fa865643a2f10c584e88f/results/p4
Authors: Ranbaixin
Status: verified
Main declarations: `LeanPool.ColumnGeometry.collisionExtrema`,
  `LeanPool.ColumnGeometry.planeMaximum`, `LeanPool.ColumnGeometry.noProjective43`,
  `LeanPool.ColumnGeometry.lineMaximum`, `Flag48.two_flags`, `Triple48.totals`,
  `LeanPool.ColumnGeometry.PairEnergy.oneLabel`, `LeanPool.ColumnGeometry.PairEnergy.fourLabels`
Tags: coding-theory, binary-linear-codes, weight-distribution, affine-geometry
MSC: 94B05, 05B25
-/

/-
MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this
software and associated documentation files (the "Software"), to deal in the Software
without restriction, including without limitation the rights to use, copy, modify, merge,
publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons
to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED,
INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR
PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE
FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR
OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
DEALINGS IN THE SOFTWARE.
-/
