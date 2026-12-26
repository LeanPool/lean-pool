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

public import LeanPool.BinaryThreeWeight.Arbitrary
public import LeanPool.BinaryThreeWeight.SelfSharp
public import LeanPool.BinaryThreeWeight.CubicClasses.ExactFour

/-!
# Length-48 binary codes, affine classes of nine-bit cubic signs and six-dimensional sections

Source: url:https://github.com/Ranbaixin/three-weight-code-involutions/tree/07725e890628d3189b0e930a7cffec02674656d8
Authors: Ranbaixin
Status: verified
Main declarations: `LeanPool.BinaryThreeWeight.maximum_arbitrary_columns`,
  `LeanPool.BinaryThreeWeight.arbitrary_dimension_bound`,
  `LeanPool.BinaryThreeWeight.maximum_arbitrary_three`,
  `LeanPool.BinaryThreeWeight.maximum_self_complementary_arbitrary`,
  `LeanPool.BinaryThreeWeight.Unrestricted.Four.exact_classification`,
  `LeanPool.BinaryThreeWeight.Unrestricted.Twist.six_split`,
  `LeanPool.BinaryThreeWeight.Unrestricted.Twist.profiles_at`,
  `LeanPool.BinaryThreeWeight.Unrestricted.Twist.triples`,
  `LeanPool.BinaryThreeWeight.Unrestricted.Twist.bias`
Tags: coding-theory, binary-codes, weight-distributions, boolean-functions, affine-equivalence
MSC: 94B05, 05B25
-/

/-!
The source revision in the project card covers the first three dimension-eight declarations.
The dimension-nine bound uses the [self-complementary code package].
The four affine classes use the [classification package].
The section and twist declarations use the [six-dimensional sections package].

[self-complementary code package]:
  https://github.com/Ranbaixin/three-weight-code-involutions/tree/1564bbd9686c0a7440ae3596ec4eedbd840dfe96/results/selfsharp48
[classification package]:
  https://github.com/Ranbaixin/three-weight-code-involutions/tree/20f65804df4f29a3df11abf5afcaf6beea2726ee/results/exact48
[six-dimensional sections package]:
  https://github.com/Ranbaixin/three-weight-code-involutions/tree/eb1a92e5d3e83e8ee8245fb05d8d3264d148740d/results/twist48
-/
