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
public import LeanPool.BinaryThreeWeight.Motion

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
  `LeanPool.BinaryThreeWeight.Unrestricted.Twist.bias`,
  `LeanPool.BinaryThreeWeight.Bias.cubic_minimum`, `LeanPool.BinaryThreeWeight.fixed_motion_upper`,
  `LeanPool.BinaryThreeWeight.fixed_motion_lower`
Tags: coding-theory, binary-codes, weight-distributions, boolean-functions, affine-equivalence
MSC: 94B05, 05B25
-/

/-
Source map for the card above

The revision 07725e89 covers only the first three declarations (the dimension-eight
results). The other nine results use four more revisions of the same repository.
The source_ref fields in LeanPool/projects/codes48.yaml identify the original statements.

* maximum_self_complementary_arbitrary (dimension nine)
  1564bbd9686c0a7440ae3596ec4eedbd840dfe96, results/selfsharp48/SelfSharp.lean
* Four.exact_classification (four affine classes)
  20f65804df4f29a3df11abf5afcaf6beea2726ee, results/exact48/ExactFour.lean
* Twist.six_split, Twist.profiles_at, Twist.triples and Twist.bias
  eb1a92e5d3e83e8ee8245fb05d8d3264d148740d, results/twist48/TwistChallenge.lean
* Bias.cubic_minimum, fixed_motion_upper and fixed_motion_lower
  3e260cf97782e51205a4e58e0ae245c63331e6f3, Motion.lean
-/
