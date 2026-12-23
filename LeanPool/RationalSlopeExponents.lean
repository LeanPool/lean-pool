/-
Copyright (c) 2026 Eric Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Li
-/

/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.RationalSlopeExponents.PaperStatements
public import LeanPool.RationalSlopeExponents.Enumeration
public import LeanPool.RationalSlopeExponents.RelativeExample

/-!
# Sum-difference exponents and rational complexity

Source: url:https://github.com/ericlisg/sum-difference-exponents-lean/blob/6e49e976ed5a6e70f8c7c5b726cc3ec2c50dbd8d/sum-difference-exponents-paper.pdf
Authors: Eric Li
Status: verified
Main declarations: `Slopes.Projections.projection_theorem`, `Slopes.Projections.unrestricted_range`,
  `Slopes.Projections.extremal_bounds`, `Slopes.Projections.no_uniform_constant`,
  `Slopes.Projections.relative_example`
Tags: additive combinatorics, sum-difference projections, entropy, rational complexity
MSC: 11B30, 28A78, 94A17
-/
