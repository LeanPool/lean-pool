/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yizhe Sun
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

public import LeanPool.HardyH6Shift.Defs
public import LeanPool.HardyH6Shift.HarmonicSOS
public import LeanPool.HardyH6Shift.Core
public import LeanPool.HardyH6Shift.Upper
public import LeanPool.HardyH6Shift.Mobius
public import LeanPool.HardyH6Shift.Inner
public import LeanPool.HardyH6Shift.Headlines

/-!
# Backward-shift bounds on Hardy spaces

Source: doi:10.5281/zenodo.24857838, url:https://github.com/syz51/hardy-h6-backward-shift-norm-palomar/tree/dc75552f089d929cd0437021c6c715b20b2bbc1f
Authors: Yizhe Sun
Status: verified
Main declarations: `HardyH6Shift.Headline.elementary_h6_upper_bound`,
  `HardyH6Shift.Headline.elementary_h6_lower_bound_and_inner_refutation`,
  `HardyH6Shift.Headline.elementary_h4_exact_golden_ratio`
Tags: Hardy spaces, complex analysis, operator norms, sum of squares
MSC: 30H10, 47B38, 90C22
-/
