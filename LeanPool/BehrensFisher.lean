/-
Copyright (c) 2026 Ming-Chih Kao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ming-Chih Kao
-/

/- Lean Pool changed module paths and ported this development to the pinned dependencies. -/

module

public import LeanPool.BehrensFisher.Defs
public import LeanPool.BehrensFisher.Measurability
public import LeanPool.BehrensFisher.Main

/-!
# Conservative Behrens–Fisher fiducial intervals

Source: arxiv:2611.06987v2, doi:10.5281/zenodo.24693173, url:https://github.com/koolkao/behrens-fisher-lean/tree/1cc65889907703b391fe052ab126e3da07f2360c
Authors: Ming-Chih Kao
Status: verified
Main declarations: `BehrensFisher.plugin_inequality_measurable`,
  `BehrensFisher.measurable_fiducialHalfWidth`, `BehrensFisher.behrensFisher_interval_samples`,
  `BehrensFisher.behrensFisher_lowerBound_samples`
Tags: mathematical-statistics, probability, confidence-intervals
MSC: 62F25, 62E15, 60E05
-/
