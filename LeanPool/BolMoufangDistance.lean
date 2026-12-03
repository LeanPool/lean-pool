/-
Copyright (c) 2026 Yi Taifeng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Taifeng
-/


-- Modified for Lean Pool.

module

public import LeanPool.BolMoufangDistance.Solution

/-!
# Table distances for finite Bol and Moufang loops

Source: url:https://github.com/TaifengYi/Bol-loops-are-not-quadratic/blob/12fb717a2e8781e420aae4b922775b3fb3872cc8/manuscript/bol-moufang-distance.pdf
Authors: Yi Taifeng
Status: verified
Main declarations: `BolDistance.leftBol_not_quadratic`, `BolDistance.rightBol_not_quadratic`,
  `BolDistance.leftBol_distance_lower_bound`, `BolDistance.rightBol_distance_lower_bound`,
  `BolDistance.inflexible_leftBol_exact_distance`, `BolDistance.inflexible_rightBol_exact_distance`,
  `MoufangDistance.moufang_isomorphic_of_close_tables`, `MoufangDistance.moufang_quadratic`
Tags: loops, nonassociative-algebra, hamming-distance
MSC: 20N05
-/
