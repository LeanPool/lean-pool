/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.ChencinerMontgomery
public import LeanPool.FigureEight.ConvexLobes
public import LeanPool.FigureEight.LagrangeCircle
public import LeanPool.FigureEight.NearDemo

/-!
# The figure-eight choreography of the three-body problem

Source: arxiv:math/0011268, doi:10.2307/2661357, url:https://github.com/ldct/choreography/tree/e45bb65
Authors: Xuanji
Status: verified
Main declarations: `Figure8.chenciner_montgomery`, `Figure8.figure_eight_convex_lobes`,
  `Figure8.figure_eight_near_demo`
Tags: three-body-problem, choreography, celestial-mechanics, computer-assisted, interval-arithmetic
MSC: 70F07, 37C27, 65G40
-/

/-!
## Overview

A computer-assisted construction of a figure-eight choreography for three equal masses at
a positive period. The construction proves the existence conclusion of Chenciner–Montgomery
in this formulation. The orbit has convex lobes and stays within `1/100` of a published Fourier
approximation. A Krawczyk interval-Newton certificate locates the shooting zero. Lean checks the
certificate with `decide +kernel`, and planar arguments extend the arc to the full choreography.
-/
