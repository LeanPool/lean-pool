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

A computer-assisted proof that the three-body problem with equal masses has a figure-eight
choreography (Chenciner–Montgomery), that its lobes are convex, and that it stays within `1/100`
of a published Fourier approximation. The orbit is obtained by symmetric shooting; a Krawczyk
interval-Newton certificate, checked by the kernel with `decide +kernel`, locates the shooting
zero, and planar arguments turn the certified arc into the full choreography.
-/
