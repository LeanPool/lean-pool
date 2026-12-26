/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.CurvaturePower.Curve
public import LeanPool.CurvaturePower.Elastica
public import LeanPool.CurvaturePower.Existence
public import LeanPool.CurvaturePower.Extremals
public import LeanPool.CurvaturePower.LocalMaximum
public import LeanPool.CurvaturePower.Unbounded

/-!
# Powers of the radius of curvature: Euler's curves and the rectangular elastica

Source: url:https://scholarlycommons.pacific.edu/euler-works/99/
Authors: Michel Hua
Status: verified
Main declarations: `CurvaturePower.leastEnergy_le_energy`,
  `CurvaturePower.exists_energy_eq_leastEnergy`, `CurvaturePower.IsExtremal.minimum`,
  `CurvaturePower.IsExtremal.maximum`, `CurvaturePower.IsExtremal.minimum_of_pos`,
  `CurvaturePower.exists_near_energy_gt`, `CurvaturePower.exists_near_energy_gt_of_ne_zero`,
  `CurvaturePower.exists_energy_gt_of_neg`, `CurvaturePower.IsElastica.energy_eq`,
  `CurvaturePower.IsElastica.le_energy`
Tags: calculus-of-variations, elastica, radius-of-curvature, willmore-energy, bernoulli-inequality
MSC: 49J05, 49K15, 53A04, 74K10, 01A50
-/

/-!
# The problem

Among the curves between two points Euler seeks those for which the integral of a power `rᵐ` of the
radius of curvature along the arc is a maximum or a minimum. For `m > 0` he calls the curves found
minima; for `m < 0` he calls them maxima, since a straight line then gives the least value, nought.
But the equation for the curves is of the fourth order, and the end tangents have to be given too,
which in general excludes the straight line.

# The proof

For `m ≠ 0`, with `u = slopeMap m y'`, the energy density is `|u'|^(-m)`. The end tangents fix
the mean of `u'`, and Euler's curves are those on which `u'` is constant. Bernoulli's inequality
gives a minimum for `m < -1`. For `m > 0` it gives a minimum among competitors whose second
derivative is everywhere nonzero and has the same sign as the extremal's. For `-1 < m < 0` it
gives a maximum among competitors whose second derivative has the same weak sign as the
extremal's, allowing zero. A wave of small amplitude and high frequency shows there is no
maximum for `m < -1`.

# Sources

L. Euler, *Solutio problematis cuiusdam a Celeberrimo Daniele Bernoullio propositi* (E99),
Commentarii academiae scientiarum Petropolitanae 10 (1747), 164–180. For `m = -2` the function
`slopeMap` is the function `G` of H.-C. Grunau and S. Okabe, arXiv:2103.15382, (1.6). The
development adapts `Euler/Analysis/E099.lean` of EulerArchivesProofs.
-/
