/-
Copyright (c) 2027 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.GaussCyclotomy.Polygon
public import LeanPool.GaussCyclotomy.Resolvents

/-!
# Gauss's division of the circle and the constructible polygons

Source: url:https://gdz.sub.uni-goettingen.de/de/id/PPN235993352?tify=%7B%22pages%22%3A%5B416%5D%7D
Authors: Michel Hua
Status: verified
Main declarations: `GaussCyclotomy.regular_polygon_iff`,
  `GaussCyclotomy.rulerCompassConstructible_iff`, `GaussCyclotomy.constructible_iff`,
  `GaussCyclotomy.cos_17`, `GaussCyclotomy.per_polynomial`, `GaussCyclotomy.symmetric_periods`,
  `GaussCyclotomy.two_periods`, `GaussCyclotomy.four_X`, `GaussCyclotomy.cubic`,
  `GaussCyclotomy.resolvent_power`, `GaussCyclotomy.resolvent_ne_zero`
Tags: cyclotomy, gaussian-periods, constructible-polygons, gauss-wantzel, history-of-mathematics
MSC: 11R18, 12F05, 51M15, 11L05, 01A55
-/

/-!
# The files

* `Periods.lean`: the periods, their products and the symmetric functions (arts. 339–352);
* `Examples.lean`: the equations of the periods for `n = 19` and `n = 17` (arts. 353, 354);
* `RealPeriods.lean`: two and three periods, and `4 X = Y ^ 2 ∓ n Z ^ 2` (arts. 355–358);
* `Resolvents.lean`: the reduction to pure equations, and the trigonometric functions
  (arts. 360–364);
* `Constructible.lean`: the division of the circle by square roots, and `cos (2 π / 17)`
  (arts. 365, 366);
* `Polygon.lean`: the theorem of Gauss and Wantzel for the operations of ruler and compass, as they
  are defined in the project `MohrMascheroni`.

# Sources

C. F. Gauss, *Disquisitiones Arithmeticae* (Leipzig, 1801), section VII, « De aequationibus, circuli
sectiones definientibus », cited by the article and by the page of *Werke* I (Göttingen, 1863).
P. L. Wantzel, « Recherches sur les moyens de reconnaître si un Problème de Géométrie peut se
résoudre avec la règle et le compas », *Journal de Mathématiques Pures et Appliquées* 2 (1837),
366–372.
-/
