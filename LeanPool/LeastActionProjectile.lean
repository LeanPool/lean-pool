/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.LeastActionProjectile.CharacteristicFunction
public import LeanPool.LeastActionProjectile.Curve
public import LeanPool.LeastActionProjectile.Extremals
public import LeanPool.LeastActionProjectile.Gluing
public import LeanPool.LeastActionProjectile.LeastAction
public import LeanPool.LeastActionProjectile.LocalMinima

/-!
# Least action between two points under uniform gravity

Source: url:https://scholarlycommons.pacific.edu/euler-works/735/
Authors: Michel Hua
Status: verified
Main declarations: `LeastActionProjectile.exists_least_action`,
  `LeastActionProjectile.Curve.min_le_action`, `LeastActionProjectile.brokenLine_isLocalMin`,
  `LeastActionProjectile.lowerParabola_isLocalMin`,
  `LeastActionProjectile.upperParabola_not_isLocalMin`,
  `LeastActionProjectile.tangentParabola_not_isLocalMin`,
  `LeastActionProjectile.brokenAction_lt_upperAction`
Tags: calculus-of-variations, least-action, discontinuous-solutions, projectile, calibration
MSC: 49K05, 49Q20, 70H25, 01A50
-/

/-!
# The problem

The depth `x` is measured downwards from the level at which the projectile would be at rest, so that
its speed is proportional to `√x` and its Jacobi–Maupertuis action to `∫ √x ds`. The trajectories
are parabolas with the directrix `x = 0`, and those from `F = (0, f)` have the envelope `y² = 4fx`.
Two of them go to a point inside the envelope, one to a point on it, none to a point outside.
The curve that competes with them is the *discontinuous solution*, a broken line that follows the
level `x = 0`, where the action costs nothing.

# The proof

`lowerAction` is Hamilton's characteristic function of the lower parabolas; its gradient has the
length `√x` inside the envelope. A curve that stays inside is compared with the lower parabola by
integrating its derivative; for a curve that reaches the envelope, the part up to there costs at
least `2/3 (f + x)^(3/2)`, no less than the vertical lines of the broken line. For the two negative
results, the beginning of the upper parabola as far as just after the point where it touches the
envelope, or the whole of the single one, is replaced by other parabolas.

# Sources

L. Euler, *De insigni paradoxo, quod in analysi maximorum et minimorum occurrit* (E735), Mémoires de
l'Académie des sciences de St.-Pétersbourg 3 (1811), 16–25, gives the two parabolas, the broken line
and their values, and takes every parabola for a minimum. I. Todhunter, *Researches in the calculus
of variations* (1871), Arts. 164–176, corrects this; the proof here is another one. The development
adapts `Euler/Analysis/E735.lean` of EulerArchivesProofs.
-/
