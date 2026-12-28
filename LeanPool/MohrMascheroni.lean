/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.MohrMascheroni.Napoleon

/-!
# The Mohr–Mascheroni theorem and Napoleon's problem

Source: url:https://arxiv.org/abs/2003.11992
Authors: Michel Hua
Status: verified
Main declarations: `MohrMascheroni.compassConstructible_iff`,
  `MohrMascheroni.compassConstructible_zero_one_iff`,
  `MohrMascheroni.NapoleonConstruction.eq_center`, `MohrMascheroni.exists_napoleon`,
  `MohrMascheroni.napoleon_square`
Tags: compass-constructions, mohr-mascheroni, napoleon-problem, euclidean-geometry
MSC: 51M15, 12F05
-/

/-!
# The problem

Every point that can be constructed with ruler and compass can be constructed with the compass
alone. Georg Mohr proved it in 1672, and Lorenzo Mascheroni, independently, in 1797. The problem
that carries Napoleon's name asks for the centre of a given circle, or for its division into four
equal arcs, with the compass alone.

# The proof

The compass is the weakest one: it draws a circle from a constructed centre through a constructed
point, and closes when it is lifted. `Basic.lean` shows that it can carry a distance all the same.
`Field.lean` shows that the points it constructs from `0` and `1` form a field, stable under
conjugation and under the square roots of nonnegative real numbers: the inverse is an inversion in
the unit circle, and the products come from inverses. `EuclideanField.lean` shows that such a field
contains the intersections of its lines and circles, and `Theorem.lean` transports this to any set
of given points. `Napoleon.lean` proves existence and correctness of the
six-circle centre construction and verifies the square recipe when all intersections are given.

# Sources

Georg Mohr, *Euclides Danicus* (Amsterdam, 1672), in the translation of Ricardo Bianconi,
arXiv:2003.11992. Mohr constructs the intersections one by one; the proof here is another one, by
the field of the constructed points. The construction of the centre is the one given in the article
« Napoleon's problem » of Wikipedia, which refers to August Adler, *Theorie der geometrischen
Konstruktionen* (Leipzig, 1906).
-/
