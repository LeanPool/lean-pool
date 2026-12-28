/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import LeanPool.StacksDenseSubsite.Comparison

/-!
# Restriction of stacks to a dense subsite

Source: doi:10.1007/978-3-662-62103-5
Authors: Michel Hua
Status: verified
Main declarations: `LeanPool.StacksDenseSubsite.isStack_iff_isDescentStack`,
  `LeanPool.StacksDenseSubsite.IsDescentStack.restr`,
  `LeanPool.StacksDenseSubsite.restrHom_isEquivalence`,
  `LeanPool.StacksDenseSubsite.restrHom_isEquivalence_of_isStack`,
  `LeanPool.StacksDenseSubsite.IsDescentStack.gluesHom_of_covers`,
  `LeanPool.StacksDenseSubsite.IsDescentStack.gluesObj_of_covers`
Tags: stacks, fibred-categories, dense-subsite, descent
MSC: 18F20, 18N10, 18D30
-/

/-!
## Overview

Let `S` be a site and `C` a dense subsite, with a fully faithful functor `i : C ⥤ S`. The
comparison lemma says that the sheaves over `S` and over `C` are the same. This project gives the
part of the analogous statement for stacks which concerns the restriction:

* the restriction to `C` of a stack over `S` is a stack;
* if `Y` is a stack over `S` and `X` a fibred category over `S`, the restriction is an equivalence
  from the category of the cartesian functors `X ⥤ Y` over `S` to the category of the cartesian
  functors over `C` between the restrictions.

A stack over a site is here a fibred category `p : X ⥤ S` such that the cartesian sections of `p`
over a covering sieve, and the arrows between them, are glued (`IsDescentStack`). Mathlib defines
the stacks as pseudofunctors with effective descent (`CategoryTheory.Pseudofunctor.IsStack`). The
two notions are compared: a pseudofunctor is a stack in the sense of Mathlib if and only if its
Grothendieck construction is a stack in the sense of this project.

The files:

* `LeanPool.StacksDenseSubsite.Gluing`: the cartesian sections over a diagram of objects over `E`,
  their gluings, and the comparison of the gluings along two diagrams. In a stack one can glue along
  every full diagram which covers.
* `LeanPool.StacksDenseSubsite.Restriction`: the restriction of a category over `S` to `C`, its
  cartesian arrows, and the restriction of a stack.
* `LeanPool.StacksDenseSubsite.Morphisms`: the equivalence between the categories of cartesian
  functors. The value at `x` of the extension of a functor is glued from its values at the inverse
  images of `x` on the objects of `C`.
* `LeanPool.StacksDenseSubsite.Comparison`: the comparison with the stacks of Mathlib.

Mathlib has the dense subsites and the comparison lemma for sheaves, the fibred and the based
categories, the Grothendieck construction, and the stacks as pseudofunctors.

References: J. Giraud, *Cohomologie non abélienne*, Grundlehren der mathematischen Wissenschaften
179, Springer (1971); the Stacks project, tags 02ZC and 026F for the stacks, and 03A0 for sheaves;
M. Artin, A. Grothendieck, J.-L. Verdier, *Théorie des topos et cohomologie étale des schémas*
(SGA 4), tome 1, Lecture Notes in Mathematics 269, Springer (1972), Exposé III, Théorème 4.1, for
sheaves.
-/
