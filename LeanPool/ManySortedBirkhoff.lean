/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import LeanPool.ManySortedBirkhoff.Counterexample
public import LeanPool.ManySortedBirkhoff.Monadic
public import LeanPool.ManySortedBirkhoff.Variety

/-!
# Birkhoff's variety theorem for many-sorted algebraic theories

Source: doi:10.1007/s00012-012-0185-0
Authors: Michel Hua
Status: verified
Main declarations: `LeanPool.ManySortedBirkhoff.birkhoff_iff_isUnionStable`,
  `LeanPool.ManySortedBirkhoff.birkhoff_finite`,
  `LeanPool.ManySortedBirkhoff.birkhoff_one_sort`,
  `LeanPool.ManySortedBirkhoff.SortTheory.birkhoff_fails_infinitely_many_sorts`,
  `LeanPool.ManySortedBirkhoff.birkhoff_quotient_models_isEquivalence`,
  `LeanPool.ManySortedBirkhoff.reflection_of_isStableClass`,
  `LeanPool.ManySortedBirkhoff.baseValues_monadic`,
  `LeanPool.ManySortedBirkhoff.birkhoff_monadic`
Tags: birkhoff-variety-theorem, many-sorted-algebras, algebraic-theories, monadicity
MSC: 08B05, 08A68, 18C10
-/

/-!
## Overview

An algebraic theory is given by a small category `R` with finite products; its models are the
functors from `R` to sets which commute with finite products (`IsModel`). It is many-sorted, with
set of sorts `I`, if every object of `R` is a finite product of objects `b i`, for `i ∈ I`
(`IsBase`). An equation is a pair of parallel arrows of `R`. Let `P` be a class of models stable
under products, submodels and quotients (`IsBirkhoffClass`).

* If `I` is finite, `P` is defined by equations (`birkhoff_finite`).
* For any `I`, the class `P` is defined by equations if and only if it is stable under directed
  unions (`birkhoff_iff_isUnionStable`). This condition cannot be omitted if `I` is infinite
  (`SortTheory.birkhoff_fails_infinitely_many_sorts`).

The files:

* `LeanPool.ManySortedBirkhoff.Models`: the models, the classes of models and their reflections, the
  equations, and the quotient of a theory by the equations of a class.
* `LeanPool.ManySortedBirkhoff.Variety`: Birkhoff's theorem.
* `LeanPool.ManySortedBirkhoff.Counterexample`: the example with infinitely many sorts.
* `LeanPool.ManySortedBirkhoff.Monadic`: the categories of models and the classes stable under
  products, submodels and quotients are monadic over the families of sets indexed by `I`.

References: J. Adámek, J. Rosický, E. M. Vitale, *Birkhoff's variety theorem in many sorts*, Algebra
Universalis 68 (2012), 39-42; G. Birkhoff, *On the structure of abstract algebras*, Proc. Cambridge
Philos. Soc. 31 (1935), 433-454.
-/
