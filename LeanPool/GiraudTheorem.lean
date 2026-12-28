/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import LeanPool.GiraudTheorem.Main

/-!
# Giraud's theorem

Source: doi:10.1007/BFb0081551
Authors: Michel Hua
Status: verified
Main declarations: `LeanPool.GiraudTheorem.giraudAxioms_iff_exists_sheaf`,
  `LeanPool.GiraudTheorem.giraudAxioms_iff_exists_presheaf`,
  `LeanPool.GiraudTheorem.restrictedYoneda_reflective`,
  `LeanPool.GiraudTheorem.giraudAxioms_of_reflective`, `LeanPool.GiraudTheorem.giraudAxioms_sheaf`,
  `LeanPool.GiraudTheorem.GiraudAxioms.of_equivalence`,
  `LeanPool.GiraudTheorem.GiraudAxioms.balanced`, `LeanPool.GiraudTheorem.GiraudAxioms.glue`,
  `LeanPool.GiraudTheorem.isUniversalColimit_presheaf`, `LeanPool.GiraudTheorem.isPullback_presheaf`
Tags: giraud-theorem, grothendieck-topoi, sheaves, equivalence-relations
MSC: 18F10, 18B25, 18F20
-/

/-!
## Overview

A category `E`, with morphisms in `Type v`, satisfies *Giraud's axioms* (`GiraudAxioms E`) if it has
finite limits, if it has small coproducts, which are universal and disjoint, if its equivalence
relations are universally effective, and if it has a small separating family of objects. These
conditions are expressed by the definitions of Mathlib. Giraud's theorem says that they are
equivalent to each of the following:

* `E` is equivalent to the category of sheaves of sets on a small site;
* `E` is a reflective full subcategory, with left exact reflection, of the category of presheaves
  of sets on a small category.

The files:

* `LeanPool.GiraudTheorem.Basic`: the axioms, and equivalence relations with their quotients.
* `LeanPool.GiraudTheorem.Local`: a category satisfying the axioms is balanced, every morphism is a
  quotient followed by a monomorphism, and morphisms can be glued along a small jointly epimorphic
  family.
* `LeanPool.GiraudTheorem.Site`: the topology of the epimorphic families on a small separating full
  subcategory `C`, and the equivalence of `E` with the category of sheaves on `C`. The object which
  corresponds to a sheaf is the quotient of the coproduct of the objects of `C` indexed by its
  sections by the relation which identifies the sections with the same restrictions.
* `LeanPool.GiraudTheorem.Presheaf`: colimits of presheaves of sets are universal, coproducts are
  disjoint, and equivalence relations are effective.
* `LeanPool.GiraudTheorem.Reflective`: these properties pass to a left exact reflective
  subcategory.
* `LeanPool.GiraudTheorem.Main`: the theorem.

Mathlib has the sheafification functor and its exactness, and the definitions of universal colimits,
disjoint coproducts and universally effective equivalence relations; Tau Ceti has the
characterization of equivalence relations by the morphisms from every object, which is used here.

References: M. Artin, A. Grothendieck, J.-L. Verdier, *Théorie des topos et cohomologie étale des
schémas* (SGA 4), tome 1, Lecture Notes in Mathematics 269, Springer (1972), Exposé IV,
Théorème 1.2; S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Springer (1994),
Appendix.
-/
