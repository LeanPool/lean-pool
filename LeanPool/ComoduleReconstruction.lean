/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import LeanPool.ComoduleReconstruction.Contraction
public import LeanPool.ComoduleReconstruction.NaturalFamily
public import LeanPool.ComoduleReconstruction.TwoVariables
public import LeanPool.ComoduleReconstruction.CoalgebraMaps
public import LeanPool.ComoduleReconstruction.Iterated
public import LeanPool.ComoduleReconstruction.TensorLaw
public import LeanPool.ComoduleReconstruction.TwistedFlip
public import LeanPool.ComoduleReconstruction.Hexagon
public import LeanPool.ComoduleReconstruction.Coquasitriangular
public import LeanPool.ComoduleReconstruction.Bicharacter

/-!
# Reconstruction of coalgebras from their finite-dimensional comodules

Source: url:https://github.com/Commutator-IO/GrothendieckArchivesProofs/blob/d025646effc82d22572974f5fa06d0d0b8cca97a/Grothendieck/RepresentationTheory/Folder10Reconstruction.lean
Authors: Michel Hua
Status: verified
Main declarations: `LeanPool.ComoduleReconstruction.existsUnique_coactAlong`,
  `LeanPool.ComoduleReconstruction.existsUnique_corestrict_iso`,
  `LeanPool.ComoduleReconstruction.existsUnique_tensorLaw`,
  `LeanPool.ComoduleReconstruction.assoc_colinear_iff`,
  `LeanPool.ComoduleReconstruction.comm_colinear_iff`,
  `LeanPool.ComoduleReconstruction.isTensorFamily_iff`,
  `LeanPool.ComoduleReconstruction.existsUnique_twistedFlip`,
  `LeanPool.ComoduleReconstruction.existsUnique_form_of_braidedCategory`,
  `LeanPool.ComoduleReconstruction.existsUnique_braidedCategory_of_form`,
  `LeanPool.ComoduleReconstruction.braiding_symmetric_iff`,
  `LeanPool.ComoduleReconstruction.isCoquasitriangular_one_iff`,
  `LeanPool.ComoduleReconstruction.isCoquasitriangular_bicharacterForm`
Tags: comodules, coalgebras, tannakian-reconstruction, coquasitriangular, braided-categories
MSC: 16T15, 18M15, 16T05, 16T25
-/

/-!
## Overview

Let `C` be a coalgebra over a field `k`. A linear map `s : C → V` gives the linear maps `M → M ⊗ V`,
`m ↦ ∑ m₀ ⊗ s(m₁)`, natural in the right `C`-comodule `M`. Over the finite-dimensional comodules
every natural family is of this form for a unique `s`, because every element of `C` is a matrix
coefficient of a finite-dimensional comodule. This statement, its version in two variables, and the
conditions under which `s` is a coalgebra map, an algebra map or a coquasitriangular form give the
results of the project.

* `LeanPool.ComoduleReconstruction.Contraction`: the maps `m ↦ ∑ m₀ ⊗ s(m₁)` and external tensor
  products of comodules;
* `LeanPool.ComoduleReconstruction.NaturalFamily`: natural families `M → M ⊗ V`, and the
  endomorphisms of the forgetful functor;
* `LeanPool.ComoduleReconstruction.TwoVariables`: natural families `M ⊗ N → (M ⊗ N) ⊗ V`;
* `LeanPool.ComoduleReconstruction.CoalgebraMaps`: functors over the forgetful functor are
  corestrictions along coalgebra maps;
* `LeanPool.ComoduleReconstruction.Iterated`: contractions on iterated tensor products;
* `LeanPool.ComoduleReconstruction.TensorLaw`: natural comodule structures on tensor products are
  multiplications `C ⊗ C → C`, their associativity, units and commutativity, and natural families
  compatible with tensor products;
* `LeanPool.ComoduleReconstruction.TwistedFlip`: natural maps `M ⊗ N → N ⊗ M` are flips twisted by a
  linear form on `C ⊗ C`;
* `LeanPool.ComoduleReconstruction.Hexagon`: the two hexagon identities as identities between forms;
* `LeanPool.ComoduleReconstruction.Coquasitriangular`: braidings of the category of
  finite-dimensional comodules over a bialgebra and coquasitriangular forms;
* `LeanPool.ComoduleReconstruction.Bicharacter`: bicharacters and the Koszul sign rule.

Tau Ceti has comodules, their finite-dimensional subcomodules, matrix coefficients, corestriction,
the monoidal category of finite-dimensional comodules over a bialgebra with its symmetric structure
in the commutative case, and the reconstruction of the points of a commutative Hopf algebra from
their tensor automorphisms of the forgetful functor. All of this is used or left there. What is
added here is the reconstruction for an arbitrary coalgebra, the correspondences for functors,
tensor products and braidings, and the version for maps from a bialgebra to an algebra without
commutativity. Mathlib has coalgebras, bialgebras and the convolution product, and Tannaka duality
for finite groups and for rings, but no comodules.

The results were developed while formalising A. Grothendieck's notes of folder 10 of the Montpellier
archive in the GrothendieckArchivesProofs project; this project keeps only the general mathematics,
under standard names.

References: N. Saavedra Rivano, *Catégories tannakiennes*, Lecture Notes in Mathematics 265,
Springer (1972); P. Deligne and J. S. Milne, *Tannakian categories*, in Lecture Notes in Mathematics
900, Springer (1982); C. Kassel, *Quantum groups*, Graduate Texts in Mathematics 155, Springer
(1995); S. Majid, *Foundations of quantum group theory*, Cambridge University Press (1995).
-/
