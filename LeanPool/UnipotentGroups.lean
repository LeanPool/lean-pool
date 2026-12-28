/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import LeanPool.UnipotentGroups.Main

/-!
# Smooth connected unipotent groups are successive extensions of the additive group

Source: url:https://www.jmilne.org/math/CourseNotes/iAG200.pdf
Authors: Michel Hua
Status: verified
Main declarations: `LeanPool.UnipotentGroups.isIteratedGaExtension_of_unipotent`,
  `LeanPool.UnipotentGroups.isIteratedGaExtension_of_isDomain`,
  `LeanPool.UnipotentGroups.isDomain_of_connectedSpace`,
  `LeanPool.UnipotentGroups.exists_addMod_of_unipotent`,
  `LeanPool.UnipotentGroups.exists_saturated_step`,
  `LeanPool.UnipotentGroups.exists_additive_relation`,
  `LeanPool.UnipotentGroups.mem_range_of_isAlgebraic`
Tags: unipotent-groups, algebraic-groups, hopf-algebras, additive-polynomials
MSC: 20G15, 14L17, 16T05
-/

/-!
## Overview

Let `G` be a smooth connected unipotent affine group of finite type over an algebraically closed
field `k`, of any characteristic. Then `G` is a successive extension of groups `𝔾_a`
(`isIteratedGaExtension_of_unipotent`). The groups are given by their commutative Hopf algebras.
Unipotence is `TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty`: every geometric point acts
unipotently in every finite-dimensional representation. The successive extensions
(`IsIteratedGaExtension`) are defined inductively from the trivial group, by the exact sequences
`1 → 𝔾_a → G → H → 1` (`IsGaExtension`).

The files:

* `LeanPool.UnipotentGroups.Defect`: the outline of the proof, and the elements of `B[X]` whose
  defect of additivity `Δx - x ⊗ 1 - 1 ⊗ x` is in `B ⊗ B`.
* `LeanPool.UnipotentGroups.Relation`: the elements of `A` which are algebraic over a Hopf
  subalgebra `B` and additive modulo `B ⊗ B`.
* `LeanPool.UnipotentGroups.PolynomialHopf`: the Hopf subalgebra `B[a]`, for such an element `a`,
  transcendental over `B`.
* `LeanPool.UnipotentGroups.Saturated`: the choice of `a` for which `B[a]` is saturated.
* `LeanPool.UnipotentGroups.Main`: the theorem.

Tau Ceti has the definition of unipotent groups and their embedding in a group of upper
unitriangular matrices, which are used here.

Reference: J. S. Milne, *Algebraic Groups*, version 2.00 (2015), Definition 15.55 and 15.57, which
states the theorem over a perfect field.
-/
