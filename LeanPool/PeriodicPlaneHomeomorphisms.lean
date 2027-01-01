/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import LeanPool.PeriodicPlaneHomeomorphisms.FiniteGroups

/-!
# Homeomorphisms of finite order of the plane

Source: url:https://github.com/Commutator-IO/GrothendieckArchivesProofs/blob/47945af2091539cfc0a6f72560b2978820056eea/Grothendieck/Topology/Folder140_2FiniteTopological.lean
Authors: Michel Hua
Status: verified
Main declarations: `LeanPool.PeriodicPlaneHomeomorphisms.degree_eq_iff`,
  `LeanPool.PeriodicPlaneHomeomorphisms.hasWindingNumber_nhdsNE_degree`,
  `LeanPool.PeriodicPlaneHomeomorphisms.degree_conj`,
  `LeanPool.PeriodicPlaneHomeomorphisms.eq_one_of_two_fixed`,
  `LeanPool.PeriodicPlaneHomeomorphisms.eq_one_of_forall_mem_open`,
  `LeanPool.PeriodicPlaneHomeomorphisms.existsUnique_fixed`,
  `LeanPool.PeriodicPlaneHomeomorphisms.mul_self_of_degree_eq_neg_one`,
  `LeanPool.PeriodicPlaneHomeomorphisms.existsUnique_smul_eq`,
  `LeanPool.PeriodicPlaneHomeomorphisms.isCyclic_orientationPreserving`,
  `LeanPool.PeriodicPlaneHomeomorphisms.nonempty_mulEquiv_dihedralGroup`,
  `LeanPool.PeriodicPlaneHomeomorphisms.isCyclic_or_dihedral`
Tags: periodic-homeomorphisms, fixed-points, winding-number, finite-group-actions, plane-topology
MSC: 57S17, 55M20, 55M25, 37E30
-/

/-!
## Overview

Let `g` be a homeomorphism of finite order of the complex plane, without any hypothesis of
differentiability. The project proves the classical statements on the fixed points of `g`, and on
the finite groups of such homeomorphisms.

* `LeanPool.PeriodicPlaneHomeomorphisms.WindingNumber`: continuous logarithms, and winding numbers
  along a filter whose sets contain circles (the filter at infinity, or the punctured
  neighbourhoods of a point); a continuous function on a convex open set, without zeros outside of
  a finite set, is the product of powers of `w - z` and of an exponential.
* `LeanPool.PeriodicPlaneHomeomorphisms.Orientation`: the degree, a homomorphism from the group of
  the homeomorphisms of `ℂ` to `{1, -1}`.
* `LeanPool.PeriodicPlaneHomeomorphisms.EquivariantZeros`: if `g` is of finite order, an
  equivariant function `f`, with `f ∘ g = ζ f`, can be changed near its zeros, where `g` operates
  freely, so as to have finitely many zeros.
* `LeanPool.PeriodicPlaneHomeomorphisms.Newman`: an orientation preserving `g` with two fixed
  points is `1`; Newman's theorem for the plane.
* `LeanPool.PeriodicPlaneHomeomorphisms.FixedPoint`: an orientation preserving `g ≠ 1` has exactly
  one fixed point.
* `LeanPool.PeriodicPlaneHomeomorphisms.FiniteGroups`: an orientation reversing `g` is an
  involution; the finite groups which act faithfully on a space homeomorphic to the plane are
  cyclic or dihedral, with exactly one common fixed point if an element other than `1` preserves
  the orientation.

What is not proved: the theorem of B. de Kerékjártó, that a finite group of homeomorphisms of the
plane is conjugate, by a homeomorphism, to a group of linear isometries. Here the isomorphism class
of the group and the fixed point are determined, not the action. In particular it is not proved
that a homeomorphism of order `2` which reverses the orientation has a fixed point.

Mathlib supplies the logarithms on simply connected open sets, the action of the group of
homeomorphisms and Burnside's count of orbits. Tau Ceti supplies the simple connectedness of convex
sets, the degree of loops, to which the winding numbers are compared, and the recognition of
dihedral groups.

The results are classical. The work started from the formalisation of notes of A. Grothendieck in
the GrothendieckArchivesProofs project; this project keeps the general mathematics, under standard
names.

References: M. H. A. Newman, *A theorem on periodic transformations of spaces*, Quart. J. Math.
Oxford 2 (1931), 1–8; B. de Kerékjártó, *Über die periodischen Transformationen der Kreisscheibe
und der Kugelfläche*, Math. Ann. 80 (1919), 36–38; A. Constantin and B. Kolev, *The theorem of
Kerékjártó on periodic homeomorphisms of the disc and the sphere*, arXiv:math/0303256.
-/
