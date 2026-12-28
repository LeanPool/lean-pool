/-
Copyright (c) 2026 Jun Kwon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jun Kwon
-/
module

public import LeanPool.Polytopes.EulerCharacteristic
public import LeanPool.Polytopes.EulerRelation
public import LeanPool.Polytopes.MainTheorem

/-!
# The main theorem of polytopes and Euler's relation

Source: url:https://github.com/Jun2M/Main-theorem-of-polytopes
Authors: Jun Kwon, Michel Hua
Status: verified
Main declarations: `MainTheoremOfPolytopes`,
  `EulerRelation.sum_neg_one_pow_mul_faceCount_convexHull`,
  `EulerRelation.ncard_extremePoints_add_faceCount_two`
Tags: convex-geometry, discrete-geometry, polytopes, euler
MSC: 52B11, 52B05, 52A20
-/

@[expose] public section

/-!
## Mathematical overview

A formalization of the **main theorem of polytopes** (the Minkowski–Weyl
theorem): in a finite-dimensional real vector space, a set is a `Vpolytope`
(the convex hull of a finite point set) if and only if it is a bounded
`Hpolytope` (a finite intersection of half-spaces).

- `MainTheoremOfPolytopes`: the two-way equivalence of V- and H-polytopes.
- Supporting results include `Vpolytope_of_Hpolytope` and
  `Hpolytope_of_Vpolytope_subsingleton`, built on a development of half-spaces,
  polar duality, and cut-spaces.

- `EulerRelation.sum_neg_one_pow_mul_faceCount_convexHull`: Euler's relation. For the convex hull
  of a nonempty finite set, the alternating sum of the numbers of faces of each dimension, the
  polytope itself included, is `1`.
- `EulerRelation.ncard_extremePoints_add_faceCount_two`: Euler's formula `V + F = E + 2` for a
  hull with nonempty interior in dimension three.

The proof uses the alternating-dimension identity for finite relatively open convex partitions
of nonempty compact convex sets. Faces of a bounded half-space intersection correspond to cells
determined by the active constraints, and Minkowski–Weyl transfers the resulting count to convex
hulls. The proof is adapted from Michel Hua's EulerArchivesProofs, module `E230Convex`.
The pooled KalaiD5 development independently proves the convex-hull and three-dimensional
identities by counting faces by rank.

## References

The Minkowski–Weyl theorem — the equivalence of the vertex (V-) and halfspace
(H-) descriptions of a polytope — is classical; see G. M. Ziegler, *Lectures on
Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995, Theorem 1.1, and
A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986, §7.2.
For Euler's relation and its history see J. Lawrence, *A short proof of Euler's relation for convex
polytopes*, Canad. Math. Bull. 40 (1997), 471–474.
-/
