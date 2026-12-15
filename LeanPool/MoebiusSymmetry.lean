/-
Copyright (c) 2026 Carlo Perassi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carlo Perassi
-/
module

public import LeanPool.MoebiusSymmetry.MainTheorem

/-!
# The sharp 4n bound for Möbius symmetries of real curves of bidegree (n, n)

Source: url:https://github.com/carlok/moebius-symmetry-curves-lean/blob/94c90e7c2f41bcd662f0941bde7081ae32e28612/paper/moebius_symmetry_bound.pdf
Authors: Carlo Perassi
Status: verified
Main declarations: `MoebiusSymmetry.Main.sharp_four_n_bound`
Tags: algebraic-curves, symmetry, mobius-transformations, real-algebraic-geometry
MSC: 14H37, 14P05, 51B10
-/

/-!
Ported from `carlok/moebius-symmetry-curves-lean` at `94c90e7c2f41bcd662f0941bde7081ae32e28612`
(MIT). Claude agents wrote the Lean statements and proofs under the author's direction, from the
author's note. The proof uses 48 modules of `carlok/curve-symmetry-lean` (Apache-2.0) at
`ad8d3945934cac8630ae5c7a1405dcdb0064ce64`: 30 of them are already in the pool as
`LeanPool.SharpSymmetryBounds` and are imported from there; the other 18 are vendored here.
-/
