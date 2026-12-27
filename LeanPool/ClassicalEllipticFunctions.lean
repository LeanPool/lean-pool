/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import LeanPool.ClassicalEllipticFunctions.WeierstrassP
public import LeanPool.ClassicalEllipticFunctions.Eisenstein
public import LeanPool.ClassicalEllipticFunctions.Zeta
public import LeanPool.ClassicalEllipticFunctions.Sigma
public import LeanPool.ClassicalEllipticFunctions.Theta
public import LeanPool.ClassicalEllipticFunctions.Heat
public import LeanPool.ClassicalEllipticFunctions.SpecialLattices

/-!
# Classical identities for the Weierstrass functions and Jacobi's odd theta function

Source: url:https://github.com/Commutator-IO/GrothendieckArchivesProofs/blob/7be685a1013fd858c3273164d5514ccf0cd7908a/Grothendieck/AlgebraicGeometry/Folder62Classical.lean
Authors: Michel Hua
Status: verified
Main declarations: `LeanPool.ClassicalEllipticFunctions.deriv_deriv_derivWeierstrassP`,
  `LeanPool.ClassicalEllipticFunctions.exists_iteratedDeriv_weierstrassP`,
  `LeanPool.ClassicalEllipticFunctions.eqOn_weierstrassP_of_periodic`,
  `LeanPool.ClassicalEllipticFunctions.G_recursion`,
  `LeanPool.ClassicalEllipticFunctions.G_mem_adjoin`,
  `LeanPool.ClassicalEllipticFunctions.hasSum_weierstrassZeta_sub_inv`,
  `LeanPool.ClassicalEllipticFunctions.iteratedDeriv_weierstrassZeta_sub_inv`,
  `LeanPool.ClassicalEllipticFunctions.weierstrassZeta_add_int_mul_add`,
  `LeanPool.ClassicalEllipticFunctions.weierstrassZeta_add_sub_eq_tsum`,
  `LeanPool.ClassicalEllipticFunctions.weierstrassSigma_add`,
  `LeanPool.ClassicalEllipticFunctions.jacobiTheta₁_transformation`,
  `LeanPool.ClassicalEllipticFunctions.jacobi_identity_odd_squares`,
  `LeanPool.ClassicalEllipticFunctions.jacobiTheta₂_heat`,
  `LeanPool.ClassicalEllipticFunctions.jacobiTheta₁_heat`,
  `LeanPool.ClassicalEllipticFunctions.G_eq_zero_of_mul_lattice`,
  `LeanPool.ClassicalEllipticFunctions.squareLattice_g₃`,
  `LeanPool.ClassicalEllipticFunctions.hexLattice_g₂`
Tags: elliptic-functions, weierstrass-functions, eisenstein-series, theta-functions, heat-equation
MSC: 33E05, 11F11, 14H52
-/

/-!
## Overview

Mathlib defines, for a lattice `L = ℤω₁ + ℤω₂` (`PeriodPair`), the Weierstrass function `℘`, its
derivative, the Eisenstein sums `G n` and the invariants `g₂`, `g₃`, and proves
`℘'² = 4℘³ − g₂℘ − g₃`; the `Chudnovsky` project of the pool adds the Weierstrass `ζ` and `σ`
functions, `ζ' = −℘`, `σ'/σ = ζ`, the quasi-periods `η₁`, `η₂` with `ζ(z + ω₁) = ζ(z) + η₁`,
`ζ(z + ω₂) = ζ(z) + η₂`, and Legendre's relation. This project proves the classical identities
that follow. It declares no `ζ` or `σ` function and no quasi-period map of its own: its
statements about `ζ` and `σ` are about those of the `Chudnovsky` project.

* `LeanPool.ClassicalEllipticFunctions.WeierstrassP`: `℘''' = 12℘℘'`, the polynomials `P_n` of
  degree `n + 1` with `℘^{(2n)} = P_n(℘)` and `℘^{(2n+1)} = ℘'P_n'(℘)`, and the characterisation
  of `℘` as the only doubly periodic function, holomorphic off the lattice, with principal part
  `1/z²` and no constant term at `0` (the identity `℘'' = 6℘² − g₂/2` used here is Tau Ceti's
  `PeriodPair.deriv_derivWeierstrassP`, reproved as a private lemma because that module cannot be
  imported alongside the `Chudnovsky` project);
* `LeanPool.ClassicalEllipticFunctions.Eisenstein`: the recursion
  `(m + 4)(m − 1)(m + 6) G_{m+5} = 6 Σ_{i<m} (i + 2)(m + 1 − i) G_{i+3} G_{m+2−i}`, `G₈ = 3G₄²/7`,
  `G₁₀ = 5G₄G₆/11`, and `G_n ∈ ℚ[G₄, G₆]` for `n ≥ 3`;
* `LeanPool.ClassicalEllipticFunctions.Zeta`: the Laurent expansion
  `ζ(z) = 1/z − Σ_{k≥1} G_{2k+2} z^{2k+1}`, as a convergent series for `‖z‖ < r` when `r` is at
  most the norm of every nonzero period, and the Taylor coefficients of `ζ(z) − 1/z` at `0`;
  `ζ(z + mω₁ + nω₂) = ζ(z) + mη₁ + nη₂`, so that the quasi-period `η(l) = ζ(z + l) − ζ(z)` of a
  period `l` does not depend on `z`, is additive in `l`, equals `2ζ(l/2)` when `l/2` is not a
  period, and `η(ω) = 3/ω − ω² Σ'_{a ≠ 0, ω} 1/(a²(a − ω))`;
* `LeanPool.ClassicalEllipticFunctions.Sigma`: `σ(z + ω) = −e^{2ζ(ω/2)(z + ω/2)} σ(z)` for every
  period `ω` with `ω/2` not a period;
* `LeanPool.ClassicalEllipticFunctions.Theta`: Jacobi's odd theta function `θ₁(z | τ)`, its
  periodicity, zeros, sine series and cosine series of its derivative, Jacobi's imaginary
  transformation and the identity
  `Σ (−1)ⁿ(2n + 1)e^{−π(n+½)²T} = T^{−3/2} Σ (−1)ⁿ(2n + 1)e^{−π(n+½)²/T}`;
* `LeanPool.ClassicalEllipticFunctions.Heat`: the `τ`-derivative and the second `z`-derivative of
  `jacobiTheta₂`, and the heat equation `∂²θ/∂z² = 4πi ∂θ/∂τ` for `jacobiTheta₂` and `θ₁`;
* `LeanPool.ClassicalEllipticFunctions.SpecialLattices`: `G_n(L) = 0` when `uL = L` and
  `uⁿ ≠ 1`, so `g₃ = 0` for the square lattice and `g₂ = 0` for the hexagonal lattice.

The results were developed while formalising A. Grothendieck's notes on elliptic functions in the
GrothendieckArchivesProofs project; this project keeps only the general mathematics, under
standard names.

References: E. T. Whittaker and G. N. Watson, *A course of modern analysis*, Cambridge University
Press (1927), chapters XX and XXI; J.-P. Serre, *A course in arithmetic*, Graduate Texts in
Mathematics 7, Springer (1973), chapter VII; T. M. Apostol, *Modular functions and Dirichlet series
in number theory*, Graduate Texts in Mathematics 41, Springer (1976), chapter 1.
-/
