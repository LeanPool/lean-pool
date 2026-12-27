/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import LeanPool.LinearGroupsZModN.LocalLift
public import LeanPool.LinearGroupsZModN.Order
public import LeanPool.LinearGroupsZModN.Surjective
public import LeanPool.LinearGroupsZModN.Index
public import LeanPool.LinearGroupsZModN.Unimodular

/-!
# The orders of `GL(n, ℤ/N)` and `SL(n, ℤ/N)`, and strong approximation for `SL(n, ℤ)`

Source: doi:10.1007/978-0-387-27226-9
Authors: Michel Hua
Status: verified
Main declarations: `LeanPool.LinearGroupsZModN.card_GL_of_isLocalHom`,
  `LeanPool.LinearGroupsZModN.card_SL_mul_of_isLocalHom`,
  `LeanPool.LinearGroupsZModN.card_GL_zmod_prime_pow`,
  `LeanPool.LinearGroupsZModN.card_SL_zmod_prime_pow`, `LeanPool.LinearGroupsZModN.card_GL_zmod`,
  `LeanPool.LinearGroupsZModN.card_SL_zmod`, `LeanPool.LinearGroupsZModN.card_SL_two_zmod`,
  `LeanPool.LinearGroupsZModN.map_intCast_surjective`,
  `LeanPool.LinearGroupsZModN.index_principalCongruenceSubgroup_eq`,
  `LeanPool.LinearGroupsZModN.index_Gamma_eq`,
  `LeanPool.LinearGroupsZModN.card_isUnimodular_zmod`,
  `LeanPool.LinearGroupsZModN.exists_col_eq_of_isUnimodular`
Tags: general-linear-group, special-linear-group, congruence-subgroups, strong-approximation,
  finite-rings, jordan-totient
MSC: 20G40, 11F06, 20H05, 11A25
-/

/-!
## Overview

For every matrix size `n` and every modulus `N ≥ 1`,

  `|GL(n, ℤ/N)| = N ^ (n²) ∏_{p ∣ N} ∏_{i = 1}^{n} (1 - p⁻ⁱ)`,
  `|SL(n, ℤ/N)| = N ^ (n² - 1) ∏_{p ∣ N} ∏_{i = 2}^{n} (1 - p⁻ⁱ)`   (`n ≥ 1`),

reduction `SL(n, ℤ) → SL(n, ℤ/N)` is surjective, and so the principal congruence subgroup
`Γₙ(N)` has index `|SL(n, ℤ/N)|` in `SL(n, ℤ)`; for `n = 2` this is the index
`N³ ∏_{p ∣ N} (1 - p⁻²)` of Mathlib's `CongruenceSubgroup.Gamma N`. The unimodular vectors of
`(ℤ/N)ⁿ`, the possible columns of these matrices, are counted by Jordan's totient
`N ^ n ∏_{p ∣ N} (1 - p⁻ⁿ)`. All of these are classical; the matrix size is arbitrary
throughout.

* `LeanPool.LinearGroupsZModN.LocalLift`: along a surjective homomorphism of finite rings that
  reflects units, `|GL n R| = |ker| ^ (n²) |GL n S|` and `|SL n R| |ker| = |ker| ^ (n²) |SL n S|`.
* `LeanPool.LinearGroupsZModN.Order`: the prime-power step `ℤ/pᵉ → 𝔽_p`, multiplicativity in
  the modulus by the Chinese remainder theorem, and the closed forms in `ℚ`, from Mathlib's
  order of `GL(n, 𝔽_p)` and Euler's product for the totient.
* `LeanPool.LinearGroupsZModN.Surjective`: surjectivity of `SL(ι, ℤ) → SL(ι, ℤ/N)` for every
  finite index type, by induction on the size, using stable range one for `ℤ/N` and two kinds of
  elementary integral matrices `1 + u vᵀ` with `v · u = 0`.
* `LeanPool.LinearGroupsZModN.Index`: the index of the principal congruence subgroup.
* `LeanPool.LinearGroupsZModN.Unimodular`: Jordan's totient counts unimodular vectors, and every
  unimodular vector modulo `N` is the reduction of a column of a matrix of `SL(n, ℤ)`.

Mathlib has the order of `GL(n, 𝔽_q)` and `SL(n, 𝔽_q)` over finite fields
(`Matrix.card_GL_field`, `Matrix.card_SL_field`); Tau Ceti has the surjectivity of
`SL(2, ℤ) → SL(2, ℤ/N)` and the equality `[SL(2, ℤ) : Γ(N)] = |SL(2, ℤ/N)|`
(`CongruenceSubgroup.index_Gamma`), without the closed form. This project gives the orders over
`ℤ/N`, the closed forms, and the surjectivity for every matrix size.

References: F. Diamond and J. Shurman, *A first course in modular forms*, Graduate Texts in
Mathematics 228, Springer (2005), Section 1.2 and its exercises (the index of `Γ(N)` and the
surjectivity of `SL(2, ℤ) → SL(2, ℤ/N)`); G. Shimura, *Introduction to the arithmetic theory of
automorphic functions*, Princeton University Press (1971), Section 1.6. The statements for a
general matrix size are classical.
-/
