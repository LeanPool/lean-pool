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
public import LeanPool.LinearGroupsZModN.FiniteRing

/-!
# The orders of GL(n) and SL(n) over finite commutative rings and strong approximation for SL(n, Z)

Source: url:https://github.com/mycaule/lean-pool/tree/f78082ba099dbf7406c7359baecf06fb01c6d655/LeanPool/LinearGroupsZModN
Authors: Michel Hua
Status: verified
Main declarations: `LeanPool.LinearGroupsZModN.card_GL_finite`,
  `LeanPool.LinearGroupsZModN.card_SL_finite`,
  `LeanPool.LinearGroupsZModN.card_isUnimodular_finite`,
  `LeanPool.LinearGroupsZModN.index_ker_map_eq`, `LeanPool.LinearGroupsZModN.card_GL_of_isLocalHom`,
  `LeanPool.LinearGroupsZModN.card_SL_mul_of_isLocalHom`,
  `LeanPool.LinearGroupsZModN.card_GL_zmod_prime_pow`,
  `LeanPool.LinearGroupsZModN.card_SL_zmod_prime_pow`, `LeanPool.LinearGroupsZModN.card_GL_zmod`,
  `LeanPool.LinearGroupsZModN.card_SL_zmod`, `LeanPool.LinearGroupsZModN.card_SL_two_zmod`,
  `LeanPool.LinearGroupsZModN.map_intCast_surjective`,
  `LeanPool.LinearGroupsZModN.index_principalCongruenceSubgroup_eq`,
  `LeanPool.LinearGroupsZModN.index_Gamma_eq`, `LeanPool.LinearGroupsZModN.card_isUnimodular_zmod`,
  `LeanPool.LinearGroupsZModN.exists_col_eq_of_isUnimodular`
Tags: linear-groups, congruence-subgroups, strong-approximation, finite-rings, jordan-totient
MSC: 20G40, 11F06, 20H05, 11A25
-/

/-!
## Overview

Let `R` be a finite commutative ring, and for a maximal ideal `m` of `R` let `q_m = |R/m|`. For
every matrix size `n`,

  `|GL(n, R)| = |R| ^ (n²) ∏_m ∏_{i = 1}^{n} (1 - q_m⁻ⁱ)`,

and for `n ≥ 1`, `|SL(n, R)| = |R| ^ (n² - 1) ∏_m ∏_{i = 2}^{n} (1 - q_m⁻ⁱ)`. The number of
unimodular vectors of `Rⁿ` is `|R| ^ n ∏_m (1 - q_m⁻ⁿ)`. The products are over all maximal ideals
of `R`. This contains the finite fields, with one maximal ideal, and the rings `ℤ/N`.

For every surjective homomorphism `A → B` of commutative rings, `B` with finitely many maximal
ideals, and every matrix size `n`, the homomorphism `SL(n, A) → SL(n, B)` is surjective. If `B` is
finite and `n ≥ 1`, the index of its kernel is given by the formula above. With `n ≥ 2`, every
unimodular vector of `Bⁿ` is the image of a column of a matrix of `SL(n, A)`.

The project also states the case of `ℤ → ℤ/N`. For every matrix size `n` and modulus `N ≥ 1`,

  `|GL(n, ℤ/N)| = N ^ (n²) ∏_{p ∣ N} ∏_{i = 1}^{n} (1 - p⁻ⁱ)`.

For `n ≥ 1`, the corresponding formula is
`|SL(n, ℤ/N)| = N ^ (n² - 1) ∏_{p ∣ N} ∏_{i = 2}^{n} (1 - p⁻ⁱ)`.

Reduction `SL(n, ℤ) → SL(n, ℤ/N)` is surjective for every `n` and natural modulus `N`.
For positive `n` and `N`, its kernel `Γₙ(N)` has index `|SL(n, ℤ/N)|` in `SL(n, ℤ)`.
For `n = 2`, this gives the index `N³ ∏_{p ∣ N} (1 - p⁻²)` of Mathlib's
`CongruenceSubgroup.Gamma N`. For `N ≥ 1`, Jordan's totient
`N ^ n ∏_{p ∣ N} (1 - p⁻ⁿ)` counts the unimodular vectors of `(ℤ/N)ⁿ`. With
`n ≥ 2`, each such vector lifts to a column of an integral special linear matrix.

* `LeanPool.LinearGroupsZModN.LocalLift`: along a surjective homomorphism of finite rings that
  reflects units, `|GL n R| = |ker| ^ (n²) |GL n S|` and `|SL n R| |ker| = |ker| ^ (n²) |SL n S|`.
* `LeanPool.LinearGroupsZModN.Order`: the prime-power step `ℤ/pᵉ → 𝔽_p`, multiplicativity in
  the modulus by the Chinese remainder theorem, and the closed forms in `ℚ`, from Mathlib's
  order of `GL(n, 𝔽_p)` and Euler's product for the totient.
* `LeanPool.LinearGroupsZModN.Surjective`: surjectivity of `SL(ι, A) → SL(ι, B)` for every
  finite index type, by induction on the size, and the case `ℤ → ℤ/N`. The column reduction
  uses the pooled semilocal unit lemma `IsCoprime.exists_isUnit_add_mul` and Tau Ceti's
  elementary action on unimodular rows and lifting of elementary matrices.
* `LeanPool.LinearGroupsZModN.Index`: the index of the principal congruence subgroup.
* `LeanPool.LinearGroupsZModN.Unimodular`: Jordan's totient counts unimodular vectors for `N ≥ 1`,
  and with `n ≥ 2` each vector lifts to a column of a matrix of `SL(n, ℤ)`; the lifting is proved
  for every surjective homomorphism `A → B`, `B` with finitely many maximal ideals.
* `LeanPool.LinearGroupsZModN.FiniteRing`: the orders of `GL(n, R)`, `SL(n, R)` and `Rˣ` and the
  number of unimodular vectors for every finite commutative ring `R`, the case of a finite local
  ring, and the index of the kernel of `SL(n, A) → SL(n, R)`.

Mathlib supplies the finite-field counts (`Matrix.card_GL_field`, `Matrix.card_SL_field`).
The finite-ring formulas use these counts in the product over all maximal ideals and also give
an explicit kernel index for every finite quotient in positive rank. Tau Ceti supplies the
rank-two integer reduction and the corresponding index theorem, as well as the elementary
row action used in the lifting proof. Tau Ceti's general special-linear and row-lifting
theorems are available beyond the pinned revision.

Diamond and Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
Springer (2005), Exercises 1.2.2(b) and 1.2.3(b), give the rank-two reduction and index for
positive integer moduli. The counts over arbitrary finite rings and semilocal lifting extend
beyond those exercises.
-/
