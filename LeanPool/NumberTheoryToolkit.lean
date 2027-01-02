/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.NumberTheoryToolkit.ChebotarevFourierMinors
public import LeanPool.NumberTheoryToolkit.ChineseRemainderSolvable
public import LeanPool.NumberTheoryToolkit.DiagonalTernaryForms
public import LeanPool.NumberTheoryToolkit.IrrationalLambertSeries
public import LeanPool.NumberTheoryToolkit.LegendreSymbolThree
public import LeanPool.NumberTheoryToolkit.MinpolyTwoCos
public import LeanPool.NumberTheoryToolkit.OddReciprocalPowers
public import LeanPool.NumberTheoryToolkit.OppositeBorels
public import LeanPool.NumberTheoryToolkit.OrderOfTraceMatrix
public import LeanPool.NumberTheoryToolkit.PerfectPowerSeries
public import LeanPool.NumberTheoryToolkit.PrimesBelowProduct
public import LeanPool.NumberTheoryToolkit.RationalDigitsPeriodic
public import LeanPool.NumberTheoryToolkit.SigmaRatio
public import LeanPool.NumberTheoryToolkit.SqAddMulSqEqOne
public import LeanPool.NumberTheoryToolkit.SquareRootsOfOne
public import LeanPool.NumberTheoryToolkit.SquarefreePowers
public import LeanPool.NumberTheoryToolkit.ToriInApposition
public import LeanPool.NumberTheoryToolkit.WeightedCyclicShift

/-!
# Divisor sums, the Legendre symbol at 3, perfect powers, three series and 2 cos(2π/n)

Source: url:https://github.com/Commutator-IO/EulerArchivesProofs
Authors: Michel Hua
Status: verified
Main declarations: `ArithmeticFunction.mul_sigma_one_lt_sigma_one_mul`,
  `ArithmeticFunction.eq_of_mul_sigma_one_eq`, `legendreSym.at_three_eq_one`,
  `legendreSym.at_three_eq_neg_one`, `Nat.eq_of_pow_eq_pow_of_not_isPerfectPower`,
  `Nat.hasSum_one_div_sub_one_isPerfectPower`, `hasSum_one_div_two_mul_add_one_pow`,
  `Real.exists_ratCast_eq_iff_digits_eventually_periodic`,
  `Squarefree.zmod_pow_mul_carmichael_add_one`, `Polynomial.compAddInv_minpoly_two_mul_cos`,
  `Polynomial.map_minpoly_two_mul_cos_prime`,
  `Polynomial.orderOf_of_aeval_minpoly_two_mul_cos_of_two_lt`, `ZMod.natCard_sq_eq_one_of_odd`,
  `ZMod.natCard_isIdempotentElem_of_odd`, `IsPrimitiveRoot.det_pow_mul_ne_zero`,
  `Matrix.GeneralLinearGroup.inf_coordinateFlag_eq_bot_iff_prime`,
  `Matrix.GeneralLinearGroup.areOppositeBorels_of_cyclicTorus_le_iff_prime`,
  `FiniteField.forall_exists_ne_zero_sum_mul_sq_eq_zero_iff`, `irrational_tsum_one_div_pow_sub_one`
Tags: divisor-sums, legendre-symbol, chinese-remainder-theorem, perfect-powers, euler-products
MSC: 11A25, 11A15, 11A07, 11E04, 11N25, 11M06, 40A05, 11A63, 11A51, 11R18, 11T24, 20G15, 11J72
-/

/-!
# Provenance

The Euler-related results adapt Michel Hua's Apache-2.0 development EulerArchivesProofs,
whose statements follow the companion euler-project transcriptions of Euler's public-domain works.
The rational-digit and squarefree-power modules build on Hua's unmerged Mathlib proposals
[#44730](https://github.com/leanprover-community/mathlib4/pull/44730) and
[#44729](https://github.com/leanprover-community/mathlib4/pull/44729), respectively.

The integer congruence criterion uses Tau Ceti's `Int.exists_modEq_and_modEq_iff_modEq_gcd`.
The finite congruence adapter uses Mathlib's `Finset.lcm_dvd_iff`. The Legendre symbol
computations specialize Mathlib's quadratic reciprocity law at 3.

The smooth-number sum specializes Mathlib's Euler-product identity. The divergence statement
uses Tau Ceti's `Nat.tendsto_prod_primesLE_filter_notMem_one_sub_inv_inv_atTop`
with an empty excluded set. The pool's `LongGapsBetweenPrimes.log_le_eulerProduct_one`
also gives a logarithmic lower bound with a shifted cutoff.

The conic point count is the rank-two specialization of Tau Ceti's
`TauCeti.card_sum_mul_sq_eq_of_card_eq_two_mul_add_two` with weights `![1, d]` and right-hand
side `1`. For odd `N` and an integer `a` coprime to `N`, the product formula combines Tau Ceti's
`TauCeti.ZMod.natCard_sqrts_prime_pow_eq_legendreSym_add_one` with
`ZMod.natCard_aeval_eq_zero_eq_prod_primeFactors`. When `a` is a square, the count recovers
`card_roots` of the GaussArchivesProofs module `WerkeI_388` (Gauss, *Disquisitiones Arithmeticae*,
art. 333) via the product formula. The local-ring
classification also applies to noncommutative local rings in which `2` is a unit. The conic and
square-root counts adapt GrothendieckArchivesProofs'
`Literature/Geometry/Alderliefste2612_00011v4SupportPlanes.lean`.

Chebotarev's theorem follows Frenkel's proof (arXiv:math/0312398). It and its application to
Borel subgroups through tori in apposition adapt GrothendieckArchivesProofs (Kostant's question
as transmitted by Grothendieck, folder 123; hexagon:2612.01515, AI-produced and checked by no
person), generalised from `ℂ` to algebraically closed fields of characteristic zero.

The theorem on diagonal ternary forms adapts the EulerArchivesProofs module `E445` on the prime
fields to all finite fields, with a new argument in characteristic two. It starts from Mathlib's
`FiniteField.exists_root_sum_quadratic`.

The irrationality of the sum of `1 / (qᵏ - 1)` adapts the EulerArchivesProofs module `E565`. The
integrality of its denominators uses the pool's `qBinomial`.
-/
