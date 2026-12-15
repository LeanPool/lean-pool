/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Certificate.TemplateProgram
public import LeanPool.Hilbert16.Proof.Certificate.WitnessData
public import LeanPool.Hilbert16.Proof.Certificate.IntervalProgram
public import Mathlib.Data.List.OfFn

/-!
# Closed parameter acceptance for the independent witness

Source: `literature/source/verify_template.py`, decoder lines 21–28 and parameter checks
at lines 94–97, applied to `a`, `gamma` and `pairs` in
`literature/source/hilbert16_367_roots.json`. DAG node: `R02_ParameterAcceptance`.
The independent 960-bit witness is authorized in `coord/PROOF_ROUTE.md`.

This module states the closed equality for the existing `TemplateProgram.parameterOK`.
It retains the literal data, decoder, finite index type and Boolean test.
-/

@[expose] public section

namespace Hilbert16.Certificate

/-- The fixed decoded scalar parameters and all 49 parameter pairs pass the positivity test.

Source: `literature/source/verify_template.py`, lines 21–28 and 94–97; the complete
`a`, `gamma` and `pairs` fields of `literature/source/hilbert16_367_roots.json`.
DAG node: `R02_ParameterAcceptance`.

Proof. Write TP for `TemplateProgram` and WD for `WitnessData`.

1. Unfold `TP.parameterOK`. Its first factor decides the conjunction of positivity of
`TP.aInterval.1` and `TP.gammaInterval.1`. Its second factor is `List.all id` on the
list formed by `List.ofFn` from the pair tests, indexed by `Fin 49`. Each pair test
decides positivity of both `(TP.coefficientInterval i).1` and
`(TP.exponentInterval i).1`. These four interval definitions apply the existing
`IntervalProgram.dyadic` to `WD.aRaw`, `WD.gammaRaw` and the two entries of
`WD.pairRaw i`. The bounded array access covers precisely indices 0 through 48.
Thus it suffices to establish these 100 strict integer inequalities.

2. The scalar raw data are
`aRaw = (3619630669166631734475479811931096, -108)` and
`gammaRaw = (1, -360)`. Their mantissas are positive. Since `bits = 960`, the signed
decoder shifts are -108 + 960 = 852 and -360 + 960 = 600, both nonnegative.

3. Exhaust the 49 finite cases of the existing `WD.pairRaw` array. Each of its
98 mantissas is an unsigned nonzero decimal numeral with leading digit 2, 3, 4 or 5,
so it is positive. Indeed, starting with a positive leading digit, appending a digit
d replaces n by 10*n+d, which remains positive because 0 <= d <= 9.
In source order the 49 coefficient exponents are
179, 167, 155, 144, 132, 121, 109, 97, 86, 74, 62, 51, 39, 28, 16, 4, -7, -19,
-31, -42, -54, -66, -77, -89, -100, -112, -124, -135, -147, -159, -170, -182,
-194, -205, -217, -228, -240, -252, -263, -275, -287, -298, -310, -321, -333,
-345, -356, -368, -380.
The corresponding 49 exponents of the second raw parameter in each pair are
-83, -84, -86, -87, -88, -89, -90, -91, -92, -93, -94, -95, -96, -97, -98, -99,
-100, -101, -102, -103, -104, -105, -106, -107, -108, -110, -111, -112, -113,
-114, -115, -116, -117, -118, -119, -120, -121, -122, -123, -124, -125, -126,
-127, -128, -129, -130, -131, -132, -134.
Comparing every entry gives coefficient exponents at least -380 and second-parameter
exponents at least -134. Hence their shifts after adding 960 are at least 580 and
826, respectively. These are finite facts about the original literals, to be checked
in Lean; no monotonicity assumption or separately assumed table is used.

4. For a raw pair p = (m,e) with m > 0 and j = e + (bits : Int) >= 0, unfold
`IntervalProgram.dyadic`. Its true branch returns the singleton
(m * 2^j.toNat, m * 2^j.toNat). For every natural n, 2^n > 0: at n = 0 it is 1,
and at n+1 it is the product of 2^n > 0 and 2 > 0. Multiplying by m > 0 gives a
strictly positive lower endpoint. The signed shift is tested before conversion to a
natural exponent. This is local elementary reasoning; no decoder-soundness theorem
or real interval-enclosure premise is needed.

5. Apply step 4 to the scalars using step 2 and to both raw entries at every index
using step 3. The scalar lower endpoints are exactly
3619630669166631734475479811931096 * 2^852 and 2^600. Both are positive, as are
the two decoded lower endpoints at every index. Unfolding the four TP interval
definitions gives exactly all the propositions tested in step 1.

6. Every pair-test Boolean therefore equals true: its decidable proposition holds,
so the positive decision branch returns true and the negative branch contradicts
the proof. Every member of `List.ofFn` of these tests is the test at some `Fin 49`
index, hence is true. Induct on a list whose entries are true: `List.all id []` is
true, and on `true :: tail` it is `true && List.all id tail`, which is true by the
induction hypothesis. This proves the second factor of `TP.parameterOK` is true.

7. The scalar conjunction from step 5 also has decision true. Substituting it and
the conclusion of step 6 into `TP.parameterOK` leaves `true && true = true`.
All finite inequalities were obtained from the fixed literals, not supplied as
hypotheses. No successful certificate evaluation or external numerical run is assumed.

Edge cases: both members of the last pair, at index 48, are included. Zero mantissas
would fail the strict test. A positive mantissa alone does not ensure positivity of
the rounded lower endpoint: (1,-961) has shift -1 and integer lower endpoint 0.
The present data avoid that branch by the proved shift bounds. At shift zero the
exact branch still gives m * 2^0 = m > 0. Negative raw exponents must have 960 added
before converting to natural exponents. Gamma is exactly (1,-360), not zero. The
list argument also covers the empty list. Parameter acceptance asserts no origin
sign, bracket sign, root count or full-certificate acceptance result.
-/
theorem parameter_acceptance : TemplateProgram.parameterOK = true := by
  have positive (p : ℤ × ℤ) (hm : 0 < p.1) (he : 0 ≤ p.2 + (bits : ℤ)) :
      0 < (IntervalProgram.dyadic p).1 := by
    simp only [IntervalProgram.dyadic, ite_eq_left he]
    exact mul_pos hm (pow_pos (by decide) _)
  have pairs : ∀ i : Fin 49,
      (0 < (WitnessData.pairRaw i).1.1 ∧
        0 ≤ (WitnessData.pairRaw i).1.2 + (bits : ℤ)) ∧
      (0 < (WitnessData.pairRaw i).2.1 ∧
        0 ≤ (WitnessData.pairRaw i).2.2 + (bits : ℤ)) := by
    decide
  simp only [TemplateProgram.parameterOK, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.forall_mem_ofFn_iff, id_eq]
  refine ⟨⟨positive WitnessData.aRaw (by decide) (by decide),
    positive WitnessData.gammaRaw (by decide) (by decide)⟩, ?_⟩
  intro i
  exact ⟨positive _ (pairs i).1.1 (pairs i).1.2,
    positive _ (pairs i).2.1 (pairs i).2.2⟩

end Hilbert16.Certificate
