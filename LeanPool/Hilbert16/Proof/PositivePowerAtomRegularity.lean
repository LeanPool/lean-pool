/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.OrderClosed

/-!
# Local joint regularity of a parameter-dependent power atom

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.1, lines 53–58,
and §3.3, lines 350–355 and 378; `coord/PROOF_ROUTE.md`, Section 3, item 3.
DAG node: `C09_PositivePowerAtomRegularity`.

The lemma supplies the local step for finite positive-prefix inductions. Its input is the
raw scalar formula with arbitrary real coefficient functions. Positivity is imposed only
on the actual power base at the point. Word legality and coefficient positivity are separate
obligations of the caller. The two implications distinguish continuous from analytic data.
-/

@[expose] public section

namespace Hilbert16

/-- A translated power with a positive base is jointly continuous or analytic when its data are.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.1, lines 53–58,
and §3.3, lines 350–355 and 378. This is the atom step in the explicit domain/regularity
bridge requested by `coord/PROOF_ROUTE.md`, Section 3, item 3.
Node `C09_PositivePowerAtomRegularity`.

Parameters range over `Fin d → ℝ`, allowing `d = 0`. The base `H` is a joint function of
parameter and spatial input; the coefficients depend on the parameter. Neither the exponent
nor the multiplier has to be positive. The spatial coordinate and the resulting atom value
may also be nonpositive. Only `H z0 > 0` is used. Each implication has its own regularity
hypotheses, with no global regularity or positivity assumption.

Natural-language proof (the six steps of the node):

1. Write `π = Prod.fst`, `A = a ∘ π`, `C = c ∘ π`, `N = nu ∘ π` and
   `F z = A z + C z * Real.rpow (H z) (N z)`. In the continuous branch, `continuousAt_fst`
   and `ContinuousAt.comp` lift coefficient continuity at `z0.1` to joint continuity of
   `A,C,N` at `z0`. The base is continuous by hypothesis and nonzero by its strict positivity.
2. Apply `ContinuousAt.rpow` (`M_C09_ContinuousRpow`) to `H` and `N` at `z0`. Its extra
   hypothesis is `H z0 ≠ 0 ∨ 0 < N z0`; choose the nonzero-base branch. Multiply by `C`
   and add `A` using `ContinuousAt.mul` and `.add`. This proves continuity of `F` even
   when the exponent is zero or negative. `Real.rpow_eq_pow` identifies the two notations.
3. For the analytic branch, the continuous linear projection `π` is analytic at `z0`
   by `analyticAt_fst`. Generic `AnalyticAt.comp` lifts the three coefficient hypotheses
   to joint analytic germs `A,C,N`. The joint analytic hypothesis on `H` also gives its
   continuity at `z0` via `AnalyticAt.continuousAt`.
4. Apply `ContinuousAt.eventually_lt` (`M_C09_StrictInequalityNeighborhood`) to zero and
   `H`, using `hHpos`. Thus `H z > 0` on a neighborhood of `z0`. On that neighborhood,
   `Real.rpow_def_of_pos` (`M_G10_PositiveRpowExp`) identifies the power with
   `Real.exp (Real.log (H z) * N z)`. Multiplication by `C z` and addition of `A z` give
   eventual equality `F = G`, where `G z = A z + C z * Real.exp (Real.log (H z) * N z)`.
5. The global theorem `analyticAt_log` (`M_C09_RealLogAnalytic`) applies at the positive
   value `H z0`. Compose it with `H` by generic `AnalyticAt.comp`; the scalar-input
   convenience lemma `AnalyticAt.log` is not needed. Multiply by `N`. Compose with the
   global `analyticAt_rexp` (`M_A01_RealExpAnalytic`), multiply by `C`, and add `A`.
   `AnalyticAt.mul` and `.add` give joint analyticity of `G` at `z0`.
6. Symmetrize the eventual equality from step 4 and apply `AnalyticAt.congr` to the
   analytic germ of `G`. This proves the analytic assertion for the actual power formula
   `F`. Indeed, a sufficiently small ball lies both in a power-series neighborhood for
   `G` and in the equality neighborhood, so the same series represents `F` there.
   Equality only at the point would not suffice. Combine the two independent implications.
-/
theorem positive_power_atom_regularity (d : ℕ)
    (a c nu : (Fin d → ℝ) → ℝ) (H : (Fin d → ℝ) × ℝ → ℝ)
    (z0 : (Fin d → ℝ) × ℝ) (hHpos : 0 < H z0) :
    (ContinuousAt a z0.1 → ContinuousAt c z0.1 → ContinuousAt nu z0.1 →
      ContinuousAt H z0 →
      ContinuousAt (fun z : (Fin d → ℝ) × ℝ ↦
        a z.1 + c z.1 * Real.rpow (H z) (nu z.1)) z0) ∧
    (AnalyticAt ℝ a z0.1 → AnalyticAt ℝ c z0.1 → AnalyticAt ℝ nu z0.1 →
      AnalyticAt ℝ H z0 →
      AnalyticAt ℝ (fun z : (Fin d → ℝ) × ℝ ↦
        a z.1 + c z.1 * Real.rpow (H z) (nu z.1)) z0) := by
  constructor
  · intro ha hc hnu hH
    exact (ha.comp continuousAt_fst).add ((hc.comp continuousAt_fst).mul
      (hH.rpow (hnu.comp continuousAt_fst) (Or.inl (ne_of_gt hHpos))))
  · intro ha hc hnu hH
    have hlog := (analyticAt_log hHpos).comp hH
    have hexp := analyticAt_rexp.comp (hlog.mul (hnu.comp analyticAt_fst))
    have hformula := (ha.comp analyticAt_fst).add ((hc.comp analyticAt_fst).mul hexp)
    apply hformula.congr
    filter_upwards [continuousAt_const.eventually_lt hH.continuousAt hHpos] with z hz
    rw [Real.rpow_eq_pow, Real.rpow_def_of_pos hz]
    rfl

end Hilbert16
