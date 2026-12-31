/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.FlenstedJensen.RightDerivatives
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Haar.SphereFibreIntegral
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.QuotientMeasure.CocompactIntegrable

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Haar measure of U(J) in Cayley coordinates, volume of U(n), polynomial volume growth
(known result; see Lib.DiscreteSeries.Haar.RegularRepL2).

This file: U(n) has total mass one; the measure on U(J) is right invariant. -/

@[expose] public section

namespace GRH

open MeasureTheory Measure Fintype
variable {n} [Fintype.{0} n]

/-- U(n) has mass 1 (the Cayley density has integral `volU n`): one column at a time.

Known result: Haar measure of U(J) in Cayley coordinates, volume of U(n), polynomial volume
growth. -/
instance isProbabilityMeasure_haarU : @IsProbabilityMeasure (U (1 : Matrix n n ℂ)) _ volume := ⟨by
  simp only [← lintegral_one, ↓lintegral_eq_cayleyChart, ne_eq, det_cayleyDenom_one_ne_zero,
    not_false_eq_true, Set.ofPred_true, restrict_univ, mul_one]
  induction hk : card n generalizing n with
  | zero =>
    rw [card_eq_zero_iff] at hk
    simpa [volU] using! pi_empty_univ _
  | succ k ih =>
    erw [volU, Finset.prod_range_succ_comm,
      ← (skewColumnEquiv_spec ((equivFinOfCardEq hk).invFun 0)).1.lintegral_comp,
      lintegral_prod_symm,
      funext (hk ▸ lintegral_cayleyDensity_skewColumnEquiv _ · (volU_pos k) :), ih] <;>
      measurability⟩

instance :
  @IsProbabilityMeasure (U (@signMatrix n 1)) _ volume := by rw! [signMatrix_one]; infer_instance

instance {J} [@IsHermInvolution n _ J] : (@volume (U J) _).IsMulRightInvariant :=
  ⟨fun g ↦ (measurePreserving_haarU 1 g.val 1 (.mulRight g)
    (by simpa using mem_U.1 g.property) (by simp)).map_eq⟩

end GRH
