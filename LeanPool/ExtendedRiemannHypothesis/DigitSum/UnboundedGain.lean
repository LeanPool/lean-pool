/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

import LeanPool.ExtendedRiemannHypothesis.Read.FreeCost
public import LeanPool.ExtendedRiemannHypothesis.Comparison.DigitCircuit
public import LeanPool.ExtendedRiemannHypothesis.Comparison.Gain
public import LeanPool.ExtendedRiemannHypothesis.Read.FiniteRead
import LeanPool.ExtendedRiemannHypothesis.DigitSum.Diagonal
import LeanPool.ExtendedRiemannHypothesis.DigitSum.Successor
import LeanPool.ExtendedRiemannHypothesis.DigitSum.Carry

/-!
# The geometric construction from the digit theorem

Choose a common lane count and induct on the precision. The terms for the
hypothetical read at successive depths telescope.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

attribute [local instance] readKnowledge

open Filter Primes

/-- Assemble digit circuits to achieve arbitrarily large gain. -/
public theorem unboundedGain_of_digitCircuits
    {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
    {sa : ScaleParams} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
    (hdigit : HasDigitCircuits Q sa H J) :
    UnboundedGain Q sa H J := by
  obtain ⟨D, hd⟩ := hdigit
  apply unboundedGain_of_full_precision D
  filter_upwards [hd, eventually_fits Q D] with s hs fit r hr
  -- Common lane count; there are finitely many digits.
  obtain ⟨n, hn, h⟩ := ((eventually_gt_atTop 0).and
    (eventually_all.mpr fun d => hs d _ hr.aperture_profile)).exists
  refine ⟨n, ⟨hn.ne'⟩, ?_⟩
  suffices ∀ j, s.m ≤ j → j ≤ s.N → Attainable Q s H J D r n j from this _ s.m_le_N le_rfl
  intro j hlo
  induction j, hlo using Nat.le_induction with
  | base => exact fun _ => attainable_initial fit hr
  | succ j hlo ih =>
    intro hj
    obtain ⟨_, _, _, _, _, _, _, _, _, digit⟩ := h ⟨j, hlo, hj⟩
    exact (ih (Nat.le_of_lt hj)).step fit hr digit

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
