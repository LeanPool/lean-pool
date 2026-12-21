/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Scale
public import LeanPool.OrdinaryChowla.Paths.PrimeBudget

/-! # Uniform dyadic scales from the prime number estimates -/

@[expose] public section

namespace Chowla.Lift

open Filter Finset ErdosGRH Chowla.PrimeTwist
noncomputable section

theorem eventually_scale (hGRH : GRH.DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      Scale Y Q (dyadicPrimes Q).card := by
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp (eventually_dyadic_lower hGRH)
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 16),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop Q₀)] with Y hy hy'
  intro Q hq hu
  have hl : 1 ≤ Real.log Y := by linarith
  have hLQ : Real.log Y ≤ Q := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ hl (show 1 ≤ 1000000 by decide)).trans hq
  have hQ : 2 ≤ Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hQY : Q ≤ Y := by
    simpa only [pow_one] using (pow_le_pow_right₀ hQ1 (show 1 ≤ 3 by decide)).trans hu
  have hp := hQ₀ Q (hy'.trans hLQ)
  have hN := Paths.scale_card_lower (by linarith : 8 ≤ Real.log Y) hq hQY hp
  refine ⟨hy, (pow_le_pow_right₀ hl (show 44 ≤ 1000000 by decide)).trans hq, hQY,
    (pow_le_pow_right₀ hl (show 16 ≤ 440000 by decide)).trans hN, Paths.dyadic_upper hQ hu, ?_, ?_⟩
  · have hle : 16 * Real.log Q ≤ ((dyadicPrimes Q).card : ℝ) := by
      calc
        _ ≤ Real.log Y * Real.log Y :=
          mul_le_mul hy (Real.log_le_log (by linarith) hQY) (Real.log_nonneg hQ1)
            (zero_le_one.trans hl)
        _ ≤ _ := by
          rw [← sq]
          exact (pow_le_pow_right₀ hl (show 2 ≤ 440000 by decide)).trans hN
    have hq' := (div_le_iff₀ (Real.log_pos (by linarith : 1 < Q))).mp hp
    linarith only [hq', mul_le_mul_of_nonneg_left hle
      (Nat.cast_nonneg (α := ℝ) (dyadicPrimes Q).card)]
  have hcard : (dyadicPrimes Q).card ≤ ⌈2 * Q⌉₊ := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]
    exact Nat.sub_le _ _
  exact (Nat.cast_le.mpr hcard).trans
    ((Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * Q)).le.trans (by linarith))

/-- Apply a large-N assertion uniformly over every admissible dyadic interval. -/
theorem eventually_counts (hGRH : GRH.DirichletLNonvanishingRightOfHalf)
    {A : ℝ → Prop} (ha : ∀ᶠ N : ℝ in atTop, A N) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      A (dyadicPrimes Q).card := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp ha
  filter_upwards [eventually_scale hGRH, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop n)] with Y hs hy
  exact fun Q hQ hu => hn _ (hy.trans (hs Q hQ hu).log_n)

end
end Chowla.Lift
