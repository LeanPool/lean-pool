/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LightBounceMassFeedback.Regimes

/-! # Cross-channel prediction, obstruction, and
falsification

Candidate model only. Claims only what Lean proves.
The consensus width ratio predicts both channels at
once: the mass deficit fraction and the light bounce
loss at consensus are exact functions of the same
width, and each channel readout inverts back to that
width, so a mismatch between the channels at
consensus kills the model rather than refitting it.
One channel alone cannot determine consensus: the
same mass estimate with a different optical estimate,
or the same estimates at a different gain ratio,
gives a different consensus. Kill criteria on the
coupled evolution are exact: disagreement magnitude
strictly decays in the stable regime, no sign flip
at or below critical gain sum, the weighted invariant
never moves, variance strictly drops, and exact
finite arrival off agreement needs critical gains.
No added numbers: all inputs declared.
-/

namespace LeanPool.LightBounceMassFeedback

public section

theorem consensus_eq_p_add {a b p q : Rat}
    (hab : a + b ≠ 0) :
    consensus a b p q
      = p + b / (a + b) * (q - p) := by
  unfold consensus; grind

theorem consensus_strict_mono_q {a b p q1 q2 : Rat}
    (ha : 0 < a) (hb : 0 < b) (h : q1 < q2) :
    consensus a b p q1 < consensus a b p q2 := by
  have hab : a + b ≠ 0 := by grind
  rw [consensus_eq_p_add hab, consensus_eq_p_add hab]
  have hcoeff : 0 < b / (a + b) :=
    div_pos_of_pos_of_pos hb (by grind)
  have hmul := (Rat.mul_lt_mul_left hcoeff).mpr
    (show q1 - p < q2 - p by grind)
  grind

theorem abs_diff_evolve (a b p q : Rat) (t : Nat) :
    absR ((evolve a b p q t).1
        - (evolve a b p q t).2)
      = powR (absR (factor a b)) t * absR (p - q) := by
  rw [evolve_diff, absR_mul, absR_powR]

theorem abs_diff_strict_decay {a b p q : Rat}
    (ha : 0 < a) (hb : 0 < b) (hstab : a + b < 2)
    (hpq : p ≠ q) {t : Nat} (ht : 0 < t) :
    absR ((evolve a b p q t).1
        - (evolve a b p q t).2)
      < absR (p - q) := by
  rw [abs_diff_evolve]
  have hr := factor_abs_lt_one ha hb hstab
  have hpow : powR (absR (factor a b)) t < 1 :=
    powR_lt_one (absR_nonneg _) hr ht
  have hpos : 0 < absR (p - q) := by
    have h1 := absR_nonneg (p - q)
    have h2 : absR (p - q) ≠ 0 := by
      intro hc
      rw [absR_eq_zero] at hc
      exact hpq (by grind)
    grind
  have h := (Rat.mul_lt_mul_right hpos).mpr hpow
  grind

theorem variance_strict_drop {a b p q : Rat}
    (ha : 0 < a) (hb : 0 < b) (hstab : a + b < 2)
    (hpq : p ≠ q) :
    varOf a b (consensus a b p q)
          (evolve a b p q 1).1 (evolve a b p q 1).2
      < varOf a b (consensus a b p q) p q := by
  have hab : a + b ≠ 0 := by grind
  rw [varOf_evolve hab 1]
  simp only [powR, Rat.mul_one]
  have hvar : 0 < varOf a b (consensus a b p q) p q := by
    have hnn := varOf_nonneg (by grind : (0:Rat) ≤ a)
      (by grind : (0:Rat) ≤ b)
      (c := consensus a b p q) (p := p) (q := q)
    have hne : varOf a b (consensus a b p q) p q
        ≠ 0 := by
      intro hc
      rw [varOf_eq_zero ha hb] at hc
      obtain ⟨h1, h2⟩ := hc
      exact hpq (by grind)
    grind
  have hf : factor a b * factor a b < 1 :=
    (variance_dissipation (p := p) (q := q) ha hb 1).2.2.2
      ⟨by grind, hstab⟩
  have h := (Rat.mul_lt_mul_right hvar).mpr hf
  grind

/-! ## Observing the feedback parameters -/

/-- The actual reported mass and reflected amplitude at the two width estimates. -/
@[expose] def readChannels (z u M : Rat) (widths : Rat × Rat) : Rat × Rat :=
  (reportedMass widths.1 M, bounceAmp z u widths.2)

/-- Invert the mass and reflection channels using their known calibrations. -/
@[expose] def decodeChannels (z u M : Rat) (reading : Rat × Rat) : Rat × Rat :=
  ((M - reading.1) / reading.1, (LeanPool.BounceInterface.rSharp z / reading.2 - 1) / u)

theorem decodeChannels_readChannels {z u M p q : Rat}
    (hz : 1 < z) (hu : 0 < u) (hM : 0 < M) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    decodeChannels z u M (readChannels z u M (p, q)) = (p, q) := by
  exact Prod.ext (massDeficit_over_reported hp hM) (width_from_bounce hz hu hq)

/-- Recover the gains `(a,b)` and initial widths from two synchronized readings. -/
@[expose] def recoverFeedback (z u M : Rat) (first next : Rat × Rat) :
    (Rat × Rat) × (Rat × Rat) :=
  let start := decodeChannels z u M first
  let finish := decodeChannels z u M next
  (((finish.2 - start.2) / (start.1 - start.2),
    (finish.1 - start.1) / (start.2 - start.1)), start)

/-- Two consecutive synchronized readings determine the initial widths and
both gains, hence the whole feedback evolution. Agreement makes both gain
denominators zero, so the uniqueness claim requires distinct initial widths. -/
theorem recoverFeedback_readings {a b p q z u M : Rat}
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hz : 1 < z) (hu : 0 < u) (hM : 0 < M)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hne : p ≠ q) :
    recoverFeedback z u M
      (readChannels z u M (evolve a b p q 0))
      (readChannels z u M (evolve a b p q 1)) = ((a, b), (p, q)) := by
  have hnext := (physical_step_iff a b).mpr ⟨ha, hb⟩ p q hp hq
  change recoverFeedback z u M (readChannels z u M (p, q))
      (readChannels z u M (stepP b p q, stepQ a p q)) = _
  unfold recoverFeedback
  rw [decodeChannels_readChannels hz hu hM hp hq,
    decodeChannels_readChannels hz hu hM hnext.1 hnext.2]
  have haRecovered : (stepQ a p q - q) / (p - q) = a := by
    rw [stepQ_sub]
    grind
  have hbRecovered : (stepP b p q - p) / (q - p) = b := by
    rw [stepP_sub]
    grind
  exact Prod.ext (Prod.ext haRecovered hbRecovered) rfl

/-- When only mass is observed, the second reading recovers the initial
optical width if the mass channel's gain is known and positive. -/
theorem optical_width_from_two_mass_readings {b p q M : Rat}
    (hb : 0 < b) (hM : 0 < M) (hp : 0 ≤ p) (hnext : 0 ≤ stepP b p q) :
    massDeficit p M / reportedMass p M +
      ((massDeficit (stepP b p q) M / reportedMass (stepP b p q) M) -
        (massDeficit p M / reportedMass p M)) / b = q := by
  rw [massDeficit_over_reported hp hM, massDeficit_over_reported hnext hM, stepP_sub]
  grind

/-! ## Main: cross-channel prediction at consensus -/

theorem cross_channel_prediction
    {a b p q z u M H : Rat} (ha : 0 < a) (hb : 0 < b)
    (hz : 1 < z) (hu : 0 < u) (hM : 0 < M)
    (hH : 0 < H) (hc : 0 ≤ consensus a b p q) :
    massDeficit (consensus a b p q) M
      = mu (consensus a b p q) * M
    ∧ bounceAmp z u (consensus a b p q)
      = LeanPool.BounceInterface.rSharp z
        * (1 - ell u (consensus a b p q))
    ∧ widthOfMu
        (massDeficit (consensus a b p q) M / M)
      = consensus a b p q
    ∧ widthOfEll u
        (1 - bounceAmp z u (consensus a b p q)
          / LeanPool.BounceInterface.rSharp z)
      = consensus a b p q
    ∧ sigmaOf H (consensus a b p q)
      = consensus a b p q * H
    ∧ (∀ t : Nat,
        (evolve a b p q t).1 - (evolve a b p q t).2
          = powR (factor a b) t * (p - q))
    ∧ (a ≤ 1 → b ≤ 1 → 0 ≤ p → 0 ≤ q → p ≠ q →
        recoverFeedback z u M
          (readChannels z u M (evolve a b p q 0))
          (readChannels z u M (evolve a b p q 1)) = ((a, b), (p, q)))
    ∧ (a ≤ 1 → b ≤ 1 → ∀ lo hi, lo ≤ p → p ≤ hi → lo ≤ q → q ≤ hi →
        ∀ t, (lo ≤ (evolve a b p q t).1 ∧ (evolve a b p q t).1 ≤ hi) ∧
          (lo ≤ (evolve a b p q t).2 ∧ (evolve a b p q t).2 ≤ hi)) := by
  have _keep : 0 < a ∧ 0 < b ∧ 0 < H := ⟨ha, hb, hH⟩
  have hm := mass_channel_readout hc hM
  have hl := light_bounce_channel_readout hz hu hc
  refine ⟨hm.2.1, hl.1, hm.2.2.2.2.2, hl.2.2.2.2,
    rfl, evolve_diff a b p q, ?_, ?_⟩
  · intro ha1 hb1 hp hq hne
    exact recoverFeedback_readings ⟨by grind, ha1⟩ ⟨by grind, hb1⟩ hz hu hM hp hq hne
  · intro ha1 hb1 lo hi hp0 hp1 hq0 hq1 t
    exact evolve_preserves_interval ⟨by grind, ha1⟩ ⟨by grind, hb1⟩ ⟨hp0, hp1⟩ ⟨hq0, hq1⟩ t

/-! ## Main: what one mass channel can determine -/

/-- A single reported mass determines `p` when outside mass is known but
leaves the unknown optical estimate ambiguous. Two consecutive mass readings
and a known positive gain remove that ambiguity in the nonnegative domain. -/
theorem one_channel_obstruction
    {a b p q : Rat} (ha : 0 < a) (hb : 0 < b) :
    (∃ q1 q2 : Rat, 0 ≤ q1 ∧ 0 ≤ q2 ∧ q1 ≠ q2
      ∧ consensus a b p q1 ≠ consensus a b p q2)
    ∧ (∀ a2 b2 : Rat, a2 + b2 ≠ 0
        → b / (a + b) ≠ b2 / (a2 + b2)
        → p ≠ q
        → consensus a b p q
          ≠ consensus a2 b2 p q)
    ∧ consensus a b p q
      = p + b / (a + b) * (q - p)
    ∧ (∀ M : Rat, 0 < M → 0 ≤ p → 0 ≤ stepP b p q →
        massDeficit p M / reportedMass p M +
          ((massDeficit (stepP b p q) M / reportedMass (stepP b p q) M) -
            (massDeficit p M / reportedMass p M)) / b = q) := by
  have hab : a + b ≠ 0 := by grind
  refine ⟨⟨0, 1, by grind, by grind, by grind, ?_⟩, ?_,
    consensus_eq_p_add hab,
    fun _ hM hp hnext => optical_width_from_two_mass_readings hb hM hp hnext⟩
  · have h := consensus_strict_mono_q ha hb
      (p := p) (q1 := 0) (q2 := 1) (by grind)
    grind
  · intro a2 b2 hab2 hratio hpq hc
    rw [consensus_eq_p_add hab,
      consensus_eq_p_add hab2] at hc
    apply hratio
    have hqp : q - p ≠ 0 := by
      intro h0; exact hpq (by grind)
    have e : b / (a + b) * (q - p)
        = b2 / (a2 + b2) * (q - p) := by grind
    have h2 := congrArg (fun t => t / (q - p)) e
    have e1 : b / (a + b) * (q - p) / (q - p)
        = b / (a + b) := by grind
    have e2 : b2 / (a2 + b2) * (q - p) / (q - p)
        = b2 / (a2 + b2) := by grind
    grind

/-! ## Main: falsification kill criteria -/

theorem falsification_kill_criteria
    {a b p q : Rat} (ha : 0 < a) (hb : 0 < b)
    (hstab : a + b < 2) (hpq : p ≠ q) :
    (∀ t : Nat, 0 < t
      → absR ((evolve a b p q t).1
            - (evolve a b p q t).2)
          < absR (p - q))
    ∧ (a + b ≤ 1 → p < q
        → ¬ (evolve a b p q 1).2
            < (evolve a b p q 1).1)
    ∧ (∀ t : Nat,
        ¬ a * (evolve a b p q t).1
            + b * (evolve a b p q t).2
          ≠ a * p + b * q)
    ∧ varOf a b (consensus a b p q)
          (evolve a b p q 1).1 (evolve a b p q 1).2
        < varOf a b (consensus a b p q) p q
    ∧ (∀ t : Nat, factor a b ≠ 0
        → ¬ ((evolve a b p q t).1
              = consensus a b p q
            ∧ (evolve a b p q t).2
              = consensus a b p q)) := by
  refine ⟨fun t ht =>
      abs_diff_strict_decay ha hb hstab hpq ht,
    ?_, fun t hne =>
      hne (evolve_invariant a b p q t),
    variance_strict_drop ha hb hstab hpq, ?_⟩
  · intro hle hpq' hflip
    by_cases hcrit : a + b = 1
    · have h1 := critical_one_step (p := p) (q := q) ha hb hcrit
      rw [h1] at hflip
      simp only [] at hflip
      grind
    · have hlt : a + b < 1 := by grind
      have hno := no_flip_below_critical hlt hpq'
      grind
  · intro t hf harr
    have hiff := (finite_arrival_iff ha hb t).mp harr
    cases hiff with
    | inl h1 => exact hpq h1
    | inr h1 => exact hf h1.1

/-! ## Main: capstone -/

theorem capstone_light_bounce_mass_feedback
    {a b p q z u M H : Rat} (ha : 0 < a) (hb : 0 < b)
    (hstab : a + b < 2) (hpq : p ≠ q)
    (hz : 1 < z) (hu : 0 < u) (hM : 0 < M)
    (hH : 0 < H) (hc : 0 < consensus a b p q) :
    (stepP b p q ≠ p ∧ stepQ a p q ≠ q)
    ∧ (∀ t : Nat,
        a * (evolve a b p q t).1
            + b * (evolve a b p q t).2
          = a * p + b * q
        ∧ (evolve a b p q t).1
            - (evolve a b p q t).2
          = powR (factor a b) t * (p - q))
    ∧ (∀ eps : Rat, 0 < eps → ∃ t : Nat,
        absR ((evolve a b p q t).1
            - consensus a b p q) < eps
        ∧ absR ((evolve a b p q t).2
            - consensus a b p q) < eps)
    ∧ massDeficit (consensus a b p q) M
      = mu (consensus a b p q) * M
    ∧ bounceAmp z u (consensus a b p q)
      = LeanPool.BounceInterface.rSharp z
        * (1 - ell u (consensus a b p q))
    ∧ 0 < sigmaOf H (consensus a b p q) := by
  have hmut := coupled_step_mutual_effect ha hb hpq
  have hc0 : 0 ≤ consensus a b p q :=
    (Rat.lt_iff_le_and_ne.mp hc).1
  have hcross := cross_channel_prediction ha hb hz hu
    hM hH hc0
  refine ⟨⟨hmut.1, hmut.2.1⟩,
    fun t => ⟨evolve_invariant a b p q t,
      evolve_diff a b p q t⟩,
    (consensus_attainment ha hb hstab).1,
    hcross.1, hcross.2.1, sigmaOf_pos hH hc⟩

end

end LeanPool.LightBounceMassFeedback
