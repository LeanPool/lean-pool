/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.WaveSteepening.Gradient

/-!
# Shock formation time, crossing, and entropy

Candidate model only. Claims only what Lean proves.

Compression `w < 0` shocks at the exact rational time
`shockTime w = -1 / w`. Slope bounds enclose that time
sharply, the gradient is unbounded below before it,
two characteristics under compression cross exactly
then and reverse order after, and no single-valued
profile can carry both carried values through the
crossing. Past the shock the formal profile flips sign,
which is the obstruction stated plainly: the smooth
formula does not continue, it breaks. The entropy
(Lax) condition selects compression jumps
`b < shockSpeed a b < a` and rejects rarefaction jumps
as shocks; a rarefaction jump must spread instead,
which is the decay regime proved in `Gradient`.
-/

namespace LeanPool.WaveSteepening

public section

theorem shockTime_of_neg (a : Rat) :
    shockTime (-a) = 1 / a := by
  unfold shockTime; grind

theorem denomAt_shockTime {w : Rat} (hw : w ≠ 0) :
    denomAt w (shockTime w) = 0 := by
  unfold denomAt shockTime; grind

theorem denomAt_pos_iff_before_shock {w t : Rat}
    (hw : w < 0) :
    0 < denomAt w t ↔ t < shockTime w := by
  unfold denomAt shockTime
  constructor
  · intro h
    have heq : (-1 : Rat) / w = 1 / (-w) := by grind
    rw [heq, Rat.lt_div_iff (show (0 : Rat) < -w by grind)]
    have h2 := Rat.mul_pos (show (0 : Rat) < -w by grind)
      (show (0 : Rat) < 1 + t * w by grind)
    grind
  · intro h
    have heq : (-1 : Rat) / w = 1 / (-w) := by grind
    rw [heq, Rat.lt_div_iff (show (0 : Rat) < -w by grind)]
      at h
    grind

/-- Main: shock formation time enclosure from initial
slope. If the compression slope is bracketed
`-b ≤ w ≤ -a` with `0 < a ≤ b`, the shock time is
bracketed `1 / b ≤ shockTime w ≤ 1 / a`, both endpoints
attained (at `w = -b` and `w = -a`), so the enclosure
is sharp. Before `1 / b` the denominator is certainly
positive (no shock yet, gradient finite and amplified);
after `1 / a` it is certainly negative (the smooth
profile has certainly broken). Steeper slope, sooner
shock, with no slack in either direction. -/
theorem shock_time_slope_enclosure {w a b : Rat}
    (ha : 0 < a) (hab : a ≤ b)
    (hlo : -b ≤ w) (hhi : w ≤ -a) :
    1 / b ≤ shockTime w
      ∧ shockTime w ≤ 1 / a
      ∧ shockTime (-b) = 1 / b
      ∧ shockTime (-a) = 1 / a
      ∧ (∀ t : Rat, t < 1 / b → 0 < denomAt w t)
      ∧ (∀ t : Rat, 1 / a < t → denomAt w t < 0)
      ∧ w < 0 ∧ 0 < shockTime w := by
  have hb : 0 < b := by grind
  have hw : w < 0 := by grind
  have hshock : shockTime w = 1 / (-w) := by
    unfold shockTime; grind
  refine ⟨?_, ?_, shockTime_of_neg b, shockTime_of_neg a,
    ?_, ?_, hw, ?_⟩
  · rw [hshock, div_le_div_cross hb (by grind)]
    grind
  · rw [hshock, div_le_div_cross (by grind) ha]
    grind
  · intro t ht
    unfold denomAt
    by_cases ht0 : t ≤ 0
    · have h := Rat.mul_nonneg (show (0 : Rat) ≤ -t by grind)
        (show (0 : Rat) ≤ -w by grind)
      grind
    · have ht' : 0 < t := by grind
      have htb : t * b < 1 := by
        have h := (Rat.lt_div_iff hb).mp ht; grind
      have h := Rat.mul_nonneg (show (0 : Rat) ≤ t by grind)
        (show (0 : Rat) ≤ b + w by grind)
      grind
  · intro t ht
    unfold denomAt
    have ht' : 0 < t := by
      have h1 : (0 : Rat) < 1 / a := by
        rw [Rat.lt_div_iff ha]; grind
      grind
    have hta : 1 < t * a := by
      have h := (Rat.div_lt_iff ha).mp ht; grind
    have h := Rat.mul_nonneg (show (0 : Rat) ≤ t by grind)
      (show (0 : Rat) ≤ -a - w by grind)
    grind
  · rw [hshock, Rat.lt_div_iff (by grind)]; grind

/-- Exact threshold time: before the shock, the
gradient has steepened to `-M` or beyond exactly from
time `shockTime w - 1 / M` onward. Finite-time
steepening is a schedule, not just an existence claim. -/
theorem steepening_threshold_time {w t M : Rat}
    (hw : w < 0) (hM : 0 < M)
    (hd : 0 < denomAt w t) :
    profileGrad w t ≤ -M
      ↔ shockTime w - 1 / M ≤ t := by
  have hrecip : 1 / profileGrad w t = 1 / w + t :=
    profile_reciprocal (by grind) (by grind)
  have hneg : profileGrad w t < 0 := by
    unfold profileGrad
    rw [Rat.div_lt_iff hd]; grind
  constructor
  · intro h
    by_cases hlt : t < shockTime w - 1 / M
    · have hshock : shockTime w = 1 / (-w) := by
        unfold shockTime; grind
      have h1 : 1 / w + t < -1 / M := by
        have heq : (1 : Rat) / w = -1 / (-w) := by grind
        grind
      rw [← hrecip] at h1
      have h2 : profileGrad w t > -M := by
        by_cases hle : profileGrad w t ≤ -M
        · have h4 : (1 : Rat) / (-profileGrad w t)
              ≤ 1 / M := by
            rw [div_le_div_cross (by grind) hM]
            grind
          have heq1 : (1 : Rat) / profileGrad w t
              = -1 / (-profileGrad w t) := by grind
          have heq2 : (-1 : Rat) / M = -(1 / M) := by grind
          have h3 : (1 : Rat) / profileGrad w t
              ≥ -1 / M := by grind
          grind
        · grind
      grind
    · grind
  · intro h
    have hshock : shockTime w = 1 / (-w) := by
      unfold shockTime; grind
    have h1 : -1 / M ≤ 1 / w + t := by
      have heq : (1 : Rat) / w = -1 / (-w) := by grind
      grind
    rw [← hrecip] at h1
    by_cases hle : profileGrad w t ≤ -M
    · exact hle
    · have hgt : -M < profileGrad w t := by grind
      have h3 : (1 : Rat) / profileGrad w t < -1 / M := by
        have heq1 : (1 : Rat) / profileGrad w t
            = -1 / (-profileGrad w t) := by grind
        have heq2 : (-1 : Rat) / M = -(1 / M) := by grind
        rw [heq1]
        have h4 : 1 / M < 1 / (-profileGrad w t) := by
          rw [div_lt_div_cross hM (by grind)]
          grind
        grind
      grind

/-- Main: unbounded steepening before the shock. For
every bound `M` there is a rational time strictly
before `shockTime w` at which the gradient is already
below `-M`. The shock is not a jump from a bounded
gradient; steepening diverges on approach, inside the
model, at explicit times. -/
theorem blowup_unbounded_before_shock {w : Rat}
    (hw : w < 0) (M : Rat) :
    ∃ t : Rat, 0 < t ∧ t < shockTime w
      ∧ profileGrad w t < -M
      ∧ profileGrad w t < w := by
  -- Denominator `d = (-w) / (M + 1 + (-w))` in `(0, 1)`
  -- for large `M`; for small `M` any pre-shock time
  -- with amplified gradient already beats `-M` after
  -- shifting the target. Use target `M' = M + (-w) + 1`.
  let a : Rat := -w
  have ha : a = -w := rfl
  have ha' : 0 < a := by grind
  let d : Rat := a / (M + 1 + a + a)
  have hd : d = a / (M + 1 + a + a) := rfl
  by_cases hM : 0 < M
  · have hdpos : 0 < d := by
      rw [hd, Rat.lt_div_iff (by grind)]; grind
    have hd1 : d < 1 := by
      rw [hd, Rat.div_lt_iff (by grind)]; grind
    refine ⟨(1 - d) / a, ?_, ?_, ?_, ?_⟩
    · rw [Rat.lt_div_iff ha']; grind
    · have hshock : shockTime w = 1 / a := by
        unfold shockTime; grind
      rw [hshock, div_lt_div_cross ha' ha']
      have h := Rat.mul_pos ha' (show (0 : Rat) < d by grind)
      grind
    · have hprof : profileGrad w ((1 - d) / a) = w / d := by
        unfold profileGrad denomAt
        have hden : 1 + (1 - d) / a * w = d := by
          grind
        rw [hden]
      rw [hprof, hd]
      have hval : w / (a / (M + 1 + a + a))
          = -(M + 1 + a + a) := by grind
      rw [hval]; grind
    · have hprof : profileGrad w ((1 - d) / a) = w / d := by
        unfold profileGrad denomAt
        have hden : 1 + (1 - d) / a * w = d := by
          grind
        rw [hden]
      rw [hprof, Rat.div_lt_iff hdpos]
      have h := Rat.mul_pos ha' (show (0 : Rat) < 1 - d
        by grind)
      grind
  · -- `M ≤ 0`: half the shock time suffices.
    refine ⟨shockTime w / 2, ?_, ?_, ?_, ?_⟩
    · have hs : 0 < shockTime w :=
        (shockTime_pos_iff (by grind)).mpr hw
      grind
    · have hs : 0 < shockTime w :=
        (shockTime_pos_iff (by grind)).mpr hw
      grind
    · have hs : 0 < shockTime w :=
        (shockTime_pos_iff (by grind)).mpr hw
      have hdpos : 0 < denomAt w (shockTime w / 2) := by
        rw [denomAt_pos_iff_before_shock hw]; grind
      have hamp := (profile_amplifies hw (by grind)
        hdpos).2.1
      grind
    · have hs : 0 < shockTime w :=
        (shockTime_pos_iff (by grind)).mpr hw
      have hdpos : 0 < denomAt w (shockTime w / 2) := by
        rw [denomAt_pos_iff_before_shock hw]; grind
      exact (profile_amplifies hw (by grind) hdpos).1

/-- Main: characteristic crossing and order reversal.
Under compression `u2 < u1` from `x1 < x2`, the two
characteristics meet at the positive crossing time,
preserve order before it, and reverse order after it,
with separation growing linearly. When the carried
values have slope `w = (u2 - u1) / (x2 - x1)`, the
crossing time is exactly `shockTime w`: the gradient
shock and the characteristic crossing are one event. -/
theorem characteristic_crossing_order {x1 x2 u1 u2 : Rat}
    (hx : x1 < x2) (hu : u2 < u1) :
    0 < crossTime x1 x2 u1 u2
      ∧ charPos x1 u1 (crossTime x1 x2 u1 u2)
          = charPos x2 u2 (crossTime x1 x2 u1 u2)
      ∧ (∀ t : Rat, t < crossTime x1 x2 u1 u2 →
          charPos x1 u1 t < charPos x2 u2 t)
      ∧ (∀ t : Rat, crossTime x1 x2 u1 u2 < t →
          charPos x2 u2 t < charPos x1 u1 t)
      ∧ crossTime x1 x2 u1 u2
          = shockTime (slope (x2 - x1) u1 u2)
      ∧ slope (x2 - x1) u1 u2 < 0 := by
  have hden : 0 < u1 - u2 := by grind
  have hslope : slope (x2 - x1) u1 u2 < 0 :=
    (slope_neg_iff (by grind)).mpr hu
  refine ⟨?_, ?_, ?_, ?_, ?_, hslope⟩
  · unfold crossTime
    rw [Rat.lt_div_iff hden]; grind
  · unfold charPos crossTime; grind
  · intro t ht
    unfold charPos crossTime at *
    rw [Rat.lt_div_iff hden] at ht
    have h := Rat.mul_pos hden
      (show (0 : Rat) < x2 - x1 - t * (u1 - u2) by grind)
    grind
  · intro t ht
    unfold charPos crossTime at *
    rw [Rat.div_lt_iff hden] at ht
    grind
  · unfold crossTime shockTime slope; grind

/-- Rarefaction characteristics diverge: order is
preserved for all forward time and separation grows.
The crossing formula gives a negative time, in the
past, matching the rarefaction shock time sign. -/
theorem rarefaction_characteristics_diverge
    {x1 x2 u1 u2 : Rat} (hx : x1 < x2) (hu : u1 < u2) :
    crossTime x1 x2 u1 u2 < 0
      ∧ (∀ t : Rat, 0 ≤ t →
          charPos x1 u1 t < charPos x2 u2 t)
      ∧ (∀ t : Rat, 0 < t →
          x2 - x1 < charPos x2 u2 t - charPos x1 u1 t) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold crossTime
    have h1 : (x2 - x1) / (u1 - u2)
        = -((x2 - x1) / (u2 - u1)) := by grind
    rw [h1]
    have h2 : 0 < (x2 - x1) / (u2 - u1) := by
      rw [Rat.lt_div_iff (by grind)]; grind
    grind
  · intro t ht
    unfold charPos
    have h := Rat.mul_nonneg ht
      (show (0 : Rat) ≤ u2 - u1 by grind)
    grind
  · intro t ht
    unfold charPos
    have h := Rat.mul_pos ht
      (show (0 : Rat) < u2 - u1 by grind)
    grind

/-- Main: entropy / obstruction, no smooth
continuation past crossing. At the crossing time the
two characteristics occupy one position carrying two
different values, so no single-valued profile `F` can
assign both: smooth continuation is impossible, not
merely unproved. The formal gradient profile says the
same thing in its own language: its denominator
vanishes at the shock and its sign flips after, from
negative compression gradient to positive formal
value. The Rat value `0` at the shock is a convention
and is named as one. -/
theorem no_smooth_continuation {x1 x2 u1 u2 w : Rat}
    (hx : x1 < x2) (hu : u2 < u1) (hw : w < 0) :
    (¬ ∃ F : Rat -> Rat -> Rat,
        F (crossTime x1 x2 u1 u2)
            (charPos x1 u1 (crossTime x1 x2 u1 u2)) = u1
        ∧ F (crossTime x1 x2 u1 u2)
            (charPos x2 u2 (crossTime x1 x2 u1 u2)) = u2)
      ∧ denomAt w (shockTime w) = 0
      ∧ profileGrad w (shockTime w) = 0
      ∧ (∀ t : Rat, shockTime w < t →
          denomAt w t < 0 ∧ 0 < profileGrad w t)
      ∧ (∀ t : Rat, 0 < t → t < shockTime w →
          profileGrad w t < 0) := by
  have hcross := (characteristic_crossing_order hx hu).2.1
  refine ⟨?_, denomAt_shockTime (by grind), ?_, ?_, ?_⟩
  · rintro ⟨F, h1, h2⟩
    rw [hcross] at h1
    grind
  · unfold profileGrad
    rw [denomAt_shockTime (by grind)]; grind
  · intro t ht
    have hden : denomAt w t < 0 := by
      unfold denomAt shockTime at *
      have heq : (-1 : Rat) / w = 1 / (-w) := by grind
      rw [heq, Rat.div_lt_iff (show (0 : Rat) < -w by grind)]
        at ht
      grind
    refine ⟨hden, ?_⟩
    unfold profileGrad
    have h1 : w / denomAt w t
        = (-w) / (-denomAt w t) := by grind
    rw [h1, Rat.lt_div_iff (by grind)]; grind
  · intro t ht0 ht
    have hd : 0 < denomAt w t :=
      (denomAt_pos_iff_before_shock hw).mpr ht
    exact (profile_amplifies hw ht0 hd).2.1

/-- Main: entropy (Lax) selection. A jump from left
state `a` to right state `b` is an admissible shock
exactly under compression `b < a`, when the left
characteristic speed exceeds the shock speed exceeds
the right speed, so characteristics run into the
shock from both sides. A rarefaction jump `a < b`
reverses both inequalities: characteristics run away,
the jump is entropy-violating as a shock, and the
model spreads it instead. Equal states give the
trivial speed. The shock speed is the flux-jump ratio
whenever the jump is nonzero (Rankine-Hugoniot). -/
theorem entropy_lax_iff (a b : Rat) :
    (b < shockSpeed a b ∧ shockSpeed a b < a ↔ b < a)
      ∧ (a < shockSpeed a b ∧ shockSpeed a b < b
          ↔ a < b)
      ∧ (a = b → shockSpeed a b = a)
      ∧ (a ≠ b → shockSpeed a b
          = (flux b - flux a) / (b - a))
      ∧ (b < a → 0 < a - b)
      ∧ (a < b → ¬ (b < shockSpeed a b
          ∧ shockSpeed a b < a)) := by
  unfold shockSpeed flux
  refine ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩,
    by grind, by grind, by grind, by grind⟩

end

end LeanPool.WaveSteepening
