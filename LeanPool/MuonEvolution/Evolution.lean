/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.MuonEvolution.Basic

/-!
# Muon kappa evolution: closed form and history laws

Candidate model only. Claims only what Lean proves.

The affine step multiplies the deviation from target by
exactly `q`, so the whole history has a closed form:
after `t` steps the deviation is `q ^ t` times the
initial deviation. Everything in this module is that
identity and its consequences for histories: the target
is the unique fixed point away from frozen retention,
evolution composes, two histories forget their initial
difference at exactly the rate `q ^ t`, deviation sign
is preserved at positive retention and can never cross
the target, and at retention in `[0, 1]` deviation is
contracting and antitone in time.

No parameter is derived. `q`, `target`, and `eps` are
declared inputs; `kappa` remains underived. A measured
history that crosses its declared target readout, or
whose deviation ratio between two times is not the
declared power of `q`, falsifies this specified dynamics
or its declared inputs. Background and license
separation are stated in `Basic.lean`: Apache-2.0 Lean
source by Joe Bolle and Kai; Zenodo background records
CC BY 4.0; Greg D. Partin's C19/c19-core MIT, credited
distinctly, not a coauthor, no C19 result used.
-/

namespace LeanPool.MuonEvolution

public section

/-! ## Closed form -/

/-- Deviation form of the closed form: after `t` steps
the deviation from target is `q ^ t` times the initial
deviation. Proved by induction on `t` from the one-step
deviation identity. -/
theorem deviation_evolve (p : Params) (kappa : Rat)
    (t : Nat) :
    evolve p kappa t - p.target =
      p.q ^ t * (kappa - p.target) := by
  induction t with
  | zero => rw [evolve_zero, pow_zero_rat]; grind
  | succ n ih =>
    rw [evolve_succ, step_sub_target, ih, pow_succ_rat]
    grind

/-- **Main 1: closed form of the evolution.** The evolved
coupling is the target plus `q ^ t` times the initial
deviation, for every initial coupling, every declared
parameter set, and every step count. No stability or
sign hypothesis on `q` is needed; contraction is a
separate statement with its own hypotheses. -/
theorem evolve_closed_form (p : Params) (kappa : Rat)
    (t : Nat) :
    evolve p kappa t =
      p.target + p.q ^ t * (kappa - p.target) := by
  have h := deviation_evolve p kappa t
  grind

/-- The evolved readout in closed form: target readout
plus `q ^ t` times the initial readout deviation. -/
theorem shiftAt_closed_form (p : Params) (kappa : Rat)
    (t : Nat) :
    shiftAt p kappa t = targetShift p +
      p.q ^ t * (shiftOf p.eps kappa - targetShift p) := by
  unfold shiftAt targetShift shiftOf
  rw [evolve_closed_form]
  grind

/-- Readout deviation decays by exactly `q ^ t`: the
observable form of the closed form. -/
theorem shiftDeviation_evolve (p : Params) (kappa : Rat)
    (t : Nat) :
    shiftDeviationAt p kappa t =
      p.q ^ t * (shiftOf p.eps kappa - targetShift p) := by
  unfold shiftDeviationAt
  rw [shiftAt_closed_form]
  grind

/-- Coupling deviation, named form. -/
theorem deviationAt_closed_form (p : Params) (kappa : Rat)
    (t : Nat) :
    deviationAt p kappa t =
      p.q ^ t * (kappa - p.target) :=
  deviation_evolve p kappa t

/-- One-step readout change, exact: the readout moves
the fraction `1 - q` of the remaining distance to the
target readout. There is no smaller or larger move
available to this dynamics. -/
theorem shiftAt_succ_sub (p : Params) (kappa : Rat)
    (t : Nat) :
    shiftAt p kappa (t + 1) - shiftAt p kappa t =
      (1 - p.q) * (targetShift p - shiftAt p kappa t) := by
  rw [shiftAt_closed_form, shiftAt_closed_form, pow_succ_rat]
  grind

/-- One-step coupling change, exact: the coupling moves
the fraction `1 - q` of the remaining distance to the
target. -/
theorem evolve_succ_sub (p : Params) (kappa : Rat)
    (t : Nat) :
    evolve p kappa (t + 1) - evolve p kappa t =
      (1 - p.q) * (p.target - evolve p kappa t) := by
  rw [evolve_succ]
  unfold step
  grind

/-! ## Fixed point and degenerate retentions -/

/-- **Main 2: fixed-point characterisation.** Starting
at the target, the coupling and its readout stay at the
target forever; and away from frozen retention `q = 1`,
the target is the *only* coupling fixed by one step.
Attainment of the target readout for all times is
therefore a statement about the target itself, not about
a lucky initial value. -/
theorem fixed_point_evolution (p : Params) :
    (∀ t : Nat, evolve p p.target t = p.target ∧
      shiftAt p p.target t = targetShift p) ∧
    (p.q ≠ 1 → ∀ kappa : Rat, step p kappa = kappa →
      kappa = p.target) := by
  constructor
  · intro t
    constructor
    · rw [evolve_closed_form]; grind
    · unfold shiftAt targetShift
      rw [evolve_closed_form]; grind
  · intro hq kappa hk
    have h := step_sub_target p kappa
    rw [hk] at h
    by_cases hd : kappa - p.target = 0
    · grind
    · exfalso
      apply hq
      have h' : (1 - p.q) * (kappa - p.target) = 0 := by grind
      rcases (by grind : (1 - p.q) = 0 ∨ kappa - p.target = 0)
        with h'' | h''
      · grind
      · exact absurd h'' hd

/-- Frozen retention: at `q = 1` every history is
constant, so no attainment can be achieved by waiting. -/
theorem evolve_q_one {p : Params} (h : p.q = 1)
    (kappa : Rat) (t : Nat) :
    evolve p kappa t = kappa := by
  rw [evolve_closed_form, h, one_pow_rat]
  grind

/-- Instant relaxation: at `q = 0`, one step lands
exactly on the target from any initial coupling, and
stays there. -/
theorem evolve_q_zero {p : Params} (h : p.q = 0)
    (kappa : Rat) (t : Nat) :
    evolve p kappa (t + 1) = p.target := by
  rw [evolve_closed_form, h]
  have hpow : (0 : Rat) ^ (t + 1) = 0 := by
    rw [pow_succ_rat]; grind
  rw [hpow]; grind

/-- At retention `q ≠ 0` the step is injective: distinct
couplings never merge in one step, so the history can be
run backwards uniquely. Merging is exactly the `q = 0`
degeneracy above. -/
theorem step_injective {p : Params} (hq : p.q ≠ 0)
    {a b : Rat} (h : step p a = step p b) : a = b := by
  unfold step at h
  have h' : p.q * (a - b) = 0 := by grind
  rcases (by grind : p.q = 0 ∨ a - b = 0) with h'' | h''
  · exact absurd h'' hq
  · grind

/-- Explicit inverse step at nonzero retention, and it
really inverts: applying it after a step returns the
original coupling. -/
theorem step_inverse {p : Params} (hq : p.q ≠ 0)
    (kappa : Rat) :
    (step p kappa - (1 - p.q) * p.target) / p.q = kappa := by
  unfold step
  grind

/-! ## Composition of histories -/

/-- **Main 3: evolution composes.** Evolving `s` steps
then `t` more is evolving `s + t` steps. Histories can
be restarted at any intermediate readout without
changing the future; this is what makes two-time
falsification statements well-defined. -/
theorem evolve_add (p : Params) (kappa : Rat) (s t : Nat) :
    evolve p (evolve p kappa s) t = evolve p kappa (s + t) := by
  rw [evolve_closed_form, evolve_closed_form,
    evolve_closed_form, pow_add_rat]
  grind

/-- One more step after `t` steps, either way round. -/
theorem evolve_step_commute (p : Params) (kappa : Rat)
    (t : Nat) :
    evolve p (step p kappa) t = step p (evolve p kappa t) := by
  have h1 := evolve_add p kappa 1 t
  have h2 := evolve_add p kappa t 1
  have e1 : evolve p kappa 1 = step p kappa := rfl
  have e2 : (1 + t) = (t + 1) := by grind
  rw [e1] at h1
  rw [e2] at h1
  have e3 : evolve p (evolve p kappa t) 1 =
      step p (evolve p kappa t) := rfl
  rw [e3] at h2
  grind

/-- Readout form of composition. -/
theorem shiftAt_add (p : Params) (kappa : Rat) (s t : Nat) :
    shiftAt p (evolve p kappa s) t =
      shiftAt p kappa (s + t) := by
  unfold shiftAt
  rw [evolve_add]

/-- **Main 4: two histories forget their difference at
exactly rate `q ^ t`.** The difference of evolved
couplings, and of evolved readouts, is `q ^ t` times the
initial difference. Identifiability of the initial
coupling from a late readout therefore degrades by
exactly this factor, no faster and no slower. -/
theorem history_difference (p : Params) (a b : Rat)
    (t : Nat) :
    evolve p a t - evolve p b t = p.q ^ t * (a - b) ∧
    shiftAt p a t - shiftAt p b t =
      p.q ^ t * (shiftOf p.eps a - shiftOf p.eps b) := by
  constructor
  · rw [evolve_closed_form, evolve_closed_form]; grind
  · rw [shiftAt_closed_form, shiftAt_closed_form]; grind

/-- Distinct initial couplings stay distinct at every
step when retention is nonzero: histories do not merge. -/
theorem evolve_injective {p : Params} (hq : p.q ≠ 0)
    {a b : Rat} (t : Nat)
    (h : evolve p a t = evolve p b t) : a = b := by
  have hd := (history_difference p a b t).1
  rw [h] at hd
  have hpow := pow_ne_zero_rat hq t
  have h' : p.q ^ t * (a - b) = 0 := by grind
  rcases (by grind : p.q ^ t = 0 ∨ a - b = 0) with h'' | h''
  · exact absurd h'' hpow
  · grind

/-! ## Contraction, sign, and no crossing -/

/-- **Main 5: contraction bound.** At retention in
`[0, 1]`, the absolute deviation of the evolved coupling
and of the evolved readout is exactly `q ^ t` times the
initial absolute deviation, hence never exceeds it, and
is antitone in time. The bound is an equality before it
is an inequality: there is no slack to hide in. -/
theorem contraction_bound {p : Params} (h0 : 0 ≤ p.q)
    (h1 : p.q ≤ 1) (kappa : Rat) (t : Nat) :
    absRat (deviationAt p kappa t) =
      p.q ^ t * absRat (kappa - p.target) ∧
    absRat (deviationAt p kappa t) ≤
      absRat (kappa - p.target) ∧
    absRat (shiftDeviationAt p kappa t) =
      p.q ^ t * absRat (shiftOf p.eps kappa - targetShift p) ∧
    (∀ s : Nat, t ≤ s →
      absRat (deviationAt p kappa s) ≤
        absRat (deviationAt p kappa t)) := by
  have hpow_nn := pow_nonneg_rat h0 t
  have hpow_le := pow_le_one_rat h0 h1 t
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [deviationAt_closed_form, absRat_mul,
      absRat_of_nonneg hpow_nn]
  · rw [deviationAt_closed_form, absRat_mul,
      absRat_of_nonneg hpow_nn]
    have h := Rat.mul_le_mul_of_nonneg_right hpow_le
      (absRat_nonneg (kappa - p.target))
    grind
  · rw [shiftDeviation_evolve, absRat_mul,
      absRat_of_nonneg hpow_nn]
  · intro s hts
    rw [deviationAt_closed_form, deviationAt_closed_form,
      absRat_mul, absRat_mul,
      absRat_of_nonneg (pow_nonneg_rat h0 s),
      absRat_of_nonneg hpow_nn]
    exact Rat.mul_le_mul_of_nonneg_right
      (pow_antitone_rat h0 h1 hts)
      (absRat_nonneg (kappa - p.target))

/-- Sign preservation at positive retention: the evolved
deviation has the sign of the initial deviation, at
every step. The history approaches the target from one
side only. -/
theorem deviation_sign_preserved {p : Params} (hq : 0 < p.q)
    (kappa : Rat) (t : Nat) :
    (0 < kappa - p.target →
      0 < deviationAt p kappa t) ∧
    (kappa - p.target < 0 →
      deviationAt p kappa t < 0) ∧
    (kappa = p.target → deviationAt p kappa t = 0) := by
  rw [deviationAt_closed_form]
  have hpow := pow_pos_rat hq t
  refine ⟨fun h => Rat.mul_pos hpow h, fun h => ?_,
    fun h => by rw [h]; grind⟩
  have := Rat.mul_pos hpow (show 0 < -(kappa - p.target)
    by grind)
  grind

/-- No crossing: at positive retention, a history that
starts above the target readout stays above it, and one
that starts below stays below. A measured crossing of
the declared target readout kills the specified dynamics
or its declared target. -/
theorem shift_no_crossing {p : Params} (hq : 0 < p.q)
    (kappa : Rat) (t : Nat) :
    (targetShift p < shiftOf p.eps kappa →
      targetShift p < shiftAt p kappa t) ∧
    (shiftOf p.eps kappa < targetShift p →
      shiftAt p kappa t < targetShift p) := by
  have h := shiftDeviation_evolve p kappa t
  have hpow := pow_pos_rat hq t
  unfold shiftDeviationAt at h
  constructor
  · intro hlt
    have hpos : 0 < p.q ^ t *
        (shiftOf p.eps kappa - targetShift p) :=
      Rat.mul_pos hpow (by grind)
    grind
  · intro hlt
    have hneg : p.q ^ t *
        (shiftOf p.eps kappa - targetShift p) < 0 := by
      have := Rat.mul_pos hpow
        (show 0 < -(shiftOf p.eps kappa - targetShift p)
          by grind)
      grind
    grind

/-- Monotone approach at retention in `[0, 1]`: a
history above target decreases step by step, a history
below target increases step by step. No oscillation is
available to this dynamics at nonnegative retention. -/
theorem monotone_approach {p : Params} (_h0 : 0 ≤ p.q)
    (h1 : p.q ≤ 1) (kappa : Rat) (t : Nat) :
    (p.target ≤ evolve p kappa t →
      evolve p kappa (t + 1) ≤ evolve p kappa t) ∧
    (evolve p kappa t ≤ p.target →
      evolve p kappa t ≤ evolve p kappa (t + 1)) := by
  have h := evolve_succ_sub p kappa t
  constructor <;> intro hle
  · have hnn : 0 ≤ (1 - p.q) *
        (evolve p kappa t - p.target) :=
      Rat.mul_nonneg (by grind) (by grind)
    grind
  · have hnn : 0 ≤ (1 - p.q) *
        (p.target - evolve p kappa t) :=
      Rat.mul_nonneg (by grind) (by grind)
    grind

/-- The evolved coupling stays on the segment between
initial coupling and target at retention in `[0, 1]`:
it is a convex combination, with weights `q ^ t` and
`1 - q ^ t`. -/
theorem evolve_between {p : Params} (h0 : 0 ≤ p.q)
    (h1 : p.q ≤ 1) (kappa : Rat) (t : Nat) :
    evolve p kappa t =
        p.q ^ t * kappa + (1 - p.q ^ t) * p.target ∧
    (kappa ≤ p.target →
      kappa ≤ evolve p kappa t ∧
        evolve p kappa t ≤ p.target) ∧
    (p.target ≤ kappa →
      p.target ≤ evolve p kappa t ∧
        evolve p kappa t ≤ kappa) := by
  have hpow_nn := pow_nonneg_rat h0 t
  have hpow_le := pow_le_one_rat h0 h1 t
  refine ⟨by rw [evolve_closed_form]; grind, fun h => ?_,
    fun h => ?_⟩ <;>
    rw [evolve_closed_form] <;> constructor
  · have hnn : 0 ≤ (1 - p.q ^ t) * (p.target - kappa) :=
      Rat.mul_nonneg (by grind) (by grind)
    grind
  · have hnn : 0 ≤ p.q ^ t * (p.target - kappa) :=
      Rat.mul_nonneg hpow_nn (by grind)
    grind
  · have hnn : 0 ≤ p.q ^ t * (kappa - p.target) :=
      Rat.mul_nonneg hpow_nn (by grind)
    grind
  · have hnn : 0 ≤ (1 - p.q ^ t) * (kappa - p.target) :=
      Rat.mul_nonneg (by grind) (by grind)
    grind

/-- Two-time deviation ratio, exact: deviation at time
`s + t` is `q ^ t` times deviation at time `s`, for both
coupling and readout. This is the sharpest two-time
prediction of the specified dynamics. -/
theorem two_time_deviation (p : Params) (kappa : Rat)
    (s t : Nat) :
    deviationAt p kappa (s + t) =
        p.q ^ t * deviationAt p kappa s ∧
    shiftDeviationAt p kappa (s + t) =
        p.q ^ t * shiftDeviationAt p kappa s := by
  constructor
  · rw [deviationAt_closed_form, deviationAt_closed_form,
      pow_add_rat]
    grind
  · rw [shiftDeviation_evolve, shiftDeviation_evolve,
      pow_add_rat]
    grind

/-- Concrete witness, computed exactly: retention `1/2`,
target `1/5`, amplitude `1/25`, initial coupling `1`.
After two steps the coupling is `2/5` and the readout is
`6931 * 2 / 125`. A hand-checkable anchor for the closed
form. -/
theorem concrete_witness :
    evolve ⟨1 / 2, 1 / 5, 1 / 25⟩ 1 2 = 2 / 5 ∧
    shiftAt ⟨1 / 2, 1 / 5, 1 / 25⟩ 1 2 = 13862 / 125 := by
  unfold shiftAt shiftOf hvp
  rw [evolve_closed_form]
  constructor <;> grind

end

end LeanPool.MuonEvolution
