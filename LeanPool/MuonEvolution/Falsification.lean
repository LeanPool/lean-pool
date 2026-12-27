/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.MuonEvolution.Basic
public import LeanPool.MuonEvolution.Evolution
public import LeanPool.MuonEvolution.Attainment
public import LeanPool.MuonEvolution.Residual

/-!
# Muon kappa evolution: falsification criteria

Candidate model only. Claims only what Lean proves.

A specified dynamics earns its keep by stating what
would kill it. For the affine relaxation of `kappa`
toward a declared target, with readout
`kappa * 6931 * eps`, the kill criteria are exact:
readout thresholds are if-and-only-if statements on the
initial coupling with no slack; the one-step readout
jump is exactly the fraction `1 - q` of the remaining
distance to the target readout, so a larger observed
jump, a jump away from the target, or a crossing of the
target readout each falsify the specified dynamics or
its declared inputs; the deviation ratio between two
times is exactly the declared power of `q`; and a
history relaxing toward `kappa = 1` can never come down
to the residual. There is no fitted parameter to absorb
a violation, because retention, target, and amplitude
are named in every statement.

`kappa` remains underived throughout. These are
criteria on histories *given* declared inputs, not a
derivation of the coupling and not a claim that nature
relaxes this way. Background and license separation are
in `Basic.lean`.
-/

namespace LeanPool.MuonEvolution

public section

/-! ## Sharp thresholds -/

/-- **Main 13: sharp readout threshold.** At positive
amplitude and positive retention, the evolved readout at
step `t` is at most `R` if and only if the initial
coupling is at most the explicit threshold
`target + (kappaFor eps R - target) / q ^ t`. Both
directions are exact: a readout above `R` forces an
initial coupling above the threshold, and an initial
coupling at or below it cannot read above `R`. -/
theorem readout_threshold_iff {p : Params} (he : 0 < p.eps)
    (hq : 0 < p.q) (kappa R : Rat) (t : Nat) :
    shiftAt p kappa t ≤ R ↔
      kappa ≤ p.target +
        (kappaFor p.eps R - p.target) / p.q ^ t := by
  have hpow := pow_pos_rat hq t
  have hscale : (0 : Rat) < hvp * p.eps := by
    unfold hvp
    exact Rat.mul_pos (by grind) he
  have hshift : shiftAt p kappa t - R =
      (evolve p kappa t - kappaFor p.eps R) *
        (hvp * p.eps) := by
    unfold shiftAt shiftOf
    have h1 : shiftOf p.eps (kappaFor p.eps R) = R :=
      shiftOf_kappaFor (by grind)
    unfold shiftOf at h1
    grind
  have hev : evolve p kappa t - kappaFor p.eps R =
      p.q ^ t * (kappa - (p.target +
        (kappaFor p.eps R - p.target) / p.q ^ t)) := by
    rw [evolve_closed_form]
    have hne : p.q ^ t ≠ 0 := by grind
    generalize p.q ^ t = u at *
    grind
  constructor
  · intro h
    by_cases hle : kappa ≤ p.target +
        (kappaFor p.eps R - p.target) / p.q ^ t
    · exact hle
    · exfalso
      have hpos : 0 < evolve p kappa t -
          kappaFor p.eps R := by
        rw [hev]
        exact Rat.mul_pos hpow (by grind)
      have hpos2 : 0 < shiftAt p kappa t - R := by
        rw [hshift]
        exact Rat.mul_pos hpos hscale
      grind
  · intro h
    have hnonpos : evolve p kappa t -
        kappaFor p.eps R ≤ 0 := by
      rw [hev]
      have hmul := Rat.mul_le_mul_of_nonneg_left
        (show kappa - (p.target +
          (kappaFor p.eps R - p.target) / p.q ^ t) ≤ 0
          by grind) (show (0 : Rat) ≤ p.q ^ t by grind)
      grind
    have hnonpos2 : shiftAt p kappa t - R ≤ 0 := by
      rw [hshift]
      have hmul := Rat.mul_le_mul_of_nonneg_right hnonpos
        (show (0 : Rat) ≤ hvp * p.eps by grind)
      grind
    grind

/-- Residual threshold form: evolved readout at most
`38` iff initial coupling at most the constructed
attaining coupling. The attainment construction is
therefore also the exact boundary of the sub-residual
region. -/
theorem residual_threshold_iff {p : Params}
    (he : 0 < p.eps) (hq : 0 < p.q) (kappa : Rat)
    (t : Nat) :
    shiftAt p kappa t ≤ residual ↔
      kappa ≤ p.target +
        (kappaFor p.eps residual - p.target) / p.q ^ t :=
  readout_threshold_iff he hq kappa residual t

/-- Strict threshold form: evolved readout strictly
below `R` iff initial coupling strictly below the same
threshold. No boundary case is left ambiguous. -/
theorem readout_strict_threshold_iff {p : Params}
    (he : 0 < p.eps) (hq : 0 < p.q) (kappa R : Rat)
    (t : Nat) :
    shiftAt p kappa t < R ↔
      kappa < p.target +
        (kappaFor p.eps R - p.target) / p.q ^ t := by
  have hle := readout_threshold_iff he hq kappa R t
  have heq : shiftAt p kappa t = R ↔
      kappa = p.target +
        (kappaFor p.eps R - p.target) / p.q ^ t :=
    ((readout_attainment_iff (by grind) kappa R t).2
      (by grind))
  constructor <;> intro h <;> grind

/-! ## Jump criteria -/

/-- **Main 14: one-step jump, exact and falsifying.**
The absolute one-step readout jump at step `t` equals
`|1 - q|` times the absolute remaining distance to the
target readout. At retention in `[0, 1]` the jump is at
most that distance, is directed toward the target
readout, and never crosses it. An observed jump larger
than the remaining distance, away from the target, or
across it kills the specified dynamics or its declared
target and retention. -/
theorem jump_falsification {p : Params} (h0 : 0 ≤ p.q)
    (h1 : p.q ≤ 1) (kappa : Rat) (t : Nat) :
    absRat (shiftAt p kappa (t + 1) - shiftAt p kappa t) =
        (1 - p.q) *
          absRat (targetShift p - shiftAt p kappa t) ∧
    absRat (shiftAt p kappa (t + 1) - shiftAt p kappa t) ≤
        absRat (targetShift p - shiftAt p kappa t) ∧
    (shiftAt p kappa t ≤ targetShift p →
      shiftAt p kappa t ≤ shiftAt p kappa (t + 1) ∧
        shiftAt p kappa (t + 1) ≤ targetShift p) ∧
    (targetShift p ≤ shiftAt p kappa t →
      targetShift p ≤ shiftAt p kappa (t + 1) ∧
        shiftAt p kappa (t + 1) ≤ shiftAt p kappa t) := by
  have hjump := shiftAt_succ_sub p kappa t
  refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
  · rw [hjump, absRat_mul,
      absRat_of_nonneg (x := 1 - p.q) (by grind)]
  · rw [hjump, absRat_mul,
      absRat_of_nonneg (x := 1 - p.q) (by grind)]
    have h := Rat.mul_le_mul_of_nonneg_right
      (show 1 - p.q ≤ 1 by grind)
      (absRat_nonneg (targetShift p - shiftAt p kappa t))
    grind
  · have hdev : shiftAt p kappa (t + 1) - targetShift p =
        p.q * (shiftAt p kappa t - targetShift p) := by
      have h2 := (two_time_deviation p kappa t 1).2
      unfold shiftDeviationAt at h2
      have e : t + 1 = t + 1 := rfl
      grind
    constructor
    · have hnn : 0 ≤ (1 - p.q) *
          (targetShift p - shiftAt p kappa t) :=
        Rat.mul_nonneg (by grind) (by grind)
      grind
    · have hmul := Rat.mul_le_mul_of_nonneg_left
        (show shiftAt p kappa t - targetShift p ≤ 0 by grind)
        h0
      grind
  · have hdev : shiftAt p kappa (t + 1) - targetShift p =
        p.q * (shiftAt p kappa t - targetShift p) := by
      have h2 := (two_time_deviation p kappa t 1).2
      unfold shiftDeviationAt at h2
      grind
    constructor
    · have hmul := Rat.mul_le_mul_of_nonneg_left
        (show 0 ≤ shiftAt p kappa t - targetShift p by grind)
        h0
      grind
    · have hnn : 0 ≤ (1 - p.q) *
          (shiftAt p kappa t - targetShift p) :=
        Rat.mul_nonneg (by grind) (by grind)
      grind

/-- Two-time ratio criterion: readout deviation at time
`s + t` is exactly `q ^ t` times readout deviation at
time `s`. A measured pair of deviations whose ratio is
not the declared power of `q` — in particular a sign
change at positive retention, or growth at retention in
`[0, 1]` — falsifies the specified dynamics. -/
theorem two_time_ratio_criterion {p : Params}
    (h0 : 0 ≤ p.q) (h1 : p.q ≤ 1) (kappa : Rat)
    (s t : Nat) :
    shiftDeviationAt p kappa (s + t) =
        p.q ^ t * shiftDeviationAt p kappa s ∧
    absRat (shiftDeviationAt p kappa (s + t)) ≤
        absRat (shiftDeviationAt p kappa s) ∧
    (0 < p.q → 0 < shiftDeviationAt p kappa s →
      0 < shiftDeviationAt p kappa (s + t)) ∧
    (0 < p.q → shiftDeviationAt p kappa s < 0 →
      shiftDeviationAt p kappa (s + t) < 0) := by
  have h := (two_time_deviation p kappa s t).2
  refine ⟨h, ?_, fun hq hpos => ?_, fun hq hneg => ?_⟩
  · rw [h, absRat_mul,
      absRat_of_nonneg (x := p.q ^ t)
        (pow_nonneg_rat h0 t)]
    have hmul := Rat.mul_le_mul_of_nonneg_right
      (pow_le_one_rat h0 h1 t)
      (absRat_nonneg (shiftDeviationAt p kappa s))
    grind
  · rw [h]
    exact Rat.mul_pos (pow_pos_rat hq t) hpos
  · rw [h]
    have := Rat.mul_pos (pow_pos_rat hq t)
      (show 0 < -shiftDeviationAt p kappa s by grind)
    grind

/-- Wrong-sign readout is impossible from a nonnegative
history at positive amplitude and nonnegative retention
toward a nonnegative target: the evolved coupling stays
nonnegative, so the readout cannot go negative. A
negative readout kills one of those declared signs. -/
theorem wrong_sign_impossible {p : Params}
    (h0 : 0 ≤ p.q) (h1 : p.q ≤ 1) (htarget : 0 ≤ p.target)
    (he : 0 < p.eps) {kappa : Rat} (hk : 0 ≤ kappa)
    (t : Nat) :
    0 ≤ evolve p kappa t ∧ 0 ≤ shiftAt p kappa t := by
  have hbetween := evolve_between h0 h1 kappa t
  have hev : 0 ≤ evolve p kappa t := by
    rw [hbetween.1]
    have h1' : 0 ≤ p.q ^ t * kappa :=
      Rat.mul_nonneg (pow_nonneg_rat h0 t) hk
    have h2' : 0 ≤ (1 - p.q ^ t) * p.target :=
      Rat.mul_nonneg (by
        have := pow_le_one_rat h0 h1 t; grind) htarget
    grind
  refine ⟨hev, ?_⟩
  unfold shiftAt shiftOf hvp
  exact Rat.mul_nonneg
    (Rat.mul_nonneg hev (by grind)) (by grind)

/-- Relaxation toward `kappa = 1` never comes down to the
residual from above: if the target is `1`, the initial
coupling is at least `1`, retention is in `[0, 1]`, and
amplitude is in the declared box, the readout stays at
or above `6931/50` at every step. The overshoot is a
property of the whole history, not of one frozen value. -/
theorem kappa_one_target_never_residual {p : Params}
    (htarget : p.target = 1) (h0 : 0 ≤ p.q) (h1 : p.q ≤ 1)
    (hlo : epsLo ≤ p.eps) (_hhi : p.eps ≤ epsHi)
    {kappa : Rat} (hk : 1 ≤ kappa) (t : Nat) :
    1 ≤ evolve p kappa t ∧
    6931 / 50 ≤ shiftAt p kappa t ∧
    residual < shiftAt p kappa t := by
  have hbetween := evolve_between h0 h1 kappa t
  have hev : 1 ≤ evolve p kappa t := by
    have h := (hbetween.2.2 (by rw [htarget]; exact hk)).1
    rw [htarget] at h
    exact h
  have hlo' : (1 : Rat) / 50 ≤ p.eps := hlo
  have hr : residual = 38 := rfl
  refine ⟨hev, ?_, ?_⟩ <;>
    (try simp only [hr]) <;> unfold shiftAt shiftOf hvp <;>
    have hmul := Rat.mul_le_mul_of_nonneg_right hev
      (show (0 : Rat) ≤ 6931 * p.eps by grind) <;> grind

/-- Future-residual ceiling, evolution form: if at some
step the evolved readout is at most `10` (in units of
`10^-11`) at amplitude at least `2%`, then the evolved
coupling at that step is at most `500/6931`, hence below
`1/10`. A future small residual forces a small evolved
coupling at the time it is read, whatever the history
was. -/
theorem future_residual_ceiling {p : Params}
    (hlo : epsLo ≤ p.eps) {kappa : Rat} {t : Nat}
    (_hk : 0 ≤ evolve p kappa t)
    (h : shiftAt p kappa t ≤ 10) :
    evolve p kappa t ≤ 500 / 6931 ∧
    evolve p kappa t < 1 / 10 := by
  have hlo' : (1 : Rat) / 50 ≤ p.eps := hlo
  unfold shiftAt shiftOf hvp at h
  have hepos : 0 < p.eps := by grind
  have hbound : evolve p kappa t * (6931 * p.eps) ≤ 10 := by
    have heq : evolve p kappa t * (6931 * p.eps) =
        evolve p kappa t * 6931 * p.eps := by
      generalize evolve p kappa t = k
      grind
    grind
  constructor
  · by_cases hle : evolve p kappa t ≤ 500 / 6931
    · exact hle
    · exfalso
      have hmul := Rat.mul_lt_mul_of_pos_right
        (show (500 : Rat) / 6931 < evolve p kappa t by grind)
        (show (0 : Rat) < 6931 * p.eps by grind)
      have heq : (500 : Rat) / 6931 * (6931 * p.eps) =
          500 * p.eps := by grind
      grind
  · by_cases hle : evolve p kappa t < 1 / 10
    · exact hle
    · exfalso
      have hmul := Rat.mul_le_mul_of_nonneg_right
        (show (1 : Rat) / 10 ≤ evolve p kappa t by grind)
        (show (0 : Rat) ≤ 6931 * p.eps by grind)
      have heq : (1 : Rat) / 10 * (6931 * p.eps) =
          6931 * p.eps / 10 := by grind
      have hge : (10 : Rat) < 6931 * p.eps / 10 := by grind
      grind

/-! ## Capstone -/

/-- **Main 15: capstone.** For declared parameters with
retention in `(0, 1]`, positive amplitude in the declared
box, and any prescribed step `t`: the evolution has the
exact closed form; the exhibited initial coupling attains
readout exactly the residual `38` at step `t`; attainment
at step `t` is characterised exactly and its initial
coupling is unique; a driven history from a different
initial coupling also attains `38`, so one readout cannot
identify the mechanism; deviation contracts by exactly
`q ^ t` and never crosses the target readout; the
one-step jump is exactly the fraction `1 - q` of the
remaining distance; residual and gap attainments from
the box are disjoint; and the `kappa = 1` history
overshoots the residual at every step. Candidate model
only: `kappa`, retention, target, and amplitude are
declared inputs, none derived. -/
theorem capstone_muon_evolution {p : Params}
    (hq0 : 0 < p.q) (hq1 : p.q ≤ 1) (he : 0 < p.eps)
    (hlo : epsLo ≤ p.eps) (hhi : p.eps ≤ epsHi)
    (kappa : Rat) (t : Nat) :
    (∀ k : Rat, evolve p k t =
      p.target + p.q ^ t * (k - p.target)) ∧
    (∃ kappa0 : Rat,
      kappa0 = p.target +
        (kappaFor p.eps residual - p.target) / p.q ^ t ∧
      shiftAt p kappa0 t = residual) ∧
    (shiftAt p kappa t = residual ↔
      kappa = p.target +
        (kappaFor p.eps residual - p.target) / p.q ^ t) ∧
    (absRat (deviationAt p kappa t) =
      p.q ^ t * absRat (kappa - p.target)) ∧
    (absRat (shiftAt p kappa (t + 1) - shiftAt p kappa t) =
      (1 - p.q) *
        absRat (targetShift p - shiftAt p kappa t)) ∧
    (shiftAt p kappa t ≤ residual ↔
      kappa ≤ p.target +
        (kappaFor p.eps residual - p.target) / p.q ^ t) ∧
    (∀ s : Nat, shiftAt ⟨p.q, 1, p.eps⟩ 1 s ≠ residual ∧
      residual < shiftAt ⟨p.q, 1, p.eps⟩ 1 s) := by
  obtain ⟨kappa0, hk0, hshift, _hev⟩ :=
    residual_attainment_construction (p := p) (by grind)
      (by grind) t
  refine ⟨fun k => evolve_closed_form p k t,
    ⟨kappa0, hk0, hshift⟩,
    ((residual_attainment_iff (by grind) kappa t).2
      (by grind)),
    (contraction_bound (by grind) hq1 kappa t).1,
    (jump_falsification (by grind) hq1 kappa t).1,
    residual_threshold_iff he hq0 kappa t, fun s => ?_⟩
  have h := kappa_one_evolution_overshoot
    (p := ⟨p.q, 1, p.eps⟩) rfl hlo hhi s
  have hlt := h.2.2.2.1
  refine ⟨?_, hlt⟩
  intro heq
  rw [heq] at hlt
  grind

end

end LeanPool.MuonEvolution
