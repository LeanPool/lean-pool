/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.MuonEvolution.Basic
public import LeanPool.MuonEvolution.Evolution

/-!
# Muon kappa evolution: residual attainment

Candidate model only. Claims only what Lean proves.

Attainment is the question the static readout could not
ask: which histories *reach* the declared residual `38`
(in units of `10^-11`), at which step, and by what
explicit construction? This module answers it exactly.
At nonzero amplitude, the evolved readout at step `t`
equals `38` if and only if the evolved coupling equals
`kappaFor eps 38`, if and only if the initial coupling
equals one explicit value built from the target, the
retention power, and `kappaFor eps 38`. That value is
exhibited, so attainment is a construction, not an
existence appeal. A constant driven deposit attains the
same residual from an arbitrary initial coupling, with
the deposit given by an explicit formula, and the two
attaining histories are genuinely different. Attainment
at every step, by contrast, forces the target readout
itself to be `38`.

None of this derives `kappa`. The attaining initial
coupling is the value attainment *would require* given
the declared retention, target, and amplitude; whether
nature supplies it is exactly the open question, and the
falsification module states what a measured history
would have to show to kill the specified dynamics.
Background and license separation are in `Basic.lean`.
-/

namespace LeanPool.MuonEvolution

public section

/-! ## Attainment characterised exactly -/

/-- General readout attainment, characterised: at nonzero
amplitude, the evolved readout at step `t` equals `R`
iff the evolved coupling is `kappaFor eps R`, iff the
initial coupling is the explicit preimage
`target + (kappaFor eps R - target) / q ^ t` (the second
equivalence needs nonzero retention power, stated as
`q ≠ 0`). -/
theorem readout_attainment_iff {p : Params} (he : p.eps ≠ 0)
    (kappa R : Rat) (t : Nat) :
    (shiftAt p kappa t = R ↔
      evolve p kappa t = kappaFor p.eps R) ∧
    (p.q ≠ 0 →
      (shiftAt p kappa t = R ↔
        kappa = p.target +
          (kappaFor p.eps R - p.target) / p.q ^ t)) := by
  constructor
  · constructor
    · intro h
      exact kappa_eq_kappaFor_of_shiftOf he h
    · intro h
      unfold shiftAt
      rw [h]
      exact shiftOf_kappaFor he
  · intro hq
    have hpow := pow_ne_zero_rat hq t
    constructor
    · intro h
      have hk : evolve p kappa t = kappaFor p.eps R :=
        kappa_eq_kappaFor_of_shiftOf he h
      rw [evolve_closed_form] at hk
      grind
    · intro h
      unfold shiftAt
      rw [evolve_closed_form, h]
      have hgoal : p.target + p.q ^ t *
          (p.target + (kappaFor p.eps R - p.target) / p.q ^ t
            - p.target) = kappaFor p.eps R := by grind
      rw [hgoal]
      exact shiftOf_kappaFor he

/-- **Main 6: residual attainment, characterised
exactly.** The evolved readout at step `t` equals the
declared residual `38` iff the evolved coupling equals
`kappaFor eps 38`, and (at nonzero retention) iff the
initial coupling is the one explicit value
`target + (kappaFor eps 38 - target) / q ^ t`. No other
history attains the residual at step `t`, and that one
does. -/
theorem residual_attainment_iff {p : Params}
    (he : p.eps ≠ 0) (kappa : Rat) (t : Nat) :
    (shiftAt p kappa t = residual ↔
      evolve p kappa t = kappaFor p.eps residual) ∧
    (p.q ≠ 0 →
      (shiftAt p kappa t = residual ↔
        kappa = p.target +
          (kappaFor p.eps residual - p.target) / p.q ^ t)) :=
  readout_attainment_iff he kappa residual t

/-- **Main 7: residual attainment by explicit
construction.** At nonzero amplitude and nonzero
retention, the exhibited initial coupling
`target + (kappaFor eps 38 - target) / q ^ t` evolves to
readout exactly `38` at step `t`, for every prescribed
step count `t`. Attainment is constructed, not merely
asserted to exist; the formula is part of the statement
so the required initial coupling can be inspected
against any proposed derivation of `kappa`. -/
theorem residual_attainment_construction {p : Params}
    (he : p.eps ≠ 0) (hq : p.q ≠ 0) (t : Nat) :
    ∃ kappa0 : Rat,
      kappa0 = p.target +
        (kappaFor p.eps residual - p.target) / p.q ^ t ∧
      shiftAt p kappa0 t = residual ∧
      evolve p kappa0 t = kappaFor p.eps residual := by
  refine ⟨p.target +
    (kappaFor p.eps residual - p.target) / p.q ^ t,
    rfl, ?_, ?_⟩
  · exact ((residual_attainment_iff he _ t).2 hq).2 rfl
  · exact ((residual_attainment_iff he _ t).1).1
      (((residual_attainment_iff he _ t).2 hq).2 rfl)

/-- Attainment initial coupling is unique at nonzero
retention: two histories attaining the residual at the
same step started at the same coupling. Nonuniqueness
must therefore come from a different mechanism — driving,
or a different amplitude — never from a second initial
coupling. -/
theorem attainment_initial_unique {p : Params}
    (he : p.eps ≠ 0) (hq : p.q ≠ 0) {a b : Rat} (t : Nat)
    (ha : shiftAt p a t = residual)
    (hb : shiftAt p b t = residual) : a = b := by
  have h1 := ((residual_attainment_iff he a t).2 hq).1 ha
  have h2 := ((residual_attainment_iff he b t).2 hq).1 hb
  grind

/-- Attainment at every step forces the target readout:
if one history reads `38` at steps `0` and `1` and
retention is not frozen, then the target readout is `38`
and the history started at the attaining coupling.
Permanent attainment is a property of the target, not of
the transient. -/
theorem attainment_all_steps {p : Params} (he : p.eps ≠ 0)
    (hq : p.q ≠ 1) {kappa : Rat}
    (h0 : shiftAt p kappa 0 = residual)
    (h1 : shiftAt p kappa 1 = residual) :
    targetShift p = residual ∧
    kappa = kappaFor p.eps residual := by
  have hk : kappa = kappaFor p.eps residual :=
    kappa_eq_kappaFor_of_shiftOf he h0
  have hstep : evolve p kappa 1 = kappaFor p.eps residual :=
    ((residual_attainment_iff he kappa 1).1).1 h1
  have hfix : step p kappa = kappa := hstep.trans hk.symm
  have htarget : kappa = p.target := by
    have h := (fixed_point_evolution p).2 hq kappa hfix
    exact h
  constructor
  · unfold targetShift
    rw [← htarget, hk]
    exact shiftOf_kappaFor he
  · exact hk

/-- Attainment is transient away from the target: if a
history attains `38` at step `t`, the target readout is
not `38`, and retention is neither `0` nor `1`, then it
does not attain `38` at step `t + 1`. The residual is
crossed at most once, at the constructed step. -/
theorem attainment_transient {p : Params} (he : p.eps ≠ 0)
    (_hq0 : p.q ≠ 0) (hq1 : p.q ≠ 1)
    (htarget : targetShift p ≠ residual) {kappa : Rat}
    {t : Nat} (h : shiftAt p kappa t = residual) :
    shiftAt p kappa (t + 1) ≠ residual := by
  intro hnext
  have hk : evolve p kappa t = kappaFor p.eps residual :=
    ((residual_attainment_iff he kappa t).1).1 h
  have hk1 : evolve p kappa (t + 1) =
      kappaFor p.eps residual :=
    ((residual_attainment_iff he kappa (t + 1)).1).1 hnext
  rw [evolve_succ, hk] at hk1
  have hfix : step p (kappaFor p.eps residual) =
      kappaFor p.eps residual := hk1
  have htargetk : kappaFor p.eps residual = p.target :=
    (fixed_point_evolution p).2 hq1 _ hfix
  apply htarget
  unfold targetShift
  rw [← htargetk]
  exact shiftOf_kappaFor he

/-! ## Driven attainment -/

/-- Closed form of the driven evolution: retention power
times the initial coupling plus the geometric weight
times the constant deposit. -/
theorem driven_closed_form (p : Params) (G kappa : Rat)
    (t : Nat) :
    drivenEvolve p G kappa t =
      p.q ^ t * kappa + geom p.q t * G := by
  induction t with
  | zero =>
    rw [drivenEvolve_zero, pow_zero_rat, geom_zero]; grind
  | succ n ih =>
    rw [drivenEvolve_succ, ih]
    unfold drivenStep
    rw [geom_succ, pow_succ_rat]
    have hgeom := geom_step_identity p.q n
    have hmul : (p.q * geom p.q n + 1) * G =
        (geom p.q n + p.q ^ n) * G := by rw [hgeom]
    grind

/-- The undriven history is the driven history with
deposit `(1 - q) * target`, at every step. -/
theorem evolve_eq_driven (p : Params) (kappa : Rat)
    (t : Nat) :
    evolve p kappa t =
      drivenEvolve p ((1 - p.q) * p.target) kappa t := by
  induction t with
  | zero => rfl
  | succ n ih =>
    rw [evolve_succ, drivenEvolve_succ, ← ih,
      step_eq_drivenStep]

/-- Driven readout attainment, characterised: at nonzero
amplitude and nonzero geometric weight, the driven
readout at step `t` equals `R` iff the deposit is the
explicit value `(kappaFor eps R - q ^ t * kappa) /
geom q t`. -/
theorem driven_attainment_iff {p : Params} (he : p.eps ≠ 0)
    (G kappa R : Rat) {t : Nat} (hgeom : geom p.q t ≠ 0) :
    drivenShiftAt p G kappa t = R ↔
      G = (kappaFor p.eps R - p.q ^ t * kappa) /
        geom p.q t := by
  constructor
  · intro h
    have hk : drivenEvolve p G kappa t =
        kappaFor p.eps R :=
      kappa_eq_kappaFor_of_shiftOf he h
    rw [driven_closed_form] at hk
    grind
  · intro h
    unfold drivenShiftAt
    rw [driven_closed_form, h]
    have hgoal : p.q ^ t * kappa + geom p.q t *
        ((kappaFor p.eps R - p.q ^ t * kappa) /
          geom p.q t) = kappaFor p.eps R := by grind
    rw [hgoal]
    exact shiftOf_kappaFor he

/-- **Main 8: driven residual attainment by explicit
construction.** From *any* initial coupling, the
exhibited constant deposit
`G = (kappaFor eps 38 - q ^ t * kappa) / geom q t`
drives the readout to exactly the residual `38` at step
`t`, whenever the geometric weight is nonzero (in
particular at every positive step with nonnegative
retention). The required deposit is part of the
statement, with its exact size available for inspection:
driving is not a free fit, it is a named cost. -/
theorem driven_residual_attainment {p : Params}
    (he : p.eps ≠ 0) (kappa : Rat) {t : Nat}
    (hgeom : geom p.q t ≠ 0) :
    ∃ G : Rat,
      G = (kappaFor p.eps residual - p.q ^ t * kappa) /
        geom p.q t ∧
      drivenShiftAt p G kappa t = residual ∧
      drivenEvolve p G kappa t =
        kappaFor p.eps residual := by
  refine ⟨(kappaFor p.eps residual - p.q ^ t * kappa) /
    geom p.q t, rfl, ?_, ?_⟩
  · exact (driven_attainment_iff he _ kappa residual hgeom).2 rfl
  · exact kappa_eq_kappaFor_of_shiftOf he
      ((driven_attainment_iff he _ kappa residual
        hgeom).2 rfl)

/-- Geometric weight is positive at every positive step
with nonnegative retention, so driven attainment is
always available there. -/
theorem geom_pos_of_pos {q : Rat} (h0 : 0 ≤ q) {t : Nat}
    (ht : 0 < t) : 0 < geom q t := by
  have hmono := geom_mono h0 (show 1 ≤ t by grind)
  rw [geom_one] at hmono
  grind

/-- **Main 9: attainment is not unique across
mechanisms.** The undriven constructed history and a
driven history from a *different* initial coupling both
attain readout exactly `38` at step `t`, while their
initial couplings differ. A single residual readout at a
single step therefore cannot identify the mechanism, the
initial coupling, or the deposit; only a history can.
This is the evolution form of the anti-fitting fence. -/
theorem attainment_nonunique {p : Params} (he : p.eps ≠ 0)
    (hq : p.q ≠ 0) {kappa : Rat} {t : Nat}
    (hgeom : geom p.q t ≠ 0)
    (hne : kappa ≠ p.target +
      (kappaFor p.eps residual - p.target) / p.q ^ t) :
    ∃ kappa0 G : Rat,
      shiftAt p kappa0 t = residual ∧
      drivenShiftAt p G kappa t = residual ∧
      kappa ≠ kappa0 ∧
      evolve p kappa0 t = drivenEvolve p G kappa t := by
  obtain ⟨kappa0, hk0, hshift, hev⟩ :=
    residual_attainment_construction he hq t
  obtain ⟨G, _hG, hdriven, hdrivenEv⟩ :=
    driven_residual_attainment he kappa hgeom
  exact ⟨kappa0, G, hshift, hdriven,
    by rw [hk0]; exact hne, by rw [hev, hdrivenEv]⟩

/-! ## Amplitude tradeoff and the kappa-one history -/

/-- Attainment by amplitude instead of coupling: at any
nonzero evolved coupling, the exhibited amplitude
`epsFor (evolve p kappa t) 38` makes the readout exactly
`38`. The readout sees only the product, so attainment
alone identifies neither factor — the static fence,
now at an evolved state. -/
theorem attainment_by_amplitude {p : Params} {kappa : Rat}
    {t : Nat} (hk : evolve p kappa t ≠ 0) :
    shiftOf (epsFor (evolve p kappa t) residual)
        (evolve p kappa t) = residual :=
  shiftOf_epsFor hk

/-- Evolved coupling forced by residual attainment from
the declared amplitude box: if the amplitude lies in
`[1/50, 1/20]` and the evolved readout is `38`, then the
evolved coupling lies in `[760/6931, 1900/6931]`, at
every step. The interval is the static forced interval,
now pinned on the evolved state rather than a frozen
coupling. -/
theorem evolved_kappa_forced_interval {p : Params}
    (hlo : epsLo ≤ p.eps) (hhi : p.eps ≤ epsHi)
    {kappa : Rat} {t : Nat}
    (h : shiftAt p kappa t = residual) :
    760 / 6931 ≤ evolve p kappa t ∧
    evolve p kappa t ≤ 1900 / 6931 := by
  have he : p.eps ≠ 0 := by
    unfold epsLo at hlo; grind
  have hk : evolve p kappa t = kappaFor p.eps residual :=
    ((residual_attainment_iff he kappa t).1).1 h
  rw [hk]
  have hlo' : (1 : Rat) / 50 ≤ p.eps := hlo
  have hhi' : p.eps ≤ (1 : Rat) / 20 := hhi
  have hepos : 0 < p.eps := by grind
  unfold kappaFor residual hvp
  constructor
  · by_cases h : 760 / 6931 ≤ 38 / (6931 * p.eps)
    · exact h
    · exfalso
      have hmul := Rat.mul_lt_mul_of_pos_right
        (show 38 / (6931 * p.eps) < 760 / 6931 by grind)
        (show (0 : Rat) < 6931 * p.eps by grind)
      have hkey : 38 / (6931 * p.eps) * (6931 * p.eps) =
          38 := by grind
      grind
  · by_cases h : 38 / (6931 * p.eps) ≤ 1900 / 6931
    · exact h
    · exfalso
      have hmul := Rat.mul_lt_mul_of_pos_right
        (show 1900 / 6931 < 38 / (6931 * p.eps) by grind)
        (show (0 : Rat) < 6931 * p.eps by grind)
      have hkey : 38 / (6931 * p.eps) * (6931 * p.eps) =
          38 := by grind
      grind

/-- **Main 10: the kappa-one history overshoots at every
step.** If target and initial coupling are both `1` —
the underived order-of-magnitude estimate, held fixed by
the dynamics — and the amplitude lies in the declared
box `[1/50, 1/20]`, then the evolved readout lies in
`[6931/50, 6931/20]` at *every* step, strictly above the
residual `38` by a factor between `18/5` and `46/5`.
Waiting does not rescue `kappa = 1`: relaxation toward a
target of `1` never approaches the residual. -/
theorem kappa_one_evolution_overshoot {p : Params}
    (htarget : p.target = 1) (hlo : epsLo ≤ p.eps)
    (hhi : p.eps ≤ epsHi) (t : Nat) :
    evolve p 1 t = 1 ∧
    6931 / 50 ≤ shiftAt p 1 t ∧
    shiftAt p 1 t ≤ 6931 / 20 ∧
    residual < shiftAt p 1 t ∧
    (18 / 5) * residual < shiftAt p 1 t ∧
    shiftAt p 1 t < (46 / 5) * residual := by
  have hev : evolve p 1 t = 1 := by
    rw [evolve_closed_form, htarget]; grind
  have hlo' : (1 : Rat) / 50 ≤ p.eps := hlo
  have hhi' : p.eps ≤ (1 : Rat) / 20 := hhi
  have hshift : shiftAt p 1 t = 6931 * p.eps := by
    unfold shiftAt shiftOf hvp
    rw [hev]; grind
  have hr : residual = 38 := rfl
  refine ⟨hev, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [hshift, hr] <;> grind

/-- Relaxation toward a target inside the forced interval
can attain the residual only transiently or at the
target: if the target readout is below `38` and the
initial readout above it, attainment at step `t` pins
the initial coupling to the constructed value, which
lies strictly above the attaining coupling when
retention is in `(0, 1)` and `t ≥ 1`. The history must
start higher than where it attains. -/
theorem attainment_starts_higher {p : Params}
    (he : 0 < p.eps) (hq0 : 0 < p.q) (hq1 : p.q < 1)
    (htarget : targetShift p < residual)
    {t : Nat} (ht : 0 < t) :
    kappaFor p.eps residual <
      p.target + (kappaFor p.eps residual - p.target) /
        p.q ^ t := by
  have hpow_pos := pow_pos_rat hq0 t
  have hpow_lt : p.q ^ t < 1 := by
    obtain ⟨n, hn⟩ : ∃ n, t = n + 1 := ⟨t - 1, by grind⟩
    subst hn
    rw [pow_succ_rat]
    have hle : p.q ^ n ≤ 1 :=
      pow_le_one_rat (by grind) (by grind) n
    have hnn : (0 : Rat) ≤ p.q ^ n :=
      pow_nonneg_rat (by grind) n
    have h := Rat.mul_le_mul_of_nonneg_right hle
      (show (0 : Rat) ≤ p.q by grind)
    grind
  have hgap : p.target < kappaFor p.eps residual := by
    by_cases hle : p.target ≤ kappaFor p.eps residual
    · by_cases heq : p.target = kappaFor p.eps residual
      · exfalso
        apply absurd htarget
        rw [show targetShift p = residual from ?_]
        · grind
        · unfold targetShift
          rw [heq]
          exact shiftOf_kappaFor (by grind)
      · grind
    · exfalso
      have hshift : residual < targetShift p := by
        have h1 : shiftOf p.eps (kappaFor p.eps residual) =
            residual := shiftOf_kappaFor (by grind)
        have h2 : shiftOf p.eps (kappaFor p.eps residual) <
            shiftOf p.eps p.target := by
          unfold shiftOf hvp
          have := Rat.mul_lt_mul_of_pos_right
            (show kappaFor p.eps residual * 6931 <
              p.target * 6931 from
              Rat.mul_lt_mul_of_pos_right (by grind)
                (by grind)) he
          grind
        unfold targetShift
        grind
      grind
  have hdiv : kappaFor p.eps residual - p.target <
      (kappaFor p.eps residual - p.target) / p.q ^ t := by
    have hpos : 0 < kappaFor p.eps residual - p.target := by
      grind
    have h := Rat.mul_lt_mul_of_pos_right hpow_lt hpos
    have hne : p.q ^ t ≠ 0 := by grind
    by_cases hle : (kappaFor p.eps residual - p.target) /
        p.q ^ t ≤ kappaFor p.eps residual - p.target
    · exfalso
      have hmul := Rat.mul_le_mul_of_nonneg_right hle
        (show (0 : Rat) ≤ p.q ^ t by grind)
      have hkey : (kappaFor p.eps residual - p.target) /
          p.q ^ t * p.q ^ t =
          kappaFor p.eps residual - p.target := by grind
      grind
    · grind
  grind

/-- Concrete attainment witness, computed exactly:
retention `1/2`, target `0`, amplitude `1/25`. The
constructed initial coupling for step `2` attains
readout `38`, and its value is `3800/6931`. -/
theorem concrete_attainment_witness :
    shiftAt ⟨1 / 2, 0, 1 / 25⟩ (3800 / 6931) 2 = residual ∧
    evolve ⟨1 / 2, 0, 1 / 25⟩ (3800 / 6931) 2 =
      950 / 6931 := by
  unfold shiftAt shiftOf hvp residual
  rw [evolve_closed_form]
  constructor <;> grind

end

end LeanPool.MuonEvolution
