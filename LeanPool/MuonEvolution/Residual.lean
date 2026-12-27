/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.MuonEvolution.Basic
public import LeanPool.MuonEvolution.Evolution
public import LeanPool.MuonEvolution.Attainment

/-!
# Muon kappa evolution: the residual, the gap, and bands

Candidate model only. Claims only what Lean proves.

The declared residual is `38(63)` and the declared
method gap is `223`, both in units of `10^-11`. This
module puts the *evolved* readout against those declared
numbers: an evolved coupling attaining the residual from
the declared amplitude box lies in a forced interval
disjoint from the interval an evolved coupling attaining
the gap would need, so one frozen coupling cannot do
both and an evolving one must genuinely move between
the two attainments; being inside the residual band is
an exact if-and-only-if on the evolved coupling; and
initial-coupling error, target error, and amplitude
error propagate through the evolution by exact formulas,
with the initial error damped by exactly `q ^ t`.

All numbers are declared inputs. `kappa`, retention,
target, and amplitude remain underived; the intervals
below name what attainment would require, not what
nature supplies. Background and license separation are
in `Basic.lean`.
-/

namespace LeanPool.MuonEvolution

public section

/-! ## Residual versus gap, for evolved states -/

/-- Evolved coupling forced by gap attainment from the
declared amplitude box: readout `223` at amplitude in
`[1/50, 1/20]` forces the evolved coupling into
`[4460/6931, 11150/6931]`, at every step. -/
theorem evolved_kappa_forced_interval_gap {p : Params}
    (hlo : epsLo ≤ p.eps) (hhi : p.eps ≤ epsHi)
    {kappa : Rat} {t : Nat}
    (h : shiftAt p kappa t = methodGap) :
    4460 / 6931 ≤ evolve p kappa t ∧
    evolve p kappa t ≤ 11150 / 6931 := by
  have he : p.eps ≠ 0 := by
    unfold epsLo at hlo; grind
  have hk : evolve p kappa t = kappaFor p.eps methodGap :=
    kappa_eq_kappaFor_of_shiftOf he h
  rw [hk]
  have hlo' : (1 : Rat) / 50 ≤ p.eps := hlo
  have hhi' : p.eps ≤ (1 : Rat) / 20 := hhi
  have hepos : 0 < p.eps := by grind
  unfold kappaFor methodGap hvp
  constructor
  · by_cases hle : 4460 / 6931 ≤ 223 / (6931 * p.eps)
    · exact hle
    · exfalso
      have hmul := Rat.mul_lt_mul_of_pos_right
        (show 223 / (6931 * p.eps) < 4460 / 6931 by grind)
        (show (0 : Rat) < 6931 * p.eps by grind)
      have hkey : 223 / (6931 * p.eps) * (6931 * p.eps) =
          223 := by grind
      grind
  · by_cases hle : 223 / (6931 * p.eps) ≤ 11150 / 6931
    · exact hle
    · exfalso
      have hmul := Rat.mul_lt_mul_of_pos_right
        (show 11150 / 6931 < 223 / (6931 * p.eps) by grind)
        (show (0 : Rat) < 6931 * p.eps by grind)
      have hkey : 223 / (6931 * p.eps) * (6931 * p.eps) =
          223 := by grind
      grind

/-- **Main 11: residual and gap attainments are disjoint
for evolved states.** With amplitude in the declared box
at both attainments (the amplitudes may differ, and the
steps may differ), the evolved coupling attaining the
residual `38` lies in `[760/6931, 1900/6931]` and the
evolved coupling attaining the gap `223` lies in
`[4460/6931, 11150/6931]`; the intervals are disjoint, so
the coupling must genuinely change between the two
attainments. In particular no single frozen coupling,
and no history at a single step, accounts for both. -/
theorem residual_gap_evolution_disjoint
    {p₁ p₂ : Params}
    (hlo₁ : epsLo ≤ p₁.eps) (hhi₁ : p₁.eps ≤ epsHi)
    (hlo₂ : epsLo ≤ p₂.eps) (hhi₂ : p₂.eps ≤ epsHi)
    {a b : Rat} {s t : Nat}
    (ha : shiftAt p₁ a s = residual)
    (hb : shiftAt p₂ b t = methodGap) :
    evolve p₁ a s ≤ 1900 / 6931 ∧
    4460 / 6931 ≤ evolve p₂ b t ∧
    evolve p₁ a s < evolve p₂ b t ∧
    evolve p₁ a s ≠ evolve p₂ b t := by
  have h1 := evolved_kappa_forced_interval hlo₁ hhi₁ ha
  have h2 := evolved_kappa_forced_interval_gap hlo₂ hhi₂ hb
  refine ⟨h1.2, h2.1, by grind, by grind⟩

/-- Same-step form: at one step, one history cannot read
both `38` and `223`. Trivial arithmetic, stated because
the disjointness above is sometimes misread as allowing
a single-step double attainment. -/
theorem residual_gap_same_step {p : Params} {kappa : Rat}
    {t : Nat} (h : shiftAt p kappa t = residual) :
    shiftAt p kappa t ≠ methodGap := by
  rw [h]
  unfold residual methodGap
  grind

/-! ## The residual band -/

/-- **Main 12: residual band, characterised exactly.**
At positive amplitude, the evolved readout lies within
`δ` of the residual `38` if and only if the evolved
coupling lies within `δ / (6931 * eps)` of
`kappaFor eps 38`. The tolerance on the coupling is
exact, with no slack in either direction; a readout
outside the band is a coupling outside the interval. -/
theorem residual_band_iff {p : Params} (he : 0 < p.eps)
    (kappa δ : Rat) (t : Nat) :
    absRat (shiftAt p kappa t - residual) ≤ δ ↔
      absRat (evolve p kappa t -
        kappaFor p.eps residual) ≤ δ / (hvp * p.eps) := by
  have hshift : shiftAt p kappa t - residual =
      (evolve p kappa t - kappaFor p.eps residual) *
        (hvp * p.eps) := by
    unfold shiftAt shiftOf
    have h1 : shiftOf p.eps (kappaFor p.eps residual) =
        residual := shiftOf_kappaFor (by grind)
    unfold shiftOf at h1
    grind
  rw [hshift, absRat_mul,
    absRat_of_nonneg (show (0 : Rat) ≤ hvp * p.eps by
      unfold hvp; grind)]
  constructor
  · intro h
    by_cases hle : absRat (evolve p kappa t -
        kappaFor p.eps residual) ≤ δ / (hvp * p.eps)
    · exact hle
    · exfalso
      have hmul := Rat.mul_lt_mul_of_pos_right
        (show δ / (hvp * p.eps) <
          absRat (evolve p kappa t -
            kappaFor p.eps residual) by grind)
        (show (0 : Rat) < hvp * p.eps by unfold hvp; grind)
      have hkey : δ / (hvp * p.eps) * (hvp * p.eps) = δ := by
        have hne : hvp * p.eps ≠ 0 := by
          unfold hvp; grind
        grind
      grind
  · intro h
    have hmul := Rat.mul_le_mul_of_nonneg_right h
      (show (0 : Rat) ≤ hvp * p.eps by unfold hvp; grind)
    have hkey : δ / (hvp * p.eps) * (hvp * p.eps) = δ := by
      have hne : hvp * p.eps ≠ 0 := by
        unfold hvp; grind
      grind
    grind

/-- The declared `38(63)` band in coupling form: evolved
readout in `[-25, 101]` iff evolved coupling within
`63 / (6931 * eps)` of the attaining coupling. The band
contains zero readout, which is why band membership
alone never identifies a sign for the coupling. -/
theorem residual_sigma_band {p : Params} (he : 0 < p.eps)
    (kappa : Rat) (t : Nat) :
    (absRat (shiftAt p kappa t - residual) ≤ residualSigma ↔
      absRat (evolve p kappa t -
        kappaFor p.eps residual) ≤
        residualSigma / (hvp * p.eps)) ∧
    residual - residualSigma = -25 ∧
    residual + residualSigma = 101 := by
  refine ⟨residual_band_iff he kappa residualSigma t, ?_, ?_⟩ <;>
    unfold residual residualSigma <;> grind

/-- Entering the band, sharp sufficient condition in
closed form: if the damped initial deviation
`q ^ t * |kappa - target|` plus the target's own
distance to the attaining coupling fits inside the
coupling tolerance, the evolved readout is in the band.
The condition is the triangle inequality applied to the
exact deviation, so its only slack is that inequality. -/
theorem band_entry_of_deviation {p : Params}
    (he : 0 < p.eps) (h0 : 0 ≤ p.q) {kappa δ : Rat}
    {t : Nat}
    (h : p.q ^ t * absRat (kappa - p.target) +
        absRat (p.target - kappaFor p.eps residual) ≤
        δ / (hvp * p.eps)) :
    absRat (shiftAt p kappa t - residual) ≤ δ := by
  rw [residual_band_iff he kappa δ t]
  have htri := absRat_sub_le (evolve p kappa t - p.target)
    (kappaFor p.eps residual - p.target)
  have hdev : absRat (evolve p kappa t - p.target) =
      p.q ^ t * absRat (kappa - p.target) := by
    rw [deviation_evolve, absRat_mul,
      absRat_of_nonneg (pow_nonneg_rat h0 t)]
  have hsign : absRat (kappaFor p.eps residual - p.target) =
      absRat (p.target - kappaFor p.eps residual) := by
    have hneg : kappaFor p.eps residual - p.target =
        -(p.target - kappaFor p.eps residual) := by grind
    rw [hneg, absRat_neg]
  have heq : evolve p kappa t - kappaFor p.eps residual =
      (evolve p kappa t - p.target) -
        (kappaFor p.eps residual - p.target) := by grind
  rw [heq]
  grind

/-! ## Error propagation through the evolution -/

/-- Initial-coupling error is damped by exactly `q ^ t`
in the readout: two histories differing initially by
`e` differ at step `t` by `q ^ t * e * 6931 * eps`,
exactly. Late readouts are insensitive to initial error
at exactly this rate, which cuts both ways: they also
cannot recover the initial coupling. -/
theorem initial_error_propagation (p : Params)
    (kappa e : Rat) (t : Nat) :
    shiftAt p (kappa + e) t - shiftAt p kappa t =
      p.q ^ t * e * hvp * p.eps := by
  have h := (history_difference p (kappa + e) kappa t).2
  unfold shiftOf at h
  grind

/-- Target error propagates with weight `1 - q ^ t`: a
history relaxing toward a target wrong by `e` reads
wrong by `(1 - q ^ t) * e * 6931 * eps` at step `t`,
exactly. Early steps forgive target error; late steps
inherit it whole. -/
theorem target_error_propagation (p : Params)
    (kappa e : Rat) (t : Nat) :
    shiftAt ⟨p.q, p.target + e, p.eps⟩ kappa t -
        shiftAt p kappa t =
      (1 - p.q ^ t) * e * hvp * p.eps := by
  unfold shiftAt shiftOf
  rw [evolve_closed_form, evolve_closed_form]
  grind

/-- The evolved coupling does not depend on the readout
amplitude: `eps` is observable-side only. Changing it
changes the readout, never the history. -/
theorem evolve_eps_irrelevant (p : Params) (e kappa : Rat)
    (t : Nat) :
    evolve ⟨p.q, p.target, e⟩ kappa t = evolve p kappa t := by
  induction t generalizing kappa with
  | zero => rfl
  | succ n ih =>
    rw [evolve_succ, evolve_succ, ih]
    unfold step
    grind

/-- Amplitude error propagates through the evolved
coupling itself: readout error at step `t` is
`evolve * 6931 * e`, exactly, with no damping from the
dynamics. Amplitude uncertainty is never relaxed away. -/
theorem amplitude_error_propagation (p : Params)
    (kappa e : Rat) (t : Nat) :
    shiftAt ⟨p.q, p.target, p.eps + e⟩ kappa t -
        shiftAt p kappa t =
      evolve p kappa t * hvp * e := by
  unfold shiftAt shiftOf
  rw [evolve_eps_irrelevant]
  grind

/-- Retention error, exact finite difference: changing
retention from `q` to `q + e` changes the step-`t`
readout by `((q + e) ^ t - q ^ t) * (kappa - target) *
6931 * eps`. No derivative is taken; this is the exact
difference of the two histories. -/
theorem retention_error_propagation (p : Params)
    (kappa e : Rat) (t : Nat) :
    shiftAt ⟨p.q + e, p.target, p.eps⟩ kappa t -
        shiftAt p kappa t =
      ((p.q + e) ^ t - p.q ^ t) * (kappa - p.target) *
        hvp * p.eps := by
  unfold shiftAt shiftOf
  rw [evolve_closed_form, evolve_closed_form]
  grind

/-- Sensitivity summary, absolute form: at retention in
`[0, 1]`, initial-error contribution to the readout
never exceeds its initial size, while target-error
contribution never exceeds the full target error. The
two error sources trade places over time, exactly. -/
theorem error_budget_bounds {p : Params} (h0 : 0 ≤ p.q)
    (h1 : p.q ≤ 1) (he : 0 ≤ p.eps) (kappa e₁ e₂ : Rat)
    (t : Nat) :
    absRat (shiftAt p (kappa + e₁) t - shiftAt p kappa t) ≤
        absRat e₁ * hvp * p.eps ∧
    absRat (shiftAt ⟨p.q, p.target + e₂, p.eps⟩ kappa t -
        shiftAt p kappa t) ≤ absRat e₂ * hvp * p.eps := by
  have hpow_nn := pow_nonneg_rat h0 t
  have hpow_le := pow_le_one_rat h0 h1 t
  have hhvp : (0 : Rat) ≤ hvp * p.eps := by
    unfold hvp; grind
  constructor
  · have heq : shiftAt p (kappa + e₁) t - shiftAt p kappa t =
        p.q ^ t * (e₁ * (hvp * p.eps)) := by
      rw [initial_error_propagation]; grind
    rw [heq, absRat_mul, absRat_mul,
      absRat_of_nonneg hpow_nn, absRat_of_nonneg hhvp]
    have h := Rat.mul_le_mul_of_nonneg_right hpow_le
      (show (0 : Rat) ≤ absRat e₁ * (hvp * p.eps) from
        Rat.mul_nonneg (absRat_nonneg e₁) hhvp)
    grind
  · have heq : shiftAt ⟨p.q, p.target + e₂, p.eps⟩ kappa t -
        shiftAt p kappa t =
        (1 - p.q ^ t) * (e₂ * (hvp * p.eps)) := by
      rw [target_error_propagation]; grind
    rw [heq, absRat_mul, absRat_mul,
      absRat_of_nonneg (show (0 : Rat) ≤ 1 - p.q ^ t by
        grind),
      absRat_of_nonneg hhvp]
    have h := Rat.mul_le_mul_of_nonneg_right
      (show 1 - p.q ^ t ≤ 1 by grind)
      (show (0 : Rat) ≤ absRat e₂ * (hvp * p.eps) from
        Rat.mul_nonneg (absRat_nonneg e₂) hhvp)
    grind

/-- Recovery of the initial coupling from a late readout
amplifies readout error by `1 / q ^ t`: if two histories
read within `δ` at step `t`, their initial couplings
differ by at most `δ / (q ^ t * 6931 * eps)`, and the
bound is attained when the readout difference is. Late
attainment is weak evidence about the initial coupling,
quantified exactly. -/
theorem initial_recovery_bound {p : Params}
    (hq : 0 < p.q) (he : 0 < p.eps) {a b δ : Rat} {t : Nat}
    (h : absRat (shiftAt p a t - shiftAt p b t) ≤ δ) :
    absRat (a - b) ≤ δ / (p.q ^ t * hvp * p.eps) := by
  have hdiff := (history_difference p a b t).2
  have hpow := pow_pos_rat hq t
  have hscale : (0 : Rat) < p.q ^ t * hvp * p.eps := by
    unfold hvp
    exact Rat.mul_pos (Rat.mul_pos hpow (by grind)) he
  have habs : absRat (shiftAt p a t - shiftAt p b t) =
      absRat (a - b) * (p.q ^ t * hvp * p.eps) := by
    rw [hdiff]
    unfold shiftOf
    rw [show p.q ^ t * (a * hvp * p.eps - b * hvp * p.eps) =
        (a - b) * (p.q ^ t * hvp * p.eps) by
        generalize p.q ^ t = u
        grind,
      absRat_mul, absRat_of_nonneg (x := p.q ^ t * hvp * p.eps) (by grind)]
  rw [habs] at h
  by_cases hle : absRat (a - b) ≤
      δ / (p.q ^ t * hvp * p.eps)
  · exact hle
  · exfalso
    have hmul := Rat.mul_lt_mul_of_pos_right
      (show δ / (p.q ^ t * hvp * p.eps) < absRat (a - b)
        by grind) hscale
    have hkey : δ / (p.q ^ t * hvp * p.eps) *
        (p.q ^ t * hvp * p.eps) = δ := by
      have hne : p.q ^ t * hvp * p.eps ≠ 0 := by grind
      grind
    grind

end

end LeanPool.MuonEvolution
