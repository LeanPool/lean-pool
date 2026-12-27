/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.WaveSteepening.Shock
public import LeanPool.WaveSteepening.Conservation

/-!
# Falsification, identifiability, and capstone

Candidate model only. Claims only what Lean proves.

A model that cannot lose is not a model. This module
states the kill criteria as theorems: compression that
fails to amplify before the predicted shock, a segment
total that moves under equal boundary flux, rarefaction
that steepens or shocks, a shock time outside the
slope enclosure, or a rarefaction jump behaving as an
entropy shock each refute the specified model or its
declared inputs, with no refit available inside the
model. Identifiability is stated with its fence:
slope is recoverable from shock time and from the
profile, steeper shocks sooner, but a shock time alone
can always be fitted by choosing the slope, so it is
evidence only with an independently declared slope.
-/

namespace LeanPool.WaveSteepening

public section

/-- Main: slope recovery and identifiability. The
initial gradient is exactly `-1 / shockTime w`, shock
time is injective on compression slopes, steeper
compression shocks strictly sooner, and the initial
gradient is recoverable from any off-shock profile
value by `g / (1 - t * g)`. Scaling fence: multiplying
the slope by `k > 0` divides the shock time by `k` and
scales the profile, so units must be declared. Anti-
fitting fence: every positive time is the shock time
of some slope, so a fitted shock time alone proves
nothing without an independent slope. -/
theorem slope_recovery_identifiability :
    (∀ w : Rat, w ≠ 0 → -1 / shockTime w = w)
      ∧ (∀ w1 w2 : Rat, w1 < 0 → w2 < 0 →
          shockTime w1 = shockTime w2 → w1 = w2)
      ∧ (∀ w1 w2 : Rat, w1 < w2 → w2 < 0 →
          shockTime w1 < shockTime w2)
      ∧ (∀ w t : Rat, denomAt w t ≠ 0 →
          profileGrad w t / (1 - t * profileGrad w t)
            = w)
      ∧ (∀ w k : Rat, 0 < k →
          shockTime (k * w) = shockTime w / k)
      ∧ (∀ w t k : Rat, k ≠ 0 →
          profileGrad (k * w) (t / k)
            = k * profileGrad w t)
      ∧ (∀ T : Rat, 0 < T →
          ∃ w : Rat, w < 0 ∧ shockTime w = T) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw; unfold shockTime; grind
  · intro w1 w2 h1 h2 heq
    unfold shockTime at heq; grind
  · intro w1 w2 h12 h2
    have e1 : shockTime w1 = 1 / (-w1) := by
      unfold shockTime; grind
    have e2 : shockTime w2 = 1 / (-w2) := by
      unfold shockTime; grind
    rw [e1, e2, div_lt_div_cross (by grind) (by grind)]
    grind
  · intro w t hd
    unfold profileGrad denomAt at *
    grind
  · intro w k hk; unfold shockTime; grind
  · intro w t k hk
    unfold profileGrad denomAt; grind
  · intro T hT
    refine ⟨-1 / T, ?_, ?_⟩
    · rw [Rat.div_lt_iff hT]; grind
    · unfold shockTime; grind

/-- Discrete slope recovery: from the iterated gradient
before the shock, the reciprocal law reads the initial
slope back exactly, `1 / w = 1 / gradIter - n * dt`.
A measured steepening schedule that violates this
linear reciprocal schedule refutes the exact-step
model, however well a single gradient value fits. -/
theorem discrete_reciprocal_schedule {dt w : Rat}
    (hw : w < 0) (hdt : 0 < dt) (n : Nat)
    (hd : 0 < 1 + (n : Rat) * dt * w) :
    1 / w = 1 / gradIter dt n w - (n : Rat) * dt
      ∧ (1 / gradIter dt (n + 1) w
          - 1 / gradIter dt n w = dt
        ∨ ¬ 0 < 1 + ((n + 1 : Nat) : Rat) * dt * w) := by
  have h := (recip_linear_decay hw hdt n hd).2.1
  refine ⟨by grind, ?_⟩
  by_cases hd1 : 0 < 1 + ((n + 1 : Nat) : Rat) * dt * w
  · left
    have h1 := (recip_linear_decay hw hdt (n + 1) hd1).2.1
    have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by
      grind
    rw [h, h1, hcast]; grind
  · right; exact hd1

/-- Main: falsification kill criteria, as negations no
refit inside the model can evade. Compression failing
to amplify before its shock time, a segment total
moving under equal boundary flux, rarefaction
steepening or crossing zero, a shock time outside the
declared slope enclosure, a rarefaction jump passing
the entropy test, or an Euler sign flip read as a
physical shock (the exact step stays positive there)
each kill the model or its declared inputs. -/
theorem falsification_kill_criteria :
    (∀ w t : Rat, w < 0 → 0 < t → t < shockTime w →
        ¬ w ≤ profileGrad w t)
      ∧ (∀ (lam : Rat) (u : Nat -> Rat) (n : Nat),
          flux (u n) = flux (u 0) →
          ¬ segmentTotal (fun i => siteUpdate lam u i) n
            ≠ segmentTotal u n)
      ∧ (∀ w t : Rat, 0 < w → 0 < t →
          ¬ w ≤ profileGrad w t
          ∧ ¬ profileGrad w t ≤ 0
          ∧ ¬ 0 ≤ shockTime w)
      ∧ (∀ w a b : Rat, 0 < a → a ≤ b →
          -b ≤ w → w ≤ -a →
          ¬ shockTime w < 1 / b
          ∧ ¬ 1 / a < shockTime w)
      ∧ (∀ a b : Rat, a < b →
          ¬ (b < shockSpeed a b ∧ shockSpeed a b < a))
      ∧ (∀ dt w : Rat, 0 < dt → 0 < w → 1 < dt * w →
          eulerStep dt w < 0 ∧ ¬ gradStep dt w < 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w t hw ht hshock
    have hd : 0 < denomAt w t :=
      (denomAt_pos_iff_before_shock hw).mpr hshock
    have h := (profile_amplifies hw ht hd).1
    grind
  · intro lam u n hf
    have h := (conservation_boundary_flux
      (lam := lam) u n).1 hf
    grind
  · intro w t hw ht
    have h := rarefaction_decay_no_shock hw ht
      (show (0 : Rat) < 1 by grind) 0
    refine ⟨by grind, by grind, by grind⟩
  · intro w a b ha hab hlo hhi
    have h := shock_time_slope_enclosure ha hab hlo hhi
    constructor <;> grind
  · intro a b hab
    exact (entropy_lax_iff a b).2.2.2.2.2 hab
  · intro dt w hdt hw hlt
    have h := (euler_exact_comparison hdt).2.1 hw hlt
    constructor <;> grind

/-- What a single fitted number cannot do: matching one
gradient value at one time by choosing the initial
slope is always possible off the singular locus, so
the evidence is the whole reciprocal schedule and the
enclosure, not one point. Stated as existence, fenced
as anti-evidence. -/
theorem single_point_fitting_always_possible
    (g t : Rat) (h : 1 - t * g ≠ 0) :
    ∃ w : Rat, denomAt w t ≠ 0
      ∧ profileGrad w t = g := by
  refine ⟨g / (1 - t * g), ?_, ?_⟩
  · unfold denomAt; grind
  · unfold profileGrad denomAt; grind

/-- Main: capstone. Reciprocal gradient decays
linearly by induction and compression amplifies before
a shock time sharply enclosed by the initial slope;
steepening is unbounded on approach; entropy selects
compression jumps only; segment totals move only by
boundary flux; rarefaction decays with no forward
shock; and a shock time alone can always be fitted,
so the slope must be declared independently. Candidate
model only: no continuum PDE, viscosity limit, or
measured wave is claimed. -/
theorem capstone_wave_steepening :
    (∀ (dt w : Rat) (n : Nat), w < 0 → 0 < dt →
        0 < 1 + (n : Rat) * dt * w →
        1 / gradIter dt n w = 1 / w + (n : Rat) * dt
        ∧ gradIter dt n w < 0)
      ∧ (∀ w a b : Rat, 0 < a → a ≤ b →
          -b ≤ w → w ≤ -a →
          1 / b ≤ shockTime w ∧ shockTime w ≤ 1 / a)
      ∧ (∀ w : Rat, w < 0 → ∀ M : Rat,
          ∃ t : Rat, 0 < t ∧ t < shockTime w
            ∧ profileGrad w t < -M)
      ∧ (∀ a b : Rat,
          (b < shockSpeed a b ∧ shockSpeed a b < a
            ↔ b < a))
      ∧ (∀ (lam : Rat) (u : Nat -> Rat) (n : Nat),
          segmentTotal (fun i => siteUpdate lam u i) n
            = segmentTotal u n
              - lam * (flux (u n) - flux (u 0)))
      ∧ (∀ w t : Rat, 0 < w → 0 < t →
          0 < profileGrad w t ∧ profileGrad w t < w
          ∧ shockTime w < 0)
      ∧ (∀ T : Rat, 0 < T →
          ∃ w : Rat, w < 0 ∧ shockTime w = T) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro dt w n hw hdt hd
    have h := recip_linear_decay hw hdt n hd
    exact ⟨h.2.1, h.2.2.1⟩
  · intro w a b ha hab hlo hhi
    have h := shock_time_slope_enclosure ha hab hlo hhi
    exact ⟨h.1, h.2.1⟩
  · intro w hw M
    obtain ⟨t, ht0, ht1, ht2, _⟩ :=
      blowup_unbounded_before_shock hw M
    exact ⟨t, ht0, ht1, ht2⟩
  · intro a b
    exact (entropy_lax_iff a b).1
  · intro lam u n
    exact (conservation_telescoping lam u n).1
  · intro w t hw ht
    have h := rarefaction_decay_no_shock hw ht
      (show (0 : Rat) < 1 by grind) 0
    exact ⟨h.1, h.2.1, h.2.2.2.2.1⟩
  · intro T hT
    exact slope_recovery_identifiability.2.2.2.2.2.2 T hT

end

end LeanPool.WaveSteepening
