/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.WaveSteepening.Basic

/-!
# Gradient amplification recurrence

Candidate model only. Claims only what Lean proves.

The characteristic gradient obeys the Riccati law, and
the specified update is its exact flow step
`gradStep dt w = w / (1 + dt * w)`. The reciprocal
gradient therefore advances by exactly `dt` per step,
proved here by induction: after `n` steps
`1 / gradIter dt n w = 1 / w + n * dt` whenever the
denominator has stayed positive. For compression
`w < 0` the reciprocal climbs linearly toward zero,
the gradient itself amplifies past every multiple of
its initial value before the shock time, and the
amplification factor is exactly `1 / (1 + n * dt * w)`.
For rarefaction `w > 0` the same formula gives decay:
the gradient shrinks toward zero, keeps its sign, and
the formal shock time lies in the past.

The explicit Euler step is not hidden: a uniform-slope
triple of sites under `siteUpdate` has its slope moved
by exactly `eulerStep`, and the comparison theorem
shows the exact step steepens strictly more in
compression, while in rarefaction the Euler step flips
sign past `dt * w = 1` where the exact step cannot.
That sign fence is a property of the discretization,
fenced as such, not a physical shock.
-/

namespace LeanPool.WaveSteepening

public section

/-- Main: one exact gradient step advances the
reciprocal gradient by exactly `dt`, and the step is
the initial gradient times the amplification factor
`1 / (1 + dt * w)`. Everything finite-time in this
project is this identity iterated. -/
theorem grad_step_reciprocal {dt w : Rat}
    (hw : w ≠ 0) (hd : 1 + dt * w ≠ 0) :
    1 / gradStep dt w = 1 / w + dt
      ∧ gradStep dt w = w * (1 / (1 + dt * w))
      ∧ gradStep dt w ≠ 0 := by
  unfold gradStep
  refine ⟨by grind, by grind, by grind⟩

/-- Reciprocal form of the continuous-time profile:
`1 / profileGrad w t = 1 / w + t` off the shock. The
reciprocal gradient decays linearly in magnitude in
compression, which is the finite-time mechanism. -/
theorem profile_reciprocal {w t : Rat}
    (hw : w ≠ 0) (hd : denomAt w t ≠ 0) :
    1 / profileGrad w t = 1 / w + t := by
  unfold profileGrad denomAt at *
  grind

theorem gradStep_sign_of_denom_pos {dt w : Rat}
    (hd : 0 < 1 + dt * w) :
    (w < 0 → gradStep dt w < 0)
      ∧ (0 < w → 0 < gradStep dt w)
      ∧ (w = 0 → gradStep dt w = 0) := by
  unfold gradStep
  refine ⟨?_, ?_, by grind⟩
  · intro h; rw [Rat.div_lt_iff hd]; grind
  · intro h; rw [Rat.lt_div_iff hd]; grind

/-- One compression step, before the shock, strictly
amplifies: the gradient gets more negative, by the
exact factor `1 / (1 + dt * w) > 1`. -/
theorem gradStep_amplifies {dt w : Rat}
    (hw : w < 0) (hdt : 0 < dt)
    (hd : 0 < 1 + dt * w) :
    gradStep dt w < w
      ∧ 1 < 1 / (1 + dt * w)
      ∧ gradStep dt w / w = 1 / (1 + dt * w) := by
  have hprod : dt * w < 0 := mul_neg_of_pos_of_neg hdt hw
  have hd1 : 1 + dt * w < 1 := by grind
  unfold gradStep
  refine ⟨?_, ?_, by grind⟩
  · rw [Rat.div_lt_iff hd]
    have h := Rat.mul_pos (show (0 : Rat) < -w by grind)
      (show (0 : Rat) < 1 - (1 + dt * w) by grind)
    grind
  · rw [Rat.lt_div_iff hd]; grind

/-- Main: reciprocal gradient linear decay, by
induction. In compression, as long as the denominator
`1 + n * dt * w` stays positive (equivalently the
elapsed time `n * dt` is before the shock), the
iterated gradient has the closed form
`w / (1 + n * dt * w)`, its reciprocal is exactly
`1 / w + n * dt`, the reciprocal climbs from `1 / w`
toward `0` without reaching it, and the gradient
stays negative. No estimate is involved: the linear
reciprocal law is exact at every step. -/
theorem recip_linear_decay {dt w : Rat}
    (hw : w < 0) (hdt : 0 < dt) (n : Nat)
    (hd : 0 < 1 + (n : Rat) * dt * w) :
    gradIter dt n w = w / (1 + (n : Rat) * dt * w)
      ∧ 1 / gradIter dt n w = 1 / w + (n : Rat) * dt
      ∧ gradIter dt n w < 0
      ∧ 1 / w ≤ 1 / gradIter dt n w
      ∧ 1 / gradIter dt n w < 0 := by
  have hclosed : gradIter dt n w
      = w / (1 + (n : Rat) * dt * w) := by
    induction n with
    | zero =>
      show w = w / (1 + ((0 : Nat) : Rat) * dt * w)
      grind
    | succ n ih =>
      have hprod : dt * w < 0 :=
        mul_neg_of_pos_of_neg hdt hw
      have hprev : 0 < 1 + (n : Rat) * dt * w := by
        have hcast : ((n + 1 : Nat) : Rat)
            = (n : Rat) + 1 := by grind
        rw [hcast] at hd; grind
      have ih' := ih hprev
      rw [gradIter_succ, ih']
      unfold gradStep
      have h1 : (1 + (n : Rat) * dt * w) ≠ 0 := by grind
      have hcast : ((n + 1 : Nat) : Rat)
          = (n : Rat) + 1 := by grind
      rw [hcast]
      have h2 : (1 + ((n : Rat) + 1) * dt * w) ≠ 0 := by
        grind
      grind
  have hneg : gradIter dt n w < 0 := by
    rw [hclosed, Rat.div_lt_iff hd]; grind
  have hrecip : 1 / gradIter dt n w
      = 1 / w + (n : Rat) * dt := by
    rw [hclosed]; grind
  refine ⟨hclosed, hrecip, hneg, ?_, ?_⟩
  · rw [hrecip]
    have hn : (0 : Rat) ≤ (n : Rat) := by grind
    have := Rat.mul_nonneg hn (show (0 : Rat) ≤ dt by grind)
    grind
  · rw [hrecip]
    have heq : 1 / w = -1 / (-w) := by grind
    have hbound : (n : Rat) * dt < 1 / (-w) :=
      (Rat.lt_div_iff (show (0 : Rat) < -w by grind)).mpr
        (by grind)
    grind

/-- The iterated gradient at step `n` is the profile
at elapsed time `n * dt`: discrete steps and the
rational-time profile are one object, because the
step is the exact flow. -/
theorem gradIter_eq_profile {dt w : Rat}
    (hw : w < 0) (hdt : 0 < dt) (n : Nat)
    (hd : 0 < 1 + (n : Rat) * dt * w) :
    gradIter dt n w = profileGrad w ((n : Rat) * dt) := by
  have h := (recip_linear_decay hw hdt n hd).1
  unfold profileGrad denomAt
  exact h

/-- Profile amplification before the shock: at any
positive rational time before `shockTime w`, the
gradient is strictly more negative than initially,
with exact ratio `1 / (1 + t * w)`. -/
theorem profile_amplifies {w t : Rat}
    (hw : w < 0) (ht : 0 < t)
    (hd : 0 < denomAt w t) :
    profileGrad w t < w
      ∧ profileGrad w t < 0
      ∧ profileGrad w t / w = 1 / denomAt w t
      ∧ 1 < 1 / denomAt w t := by
  unfold profileGrad denomAt at *
  have hprod : t * w < 0 := mul_neg_of_pos_of_neg ht hw
  refine ⟨?_, ?_, by grind, ?_⟩
  · rw [Rat.div_lt_iff hd]
    have h := Rat.mul_pos (show (0 : Rat) < -w by grind)
      (show (0 : Rat) < 1 - (1 + t * w) by grind)
    grind
  · rw [Rat.div_lt_iff hd]; grind
  · rw [Rat.lt_div_iff hd]; grind

/-- Main: finite-time steepening bounds. Before the
shock the amplification factor is exactly
`1 / (1 + n * dt * w)`; once the denominator has
fallen to `1 / m` or below, the gradient is at least
`m` times as steep as initially (`gradIter ≤ m * w`,
both negative); and while the denominator stays at or
above a floor `d > 0`, the gradient is enclosed below
by `w / d`. Upper threshold and lower enclosure are
both attained at the stated denominator values, so
the bounds are sharp, not slack. -/
theorem gradient_amplification_bounds {dt w : Rat}
    (hw : w < 0) (hdt : 0 < dt) (n : Nat)
    (hd : 0 < 1 + (n : Rat) * dt * w) :
    gradIter dt n w / w = 1 / (1 + (n : Rat) * dt * w)
      ∧ (∀ m : Rat, 0 < m →
          1 + (n : Rat) * dt * w ≤ 1 / m →
          gradIter dt n w ≤ m * w)
      ∧ (∀ d : Rat, 0 < d →
          d ≤ 1 + (n : Rat) * dt * w →
          w / d ≤ gradIter dt n w)
      ∧ (0 < n → gradIter dt n w < w) := by
  have hclosed := (recip_linear_decay hw hdt n hd).1
  refine ⟨by rw [hclosed]; grind, ?_, ?_, ?_⟩
  · intro m hm hle
    rw [hclosed, div_le_iff_of_pos hd]
    have hdm : (1 + (n : Rat) * dt * w) * m ≤ 1 :=
      (le_div_iff_of_pos hm).mp hle
    have h := Rat.mul_nonneg (show (0 : Rat) ≤ -w by grind)
      (show (0 : Rat) ≤ 1 - (1 + (n : Rat) * dt * w) * m
        by grind)
    have hexp : (-w) * (1 - (1 + (n : Rat) * dt * w) * m)
        = m * w * (1 + (n : Rat) * dt * w) - w := by grind
    grind
  · intro d hdpos hle
    rw [hclosed, div_le_div_cross hdpos hd]
    have h := Rat.mul_nonneg (show (0 : Rat) ≤ -w by grind)
      (show (0 : Rat) ≤ (1 + (n : Rat) * dt * w) - d
        by grind)
    have hexp : (-w) * ((1 + (n : Rat) * dt * w) - d)
        = w * d - w * (1 + (n : Rat) * dt * w) := by grind
    grind
  · intro hn
    rw [hclosed, Rat.div_lt_iff hd]
    have hprod : (n : Rat) * dt * w < 0 := by
      have hn' : (0 : Rat) < (n : Rat) := by exact_mod_cast hn
      have h1 := Rat.mul_pos hn' hdt
      exact mul_neg_of_pos_of_neg h1 hw
    have h := Rat.mul_pos (show (0 : Rat) < -w by grind)
      (show (0 : Rat) < 1 - (1 + (n : Rat) * dt * w)
        by grind)
    grind

/-- Steepening is monotone in the step count before
the shock: each further step is strictly steeper. -/
theorem gradIter_strictMono_steps {dt w : Rat}
    (hw : w < 0) (hdt : 0 < dt) (n : Nat)
    (hd : 0 < 1 + ((n + 1 : Nat) : Rat) * dt * w) :
    gradIter dt (n + 1) w < gradIter dt n w := by
  have hprod : dt * w < 0 := mul_neg_of_pos_of_neg hdt hw
  have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by
    grind
  have hprev : 0 < 1 + (n : Rat) * dt * w := by
    rw [hcast] at hd; grind
  have h1 := (recip_linear_decay hw hdt (n + 1) hd).1
  have h2 := (recip_linear_decay hw hdt n hprev).1
  rw [h1, h2, hcast]
  rw [div_lt_div_cross (by grind) hprev]
  have h := Rat.mul_pos (show (0 : Rat) < -w by grind)
    (show (0 : Rat) < dt * (-w) by
      exact Rat.mul_pos hdt (by grind))
  grind

/-- Steeper initial compression stays steeper at every
common pre-shock time: order of gradients is preserved
until the steeper one shocks first. -/
theorem profile_order_preserved {w1 w2 t : Rat}
    (h12 : w1 < w2) (hw2 : w2 < 0) (ht : 0 ≤ t)
    (hd1 : 0 < denomAt w1 t) :
    profileGrad w1 t < profileGrad w2 t := by
  unfold profileGrad denomAt at *
  have hd2 : 0 < 1 + t * w2 := by
    have h := Rat.mul_nonneg ht
      (show (0 : Rat) ≤ w2 - w1 by grind)
    grind
  rw [div_lt_div_cross hd1 hd2]
  have h := Rat.mul_nonneg ht
    (show (0 : Rat) ≤ w2 - w1 by grind)
  by_cases ht0 : t = 0
  · grind
  · have ht' : 0 < t := by grind
    have h2 := Rat.mul_pos ht'
      (show (0 : Rat) < w2 - w1 by grind)
    have h3 := Rat.mul_pos (show (0 : Rat) < -w2 by grind)
      (show (0 : Rat) < w2 - w1 by grind)
    grind

/-! ## The Euler slope step of a uniform triple -/

/-- General slope update: the signed jump across sites
`i, i+1` after one conservative update is the old jump
minus `lam` times the difference of flux jumps. -/
theorem jump_update (lam : Rat) (u : Nat -> Rat)
    (i : Nat) :
    siteUpdate lam u (i + 1) - siteUpdate lam u i
      = (u (i + 1) - u i)
        - lam * ((flux (u (i + 2)) - flux (u (i + 1)))
          - (flux (u (i + 1)) - flux (u i))) := by
  unfold siteUpdate
  have h : i + 1 + 1 = i + 2 := by omega
  rw [h]; grind

/-- Main: a uniform-slope triple undergoes exactly the
Euler Riccati step. If both adjacent jumps equal `w`,
the updated jump is `eulerStep lam w = w - lam * w * w`,
with amplification factor `1 - lam * w`: in compression
(`w < 0`, `lam > 0`) the factor exceeds `1` and the
jump steepens in one site update; in rarefaction it
shrinks while `lam * w < 1`. This is the discrete
Burgers update speaking, not an added assumption. -/
theorem uniform_slope_euler_update {lam w : Rat}
    {u : Nat -> Rat} {i : Nat}
    (h1 : u (i + 1) - u i = w)
    (h2 : u (i + 2) - u (i + 1) = w) :
    siteUpdate lam u (i + 1) - siteUpdate lam u i
        = eulerStep lam w
      ∧ eulerStep lam w = w * (1 - lam * w)
      ∧ (w < 0 → 0 < lam →
          siteUpdate lam u (i + 1) - siteUpdate lam u i
            < w)
      ∧ (0 < w → 0 < lam → lam * w < 1 →
          0 < siteUpdate lam u (i + 1)
              - siteUpdate lam u i
            ∧ siteUpdate lam u (i + 1)
                - siteUpdate lam u i < w) := by
  have hgen := jump_update lam u i
  have hf1 := (flux_jump_factorization
    (u (i + 1)) (u (i + 2))).1
  have hf2 := (flux_jump_factorization
    (u i) (u (i + 1))).1
  have heq : siteUpdate lam u (i + 1)
      - siteUpdate lam u i = eulerStep lam w := by
    unfold eulerStep shockSpeed at *
    grind
  refine ⟨heq, by unfold eulerStep; grind, ?_, ?_⟩
  · intro hw hlam
    rw [heq]
    unfold eulerStep
    have h := Rat.mul_pos hlam
      (Rat.mul_pos (show (0 : Rat) < -w by grind)
        (show (0 : Rat) < -w by grind))
    grind
  · intro hw hlam hlt
    rw [heq]
    unfold eulerStep
    have h := Rat.mul_pos hlam (Rat.mul_pos hw hw)
    have h2' : w * (1 - lam * w) > 0 := by
      have := Rat.mul_pos hw (show (0 : Rat) < 1 - lam * w
        by grind)
      grind
    constructor <;> grind

/-- Main: Euler versus exact step. The exact step
steepens strictly more than Euler in compression
before the shock, by the exact gap
`dt^2 * w^3 / (1 + dt * w) < 0`. In rarefaction past
`dt * w = 1` the Euler step flips the gradient sign
while the exact step stays positive: a discretization
fence, not a shock. Inside `dt * w < 1` both keep the
rarefaction sign and Euler decays faster. -/
theorem euler_exact_comparison {dt w : Rat}
    (hdt : 0 < dt) :
    (w < 0 → 0 < 1 + dt * w →
        gradStep dt w < eulerStep dt w
        ∧ eulerStep dt w < w
        ∧ gradStep dt w - eulerStep dt w
            = dt * dt * (w * w * w) / (1 + dt * w))
      ∧ (0 < w → 1 < dt * w →
          eulerStep dt w < 0 ∧ 0 < gradStep dt w)
      ∧ (0 < w → dt * w < 1 →
          0 < eulerStep dt w
          ∧ eulerStep dt w < gradStep dt w
          ∧ gradStep dt w < w) := by
  unfold gradStep eulerStep
  refine ⟨?_, ?_, ?_⟩
  · intro hw hd
    have hgap : w / (1 + dt * w) - (w - dt * (w * w))
        = dt * dt * (w * w * w) / (1 + dt * w) := by
      grind
    have hneg : dt * dt * (w * w * w) / (1 + dt * w)
        < 0 := by
      rw [Rat.div_lt_iff hd]
      have h1 := Rat.mul_pos hdt hdt
      have h2 : w * w * w < 0 := by
        have := Rat.mul_pos (show (0 : Rat) < -w by grind)
          (Rat.mul_pos (show (0 : Rat) < -w by grind)
            (show (0 : Rat) < -w by grind))
        grind
      have h3 := mul_neg_of_pos_of_neg h1 h2
      grind
    have heuler : w - dt * (w * w) < w := by
      have h := Rat.mul_pos hdt
        (Rat.mul_pos (show (0 : Rat) < -w by grind)
          (show (0 : Rat) < -w by grind))
      grind
    have hlt : w / (1 + dt * w) < w - dt * (w * w) := by
      have h3 : w / (1 + dt * w) - (w - dt * (w * w)) < 0 := by
        rw [hgap]; exact hneg
      grind
    exact ⟨hlt, heuler, hgap⟩
  · intro hw hlt
    constructor
    · have h : dt * (w * w) > w := by
        have := Rat.mul_lt_mul_of_pos_right hlt hw
        grind
      grind
    · rw [Rat.lt_div_iff (by
        have := Rat.mul_pos hdt hw; grind)]
      grind
  · intro hw hlt
    have hd : 0 < 1 + dt * w := by
      have := Rat.mul_pos hdt hw; grind
    have hgap : w / (1 + dt * w) - (w - dt * (w * w))
        = dt * dt * (w * w * w) / (1 + dt * w) := by
      grind
    have hpos : 0 < dt * dt * (w * w * w)
        / (1 + dt * w) := by
      rw [Rat.lt_div_iff hd]
      have h1 := Rat.mul_pos hdt hdt
      have h2 := Rat.mul_pos h1
        (Rat.mul_pos hw (Rat.mul_pos hw hw))
      grind
    have heuler_pos : 0 < w - dt * (w * w) := by
      have h : dt * (w * w) < w := by
        have := Rat.mul_lt_mul_of_pos_right hlt hw
        grind
      grind
    have hexact_lt : w / (1 + dt * w) < w := by
      rw [Rat.div_lt_iff hd]
      have h := Rat.mul_pos hw
        (show (0 : Rat) < dt * w by
          exact Rat.mul_pos hdt hw)
      grind
    exact ⟨heuler_pos, by grind, hexact_lt⟩

/-! ## Rarefaction: the opposite sign regime -/

/-- Main: rarefaction decay, no shock. A positive
gradient at any positive rational time stays positive,
strictly decays, its reciprocal grows linearly, the
denominator never vanishes in forward time, and the
formal shock time is negative. The iterated version
holds at every step count. Compression and
rarefaction are exact sign opposites in this model;
there is no finite-time steepening from `w > 0`. -/
theorem rarefaction_decay_no_shock {w t dt : Rat}
    (hw : 0 < w) (ht : 0 < t) (hdt : 0 < dt)
    (n : Nat) :
    0 < profileGrad w t
      ∧ profileGrad w t < w
      ∧ 1 / profileGrad w t = 1 / w + t
      ∧ (∀ s : Rat, 0 ≤ s → denomAt w s ≠ 0
          ∧ 0 < profileGrad w s)
      ∧ shockTime w < 0
      ∧ 0 < gradIter dt n w
      ∧ (0 < n → gradIter dt n w < w)
      ∧ gradIter dt n w
          = w / (1 + (n : Rat) * dt * w) := by
  have hd : 0 < denomAt w t := by
    unfold denomAt
    have := Rat.mul_pos ht hw; grind
  have hclosed : gradIter dt n w
      = w / (1 + (n : Rat) * dt * w) := by
    induction n with
    | zero =>
      show w = w / (1 + ((0 : Nat) : Rat) * dt * w)
      grind
    | succ n ih =>
      rw [gradIter_succ, ih]
      unfold gradStep
      have hn : (0 : Rat) ≤ (n : Rat) := by grind
      have h1 : (1 + (n : Rat) * dt * w) ≠ 0 := by
        have h := Rat.mul_nonneg hn
          (show (0 : Rat) ≤ dt * w by
            have := Rat.mul_pos hdt hw; grind)
        grind
      have hcast : ((n + 1 : Nat) : Rat)
          = (n : Rat) + 1 := by grind
      rw [hcast]
      have h2 : (1 + ((n : Rat) + 1) * dt * w) ≠ 0 := by
        have h := Rat.mul_nonneg
          (show (0 : Rat) ≤ (n : Rat) + 1 by grind)
          (show (0 : Rat) ≤ dt * w by
            have := Rat.mul_pos hdt hw; grind)
        grind
      grind
  have hden_n : 0 < 1 + (n : Rat) * dt * w := by
    have hn : (0 : Rat) ≤ (n : Rat) := by grind
    have h := Rat.mul_nonneg hn
      (show (0 : Rat) ≤ dt * w by
        have := Rat.mul_pos hdt hw; grind)
    grind
  refine ⟨?_, ?_, ?_, ?_, shockTime_neg_of_pos hw,
    ?_, ?_, hclosed⟩
  · unfold profileGrad
    rw [Rat.lt_div_iff hd]; grind
  · unfold profileGrad
    rw [Rat.div_lt_iff hd]
    have hde : denomAt w t = 1 + t * w := rfl
    rw [hde]
    have h := Rat.mul_pos hw (Rat.mul_pos ht hw)
    grind
  · exact profile_reciprocal (by grind) (by grind)
  · intro s hs
    have hds : 0 < denomAt w s := by
      unfold denomAt
      have := Rat.mul_nonneg hs (show (0 : Rat) ≤ w by grind)
      grind
    refine ⟨by grind, ?_⟩
    unfold profileGrad
    rw [Rat.lt_div_iff hds]; grind
  · rw [hclosed, Rat.lt_div_iff hden_n]; grind
  · intro hn
    rw [hclosed, Rat.div_lt_iff hden_n]
    have hn' : (0 : Rat) < (n : Rat) := by exact_mod_cast hn
    have h := Rat.mul_pos hw
      (Rat.mul_pos (Rat.mul_pos hn' hdt) hw)
    grind

/-- Zero gradient is stationary at every step and
every time: no compression, no rarefaction, nothing
to steepen. -/
theorem gradIter_zero_grad (dt : Rat) (n : Nat) :
    gradIter dt n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gradIter_succ, ih]; exact gradStep_zero dt

/-- Step-size independence of the exact step: two half
steps equal one full step in profile terms, and
`2 * n` steps of `dt / 2` equal `n` steps of `dt`
before the shock. Refinement changes nothing, which
is exactly what the Euler step fails to do. -/
theorem gradIter_refinement {dt w : Rat}
    (hw : w < 0) (hdt : 0 < dt) (n : Nat)
    (hd : 0 < 1 + (n : Rat) * dt * w) :
    gradIter (dt / 2) (2 * n) w = gradIter dt n w := by
  have h1 := (recip_linear_decay hw hdt n hd).1
  have hd2 : 0 < 1 + ((2 * n : Nat) : Rat) * (dt / 2) * w := by
    have hcast : ((2 * n : Nat) : Rat) = 2 * (n : Rat) := by
      grind
    rw [hcast]; grind
  have h2 := (recip_linear_decay hw (by grind) (2 * n)
    hd2).1
  rw [h1, h2]
  have hcast : ((2 * n : Nat) : Rat) = 2 * (n : Rat) := by
    grind
  rw [hcast]; grind

end

end LeanPool.WaveSteepening
