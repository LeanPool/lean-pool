/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.WaveSteepening.Basic
public import LeanPool.WaveSteepening.Conservation
public import LeanPool.WaveSteepening.Falsification
public import LeanPool.WaveSteepening.Gradient
public import LeanPool.WaveSteepening.Shock

namespace LeanPool.WaveSteepening

challenge_pair


theorem flux_jump_factorization_challenge (a b : Rat) :
    flux b - flux a = shockSpeed a b * (b - a)
      ∧ flux b - flux a = ((a + b) / 2) * jump a b
      ∧ (b < a → 0 < a + b → flux b < flux a)
      ∧ (a < b → 0 < a + b → flux a < flux b)
      ∧ (a = b → flux b - flux a = 0) := by
  apply flux_jump_factorization <;> assumption

theorem grad_step_reciprocal_challenge {dt w : Rat}
    (hw : w ≠ 0) (hd : 1 + dt * w ≠ 0) :
    1 / gradStep dt w = 1 / w + dt
      ∧ gradStep dt w = w * (1 / (1 + dt * w))
      ∧ gradStep dt w ≠ 0 := by
  apply grad_step_reciprocal <;> assumption

theorem recip_linear_decay_challenge {dt w : Rat}
    (hw : w < 0) (hdt : 0 < dt) (n : Nat)
    (hd : 0 < 1 + (n : Rat) * dt * w) :
    gradIter dt n w = w / (1 + (n : Rat) * dt * w)
      ∧ 1 / gradIter dt n w = 1 / w + (n : Rat) * dt
      ∧ gradIter dt n w < 0
      ∧ 1 / w ≤ 1 / gradIter dt n w
      ∧ 1 / gradIter dt n w < 0 := by
  apply recip_linear_decay <;> assumption

theorem gradient_amplification_bounds_challenge {dt w : Rat}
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
  apply gradient_amplification_bounds <;> assumption

theorem uniform_slope_euler_update_challenge {lam w : Rat}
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
  apply uniform_slope_euler_update <;> assumption

theorem euler_exact_comparison_challenge {dt w : Rat}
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
  apply euler_exact_comparison <;> assumption

theorem rarefaction_decay_no_shock_challenge {w t dt : Rat}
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
  apply rarefaction_decay_no_shock <;> assumption

theorem shock_time_slope_enclosure_challenge {w a b : Rat}
    (ha : 0 < a) (hab : a ≤ b)
    (hlo : -b ≤ w) (hhi : w ≤ -a) :
    1 / b ≤ shockTime w
      ∧ shockTime w ≤ 1 / a
      ∧ shockTime (-b) = 1 / b
      ∧ shockTime (-a) = 1 / a
      ∧ (∀ t : Rat, t < 1 / b → 0 < denomAt w t)
      ∧ (∀ t : Rat, 1 / a < t → denomAt w t < 0)
      ∧ w < 0 ∧ 0 < shockTime w := by
  apply shock_time_slope_enclosure <;> assumption

theorem blowup_unbounded_before_shock_challenge {w : Rat}
    (hw : w < 0) (M : Rat) :
    ∃ t : Rat, 0 < t ∧ t < shockTime w
      ∧ profileGrad w t < -M
      ∧ profileGrad w t < w := by
  apply blowup_unbounded_before_shock <;> assumption

theorem characteristic_crossing_order_challenge {x1 x2 u1 u2 : Rat}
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
  apply characteristic_crossing_order <;> assumption

theorem no_smooth_continuation_challenge {x1 x2 u1 u2 w : Rat}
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
  apply no_smooth_continuation <;> assumption

theorem entropy_lax_iff_challenge (a b : Rat) :
    (b < shockSpeed a b ∧ shockSpeed a b < a ↔ b < a)
      ∧ (a < shockSpeed a b ∧ shockSpeed a b < b
          ↔ a < b)
      ∧ (a = b → shockSpeed a b = a)
      ∧ (a ≠ b → shockSpeed a b
          = (flux b - flux a) / (b - a))
      ∧ (b < a → 0 < a - b)
      ∧ (a < b → ¬ (b < shockSpeed a b
          ∧ shockSpeed a b < a)) := by
  apply entropy_lax_iff <;> assumption

theorem conservation_telescoping_challenge (lam : Rat)
    (u : Nat -> Rat) (n : Nat) :
    segmentTotal (fun i => siteUpdate lam u i) n
        = segmentTotal u n
          - lam * (flux (u n) - flux (u 0))
      ∧ totalFluxDiff u n = flux (u n) - flux (u 0)
      ∧ totalJump u n = u n - u 0 := by
  apply conservation_telescoping <;> assumption

theorem conservation_boundary_flux_challenge {lam : Rat}
    (u : Nat -> Rat) (n : Nat) :
    (flux (u n) = flux (u 0) →
        segmentTotal (fun i => siteUpdate lam u i) n
          = segmentTotal u n)
      ∧ (u n = u 0 →
          segmentTotal (fun i => siteUpdate lam u i) n
            = segmentTotal u n)
      ∧ (lam ≠ 0 →
          (segmentTotal (fun i => siteUpdate lam u i) n
              = segmentTotal u n
            ↔ flux (u n) = flux (u 0)))
      ∧ (0 < lam → flux (u 0) < flux (u n) →
          segmentTotal (fun i => siteUpdate lam u i) n
            < segmentTotal u n)
      ∧ (0 < lam → flux (u n) < flux (u 0) →
          segmentTotal u n
            < segmentTotal (fun i => siteUpdate lam u i)
                n) := by
  apply conservation_boundary_flux <;> assumption

theorem slope_recovery_identifiability_challenge :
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
  apply slope_recovery_identifiability <;> assumption

theorem falsification_kill_criteria_challenge :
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
  apply falsification_kill_criteria <;> assumption

theorem capstone_wave_steepening_challenge :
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
  apply capstone_wave_steepening <;> assumption

end LeanPool.WaveSteepening
