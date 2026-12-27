/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.DarkPortCompanion.Basic
public import LeanPool.DarkPortCompanion.Closure
public import LeanPool.DarkPortCompanion.Detector
public import LeanPool.DarkPortCompanion.Falsification
public import LeanPool.DarkPortCompanion.Generating

/-!
Companion to the original proposal by Fierthraix (LeanPool
issue #1545; Fierthraix/dark-port-log-convexity v1.0.0, MIT,
OpenAI Codex for Fierthraix); detector equation (B8) of
Hertz et al. (2026), DOI 10.1007/s40509-026-00402-0.  This
file states the companion's main results only; the original
theorem is not claimed.  Authors of the companion: Joe
Bolle and Kai, Apache-2.0.
-/

namespace LeanPool.DarkPortCompanion

challenge_pair

theorem detector_of_logConvex :
    ∀ {a : Nat → Rat} (_ha : NonnegSeq a)
        (_h : LogConvex a) (n : Nat),
        DetectorBound (a n) (a (n + 1)) (a (n + 2))
    := LeanPool.DarkPortCompanion.detector_of_logConvex

theorem detector_constant_two_sharp :
    DetectorBound 1 2 2
          ∧ detectorSlack 1 2 2 = 0
          ∧ ∀ C : Rat, C < 2 → ¬ (2 * 2 ≤ C * 1 * 2)
    := LeanPool.DarkPortCompanion.detector_constant_two_sharp

theorem detector_zero_forces_middle_zero :
    ∀ {p0 p1 p2 : Rat}
        (_h : DetectorBound p0 p1 p2) (_h0 : p0 = 0 ∨ p2 = 0),
        p1 = 0
    := LeanPool.DarkPortCompanion.detector_zero_forces_middle_zero

theorem logConvex_add :
    ∀ {a b : Nat → Rat}
        (_ha : NonnegSeq a) (_hb : NonnegSeq b)
        (_hca : LogConvex a) (_hcb : LogConvex b),
        LogConvex (addSeq a b)
    := LeanPool.DarkPortCompanion.logConvex_add

theorem logConvex_mix :
    ∀ {a b : Nat → Rat} {w : Rat}
        (_ha : NonnegSeq a) (_hb : NonnegSeq b)
        (_hca : LogConvex a) (_hcb : LogConvex b)
        (_hw0 : 0 ≤ w) (_hw1 : w ≤ 1),
        LogConvex (mixSeq w a b)
    := LeanPool.DarkPortCompanion.logConvex_mix

theorem logConvex_prod :
    ∀ {a b : Nat → Rat}
        (_hca : LogConvex a) (_hcb : LogConvex b),
        LogConvex (prodSeq a b)
    := LeanPool.DarkPortCompanion.logConvex_prod

theorem logConvex_affine_loss_reindex :
    ∀ {a : Nat → Rat}
        (_h : LogConvex a) (c eta : Rat) (m : Nat),
        LogConvex (fun n => c * eta ^ n * a (n + m))
    := LeanPool.DarkPortCompanion.logConvex_affine_loss_reindex

theorem logConvex_stride_two :
    ∀ {a : Nat → Rat}
        (_ha : PosSeq a) (_h : LogConvex a) (m : Nat),
        LogConvex (strideSeq 2 m a)
    := LeanPool.DarkPortCompanion.logConvex_stride_two

theorem quad_deriv_detector_iff :
    ∀ (p0 p1 p2 : Rat),
        quadDeriv p0 p1 p2 0 * quadDeriv p0 p1 p2 0
            ≤ quad p0 p1 p2 0 * quadSecond p0 p1 p2 0
          ↔ DetectorBound p0 p1 p2
    := LeanPool.DarkPortCompanion.quad_deriv_detector_iff

theorem quad_discriminant_sign :
    ∀ {p0 p1 p2 x : Rat}
        (_h2 : 0 ≤ p2) (_hx : x ≤ 0) (_hxp : 0 ≤ p1 + p2 * x)
        (_h : DetectorBound p0 p1 p2),
        quadDeriv p0 p1 p2 x * quadDeriv p0 p1 p2 x
          ≤ quad p0 p1 p2 x * quadSecond p0 p1 p2 x
        ∧ quad p0 p1 p2 x * quadSecond p0 p1 p2 x
            - quadDeriv p0 p1 p2 x * quadDeriv p0 p1 p2 x
          = detectorSlack p0 p1 p2 - 2 * p1 * p2 * x
            - 2 * (p2 * p2) * (x * x)
    := LeanPool.DarkPortCompanion.quad_discriminant_sign

theorem affine_substitution_preserves_deriv_bound :
    ∀ {p0 p1 p2 alpha beta x : Rat}
        (_h : quadDeriv p0 p1 p2 (alpha + beta * x)
              * quadDeriv p0 p1 p2 (alpha + beta * x)
            ≤ quad p0 p1 p2 (alpha + beta * x)
              * quadSecond p0 p1 p2 (alpha + beta * x)),
        (beta * quadDeriv p0 p1 p2 (alpha + beta * x))
            * (beta * quadDeriv p0 p1 p2 (alpha + beta * x))
          ≤ quad p0 p1 p2 (alpha + beta * x)
            * ((beta * beta)
              * quadSecond p0 p1 p2 (alpha + beta * x))
    := LeanPool.DarkPortCompanion.affine_substitution_preserves_deriv_bound

theorem derivative_coeff_factor_sharp :
    ∀ {a : Nat → Rat}
        (_h : LogConvex a),
        derivCoeff a 1 * derivCoeff a 1
            ≤ (4 / 3) * derivCoeff a 0 * derivCoeff a 2
          ∧ derivCoeff (fun _ => 1) 1
              * derivCoeff (fun _ => 1) 1
            = (4 / 3) * derivCoeff (fun _ => 1) 0
              * derivCoeff (fun _ => 1) 2
          ∧ ∀ C : Rat, C < 4 / 3 →
              ¬ (derivCoeff (fun _ => 1) 1
                  * derivCoeff (fun _ => 1) 1
                ≤ C * derivCoeff (fun _ => 1) 0
                  * derivCoeff (fun _ => 1) 2)
    := LeanPool.DarkPortCompanion.derivative_coeff_factor_sharp

theorem interval_falsification :
    ∀ {p0 p1 p2 L U0 U2 : Rat}
        (_hL : 0 ≤ L) (_hU0 : 0 ≤ U0) (_hp0 : 0 ≤ p0)
        (_hp2 : 0 ≤ p2) (_h1 : L ≤ p1) (_h0 : p0 ≤ U0)
        (_h2 : p2 ≤ U2) (_hviol : 2 * U0 * U2 < L * L),
        ¬ DetectorBound p0 p1 p2
    := LeanPool.DarkPortCompanion.interval_falsification

theorem finite_observations_not_identify_tail :
    ∀ (N : Nat),
        ∃ a b : Nat → Rat,
          (∀ n, n ≤ N → a n = b n)
          ∧ a (N + 1) ≠ b (N + 1)
          ∧ LogConvex a ∧ ¬ LogConvex b ∧ NonnegSeq b
    := LeanPool.DarkPortCompanion.finite_observations_not_identify_tail

theorem capstone_dark_port_companion :
    (∀ (a : Nat → Rat), NonnegSeq a → LogConvex a →
      ∀ n, DetectorBound (a n) (a (n + 1)) (a (n + 2)))
    ∧ (DetectorBound 1 2 2 ∧ detectorSlack 1 2 2 = 0
      ∧ ∀ C : Rat, C < 2 → ¬ (2 * 2 ≤ C * 1 * 2))
    ∧ (∀ {p0 p1 p2 : Rat}, DetectorBound p0 p1 p2 →
        p0 = 0 ∨ p2 = 0 → p1 = 0)
    ∧ (∀ {a b : Nat → Rat}, NonnegSeq a → NonnegSeq b →
        LogConvex a → LogConvex b → LogConvex (addSeq a b))
    ∧ (∀ {a b : Nat → Rat} {w : Rat}, NonnegSeq a →
        NonnegSeq b → LogConvex a → LogConvex b →
        0 ≤ w → w ≤ 1 → LogConvex (mixSeq w a b))
    ∧ (∀ {a b : Nat → Rat}, LogConvex a → LogConvex b →
        LogConvex (prodSeq a b))
    ∧ (∀ {a : Nat → Rat}, LogConvex a → ∀ (c eta : Rat)
        (m : Nat),
        LogConvex (fun n => c * eta ^ n * a (n + m)))
    ∧ (∀ {a : Nat → Rat}, PosSeq a → LogConvex a →
        ∀ m, LogConvex (strideSeq 2 m a))
    ∧ (∀ p0 p1 p2 : Rat,
        quadDeriv p0 p1 p2 0 * quadDeriv p0 p1 p2 0
            ≤ quad p0 p1 p2 0 * quadSecond p0 p1 p2 0
          ↔ DetectorBound p0 p1 p2)
    ∧ (∀ {p0 p1 p2 x : Rat}, 0 ≤ p2 → x ≤ 0 →
        0 ≤ p1 + p2 * x → DetectorBound p0 p1 p2 →
        quadDeriv p0 p1 p2 x * quadDeriv p0 p1 p2 x
          ≤ quad p0 p1 p2 x * quadSecond p0 p1 p2 x)
    ∧ (∀ {p0 p1 p2 alpha beta x : Rat},
        quadDeriv p0 p1 p2 (alpha + beta * x)
            * quadDeriv p0 p1 p2 (alpha + beta * x)
          ≤ quad p0 p1 p2 (alpha + beta * x)
            * quadSecond p0 p1 p2 (alpha + beta * x) →
        (beta * quadDeriv p0 p1 p2 (alpha + beta * x))
            * (beta * quadDeriv p0 p1 p2 (alpha + beta * x))
          ≤ quad p0 p1 p2 (alpha + beta * x)
            * ((beta * beta)
              * quadSecond p0 p1 p2 (alpha + beta * x)))
    ∧ (∀ {a : Nat → Rat}, LogConvex a →
        derivCoeff a 1 * derivCoeff a 1
          ≤ (4 / 3) * derivCoeff a 0 * derivCoeff a 2)
    ∧ (∀ {p0 p1 p2 L U0 U2 : Rat}, 0 ≤ L → 0 ≤ U0 →
        0 ≤ p0 → 0 ≤ p2 → L ≤ p1 → p0 ≤ U0 → p2 ≤ U2 →
        2 * U0 * U2 < L * L → ¬ DetectorBound p0 p1 p2)
    ∧ (∀ N : Nat, ∃ a b : Nat → Rat,
        (∀ n, n ≤ N → a n = b n)
        ∧ a (N + 1) ≠ b (N + 1)
        ∧ LogConvex a ∧ ¬ LogConvex b)
    := LeanPool.DarkPortCompanion.capstone_dark_port_companion

end LeanPool.DarkPortCompanion
