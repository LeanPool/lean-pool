/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.VenNullClockRoundRates.LocalMask
public import LeanPool.VenNullClockRoundRates.ThreeRead
public import LeanPool.VenNullClockRoundRates.VenRateUpperRoundRates
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_matching_round_class_rates :
    ∀ {a b d : ℝ},
      0 < a →
        0 < b →
          0 < d →
            d ≤ 1 →
              ∃ (C : ℝ) (c : ℝ) (M₀ : ℝ),
                0 < C ∧
                  0 < c ∧
                    1 < M₀ ∧
                      ∀ M ≥ M₀,
                        have lower := Real.exp (-C * Real.log M * Real.log (Real.log M));
                        have upper := Real.exp (-c * Real.log M * Real.log (Real.log M));
                        (lower ≤
                            VenRateUpper.roundClassGap a b d M
                              fun (_x : VenMask.UnitSphere → ℝ) ↦ True) ∧
                          (VenRateUpper.roundClassGap a b d M
                                fun (_x : VenMask.UnitSphere → ℝ) ↦ True) ≤
                              upper ∧
                            lower ≤
                                VenRateUpper.roundClassGap a b d M
                                  VenRateUpper.AmbientSmooth ∧
                              VenRateUpper.roundClassGap a b d M
                                  VenRateUpper.AmbientSmooth ≤
                                upper :=
  _root_.VenRateUpper.matching_round_class_rates

public theorem problem_smooth_round_common_profile_error :
    ∀ {a b θ : ℝ},
      0 < a →
        0 < b →
          0 < 1 - Real.cos θ ^ 2 →
            ∃ (c : ℝ) (M₁ : ℝ),
              0 < c ∧
                1 < M₁ ∧
                  ∀ M ≥ M₁,
                    ∃ (W : ℝ × ℝ × ℝ → ℝ),
                      ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) W ∧
                        (∀ (y : VenMask.UnitSphere),
                            2 ≤ W y.val ∧ W y.val ≤ M) ∧
                          VenRateUpper.dataDistance VenRateUpper.roundArea
                              (fun (y : VenMask.UnitSphere) ↦ W y.val)
                              (fun (y : VenMask.UnitSphere) ↦ W y.val) θ b a ≤
                            Real.exp (-c * Real.log M * Real.log (Real.log M)) :=
  _root_.VenRateUpper.smooth_round_common_profile_error

public theorem problem_split_certificate :
    VenSplit.SplitCertificate :=
  _root_.VenSplit.split_certificate

public theorem problem_split_integral.{u_1} :
    ∀ {Ω : Type u_1} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
      {A B w : Ω → ℝ} {t : ℝ},
      VenSplit.ThreeIntegrable μ A B w t →
        VenSplit.split μ A B w t =
          ∫ (y : Ω),
            w y *
              (Real.exp (t * VenSplit.energy (A y)) -
                  Real.exp (t * VenSplit.energy (B y))) ^
                2 ∂μ :=
  _root_.VenSplit.split_integral

public theorem problem_reading_error :
    ∀ {hi mid lo x y z ε : ℝ},
      |hi - x| ≤ ε →
        |mid - y| ≤ ε →
          |lo - z| ≤ ε → |VenSplit.contrast hi mid lo - VenSplit.contrast x y z| ≤ 4 * ε :=
  _root_.VenSplit.reading_error

public theorem problem_sphere_local_masking :
    VenMask.SphereMaskingCertificate :=
  _root_.VenMask.sphere_local_masking
