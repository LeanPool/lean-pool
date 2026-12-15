/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FixedTargetFourierLimits.BitReset
public import LeanPool.FixedTargetFourierLimits.BoundedStatesTV
public import LeanPool.FixedTargetFourierLimits.C153GeneralTV
public import LeanPool.FixedTargetFourierLimits.C153MinimumMemory
public import LeanPool.FixedTargetFourierLimits.C153PreparedClockBound
public import LeanPool.FixedTargetFourierLimits.C153QuantitativeEndpoints
public import LeanPool.FixedTargetFourierLimits.GeneralAlgebraicity
public import LeanPool.FixedTargetFourierLimits.GeneralFullFloor
public import LeanPool.FixedTargetFourierLimits.SolutionSmoothing
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_twoMass_explicit :
    ∀ (p : ℝ),
      CXS61Lean3.BitReset.twoMass p = ![1 - 3 * p * (1 - p), 2 * p * (1 - p), p * (1 - p)] :=
  _root_.CXS61Lean3.BitReset.twoMass_explicit

public theorem problem_iidTwoMass_actual_product :
    ∀ (p : ℝ) (j : Fin 3),
      CXS61Lean3.BitReset.iidTwoMass p j =
        ∑ x : (Fin 2 × Fin 2) × Fin 2 × Fin 2,
          if CXS61Lean3.BitReset.iidCount x = j then CXS61Lean3.BitReset.quadrupleMass p x
          else 0 :=
  _root_.CXS61Lean3.BitReset.iidTwoMass_actual_product

public theorem problem_adjacent_jump_covariance :
    ∀ (p : ℝ),
      ∑ x : Fin 2 × Fin 2 × Fin 2,
            CXS61Lean3.BitReset.tripleMass p x *
              (CXS61Lean3.BitReset.jump x.1 x.2.1 * CXS61Lean3.BitReset.jump x.2.1 x.2.2) -
          HMul.hMul (α := ℝ)
            (∑ x : Fin 2 × Fin 2 × Fin 2,
              CXS61Lean3.BitReset.tripleMass p x * CXS61Lean3.BitReset.jump x.1 x.2.1)
            (∑ x : Fin 2 × Fin 2 × Fin 2,
              CXS61Lean3.BitReset.tripleMass p x * CXS61Lean3.BitReset.jump x.2.1 x.2.2) =
        p * (1 - p) * (1 - 2 * p) ^ 2 :=
  _root_.CXS61Lean3.BitReset.adjacent_jump_covariance

public theorem problem_two_reset_total_variation :
    ∀ {p : ℝ},
      0 ≤ p →
        p ≤ 1 →
          1 / 2 *
              ∑ j : Fin 3,
                |CXS61Lean3.BitReset.twoMass p j - CXS61Lean3.BitReset.iidTwoMass p j| =
            2 * p * (1 - p) * (1 - 2 * p) ^ 2 :=
  _root_.CXS61Lean3.BitReset.two_reset_total_variation

public theorem problem_noisy_shift_bounded_states_tv_floor :
    ∀ (Q R : ℕ),
      0 < Q →
        ∀ (D : ℝ) (hD : 0 < D),
          ∃ (ε : ℝ),
            0 < ε ∧
              ∀ (q : ℕ),
                0 < q →
                  q ≤ Q →
                    ∀ (m : C153.FiniteSampleCH.Model q R),
                      ∃ k ∈ Finset.range (q + 1),
                        k ≠ 0 ∧
                          ε <
                            C153.FourierTV.tvDistance
                              (C153.NoisyTargetPMF.noisyShiftLaw D (le_of_lt hD) k)
                              (C153.PhysicalTimeK.physicalTimeLaw m k) :=
  _root_.C153.BoundedStatesTV.noisy_shift_bounded_states_tv_floor

public theorem problem_binMass_second_score_identity :
    ∀ (n j : ℕ) (p : ℝ),
      ((↑n : ℝ) + 2) * ((↑n : ℝ) + 1) * (p * (1 - p)) ^ 2 *
          C153VenueSmoothing.secondDiff n p j =
        C153VenueSmoothing.binMass (n + 2) p j * C153VenueSmoothing.secondScore (n + 2) p j :=
  _root_.C153VenueSmoothing.binMass_second_score_identity

public theorem problem_secondDiffL1_bound :
    ∀ (n : ℕ) {p : ℝ},
      0 < p →
        p < 1 → C153VenueSmoothing.secondDiffL1 n p ≤ √2 / (((↑n : ℝ) + 1) * p * (1 - p)) :=
  _root_.C153VenueSmoothing.secondDiffL1_bound

public theorem problem_probability_target_local_algebraicity :
    ∀ {q R : ℕ},
      0 < q →
        ∀ (p : PMF ℤ) (T : ℂ → ℂ),
          AnalyticAt ℂ T 1 →
            (∀ (z : ℂ),
                ‖z‖ = 1 →
                  T z =
                    @MeasureTheory.integral _ _ _ _ Int.instMeasurableSpace p.toMeasure
                      fun (x : ℤ) ↦ z ^ x) →
              ∀ (m : ℕ → C153.FiniteSampleCH.Model q R) (e : ℕ → ℝ),
                (∀ (j : ℕ), 0 ≤ e j) →
                  Filter.Tendsto e Filter.atTop (nhds 0) →
                    (∀ (j k : ℕ),
                        k ∈ Finset.range (q + 1) →
                          k ≠ 0 →
                            ∀ (z : ℂ), ‖z‖ = 1 → ‖T z ^ k - (m j).endpoint z k‖ ≤ e j) →
                      ∃ (a : C153.NormalizedCompactness.Coord q R → ℂ) (F :
                        Polynomial (LaurentPolynomial ℂ)) (ε : ℝ),
                        0 < ε ∧
                          ‖a‖ = 1 ∧
                            F = C153.NormalizedCompactness.polyOfCoords a ∧
                              F ≠ 0 ∧
                                Set.EqOn
                                  (fun (z : ℂ) ↦
                                    C153.AnalyticComposition.finiteEvalComplex a z
                                      (Complex.log (T z)))
                                  0 (Metric.ball 1 ε) :=
  _root_.C153.GeneralAlgebraicity.probability_target_local_algebraicity

public theorem problem_positive_fourier_floor_of_circle_winding :
    ∀ {q R : ℕ},
      0 < q →
        ∀ (p : PMF ℤ) (T : ℂ → ℂ) {σ : ℝ} (hσ : 0 < σ)
          (hT : AnalyticOnNhd ℂ T (C153.AnnularLogLift.annulus σ))
          (hTcircle : ∀ (z : ℂ), ‖z‖ = 1 → T z ≠ 0)
          (hchar :
            ∀ (z : ℂ),
              ‖z‖ = 1 →
                T z =
                  @MeasureTheory.integral _ _ _ _ Int.instMeasurableSpace p.toMeasure
                    fun (x : ℤ) ↦ z ^ x),
          C153.CircleWinding.circleWinding T
                (ContinuousOn.mono (AnalyticOnNhd.continuousOn hT)
                  (C153.CircleWinding.circle_subset_annulus hσ))
                hTcircle
                (C153.GeneralTargetMargin.normalized_of_probability_characteristic p
                  hchar) ≠
              0 →
            ∃ (δ : ℝ),
              0 < δ ∧
                ∀ (m : C153.FiniteSampleCH.Model q R),
                  ∃ k ∈ Finset.range (q + 1),
                    k ≠ 0 ∧ ∃ (z : ℂ), ‖z‖ = 1 ∧ δ < ‖T z ^ k - m.endpoint z k‖ :=
  _root_.C153.GeneralFullFloor.positive_fourier_floor_of_circle_winding

public theorem problem_positive_tv_floor_of_circle_winding :
    ∀ {q R : ℕ},
      0 < q →
        ∀ (p : PMF ℤ) (T : ℂ → ℂ) {σ : ℝ} (hσ : 0 < σ)
          (hT : AnalyticOnNhd ℂ T (C153.AnnularLogLift.annulus σ))
          (hTcircle : ∀ (z : ℂ), ‖z‖ = 1 → T z ≠ 0)
          (hchar :
            ∀ (z : ℂ),
              ‖z‖ = 1 →
                T z =
                  @MeasureTheory.integral _ _ _ _ Int.instMeasurableSpace p.toMeasure
                    fun (x : ℤ) ↦ z ^ x),
          C153.CircleWinding.circleWinding T
                (ContinuousOn.mono (AnalyticOnNhd.continuousOn hT)
                  (C153.CircleWinding.circle_subset_annulus hσ))
                hTcircle
                (C153.GeneralTargetMargin.normalized_of_probability_characteristic p
                  hchar) ≠
              0 →
            ∃ (ε : ℝ),
              0 < ε ∧
                ∀ (m : C153.FiniteSampleCH.Model q R),
                  ∃ k ∈ Finset.range (q + 1),
                    k ≠ 0 ∧
                      ε <
                        C153.FourierTV.tvDistance (C153.GeneralTV.convolutionPower p k)
                          (C153.PhysicalTimeK.physicalTimeLaw m k) :=
  _root_.C153.GeneralTV.positive_tv_floor_of_circle_winding

public theorem problem_prepared_autonomous_ring_endpoint :
    ∀ {q : ℕ},
      3 ≤ q →
        Odd q →
          ∀ (D : ℝ) (hD : 0 < D),
            ∃ (m : C153.FiniteSampleCH.Model q 1),
              (∀ (a b : Fin q) (r : ℤ),
                  m.rates a b r =
                    ((if
                            (↑a : ℕ) = ((↑b : ℕ) + 1) % q ∧
                              r = if (↑b : ℕ) + 1 = q then 1 else 0 then
                          (↑q : ℝ)
                        else 0) +
                        if a = b ∧ r = 1 then D else 0) +
                      if a = b ∧ r = -1 then D else 0) ∧
                (∀ (b : Fin q), m.preparation b = if (↑b : ℕ) = (q - 1) / 2 then 1 else 0) ∧
                  ∀ (n : ℕ),
                    0 < n →
                      C153.FourierTV.tvDistance (C153.PhysicalTimeK.physicalTimeLaw m n)
                          (C153.NoisyTargetPMF.noisyShiftLaw D (LT.lt.le hD) n) ≤
                        43 / (9 * (↑q : ℝ) * √(D * (↑n : ℝ))) + 2 / (D * (↑q : ℝ)) :=
  _root_.C153.PreparedRing.prepared_autonomous_ring_endpoint

public theorem problem_noisy_shift_explicit_finite_floor :
    ∀ {q R : ℕ} (model : C153.FiniteSampleCH.Model q R) (D : ℝ),
      0 < q →
        0 < R →
          ∀ (hD : 0 < D),
            ∃ (n : ℕ),
              1 ≤ n ∧
                n ≤ q ∧
                  C153.Memory.witnessError R D (C153.Memory.witnessProduct R q) q ≤
                    C153.FourierTV.tvDistance (C153.PhysicalTimeK.physicalTimeLaw model n)
                      (C153.NoisyTargetPMF.noisyShiftLaw D (LT.lt.le hD) n) :=
  _root_.C153.Memory.noisy_shift_explicit_finite_floor

public theorem problem_noisy_shift_certificate_asymptotics :
    ∀ {R : ℕ},
      0 < R →
        ∀ {D : ℝ},
          0 < D →
            (∀ (q : ℕ),
                0 < q →
                  0 < C153.Memory.witnessError R D (C153.Memory.witnessProduct R q) q) ∧
              Asymptotics.IsBigO (E := ℝ) (F := ℝ) Filter.atTop
                (fun (q : ℕ) ↦
                  Real.log
                      (C153.Memory.witnessError R D (C153.Memory.witnessProduct R q) q)⁻¹ -
                    4 * (↑R : ℝ) * HPow.hPow (α := ℝ) (↑q : ℝ) 2 * Real.log (↑q : ℝ))
                fun (q : ℕ) ↦ HPow.hPow (α := ℝ) (↑q : ℝ) 2 :=
  _root_.C153.Memory.noisy_shift_certificate_asymptotics

public theorem problem_minimum_phases_memory_lower_bound :
    ∀ {R : ℕ},
      0 < R →
        ∀ {D : ℝ} (hD : 0 < D),
          ENNReal.ofReal (1 / √(2 * (↑R : ℝ))) ≤
            Filter.liminf
              (fun (ε : ℝ) ↦
                ENNReal.ofReal
                  ((↑(C153.Memory.minimumPhases R D (LT.lt.le hD) ε) : ℝ) *
                    √(Real.log (Real.log (1 / ε)) / Real.log (1 / ε))))
              (nhdsWithin 0 (Set.Ioi 0)) :=
  _root_.C153.Memory.minimum_phases_memory_lower_bound
