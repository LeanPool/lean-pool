/-
Copyright (c) 2026 Yoshitsugu Kojima. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoshitsugu Kojima
-/
module

public import LeanPool.LogConcaveMoments
meta import LeanPoolLinters.Challenge

/-! # Sharp forward moment comparison for centered log-concave laws -/

challenge_pair

open Real MeasureTheory Set LogConcaveMoments

/-- The normalized absolute moments of a mean-zero log-concave density are log-convex. -/
public theorem logConvex_moments :
    ∀ {f : ℝ → ℝ}, IsLogConcave f → (∫ x, f x) = 1 → (∫ x, x * f x) = 0 →
      ConvexOn ℝ (Ici 0) fun s : ℝ => log ((1 + s) * ∫ x, |x| ^ s * f x) :=
  LogConcaveMoments.logConvex_moments

/-- The sharp forward moment comparison for densities and its equality case. -/
public theorem forward_holder :
    ∀ {f : ℝ → ℝ}, IsLogConcave f → (∫ x, f x) = 1 → (∫ x, x * f x) = 0 →
      ∀ {p q : ℝ}, 0 < p → p < q →
        (∫ x, |x| ^ p * f x) ^ (1 / p) / (∫ x, |x| ^ q * f x) ^ (1 / q) ≤
            (q + 1) ^ (1 / q) / (p + 1) ^ (1 / p) ∧
          ((∫ x, |x| ^ p * f x) ^ (1 / p) / (∫ x, |x| ^ q * f x) ^ (1 / q) =
              (q + 1) ^ (1 / q) / (p + 1) ^ (1 / p) ↔
            ∃ c > 0, f =ᵐ[volume] (Icc (-c) c).indicator fun _ => 1 / (2 * c)) :=
  LogConcaveMoments.forward_holder

/-- The sharp forward moment comparison for random variables and its equality case. -/
public theorem forward_holder_rv :
    ∀ {f : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {X : Ω → ℝ}, AEMeasurable X μ → IsLogConcave f →
      μ.map X = volume.withDensity (fun x => ENNReal.ofReal (f x)) →
      (∫ ω, X ω ∂μ) = 0 → ∀ {p q : ℝ}, 0 < p → p < q →
        (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) / (∫ ω, |X ω| ^ q ∂μ) ^ (1 / q) ≤
            (q + 1) ^ (1 / q) / (p + 1) ^ (1 / p) ∧
          ((∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) / (∫ ω, |X ω| ^ q ∂μ) ^ (1 / q) =
              (q + 1) ^ (1 / q) / (p + 1) ^ (1 / p) ↔
            ∃ c > 0, f =ᵐ[volume] (Icc (-c) c).indicator fun _ => 1 / (2 * c)) :=
  LogConcaveMoments.forward_holder_rv
