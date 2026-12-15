/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.GeneralTargetMargin
public import LeanPool.FixedTargetFourierLimits.GeneralLocalIdentity

/-! General Algebraicity for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Filter Set Polynomial MeasureTheory
open scoped Topology LaurentPolynomial

namespace C153.GeneralAlgebraicity
open C153.NormalizedCompactness C153.LaurentSupport C153.FiniteSampleCH

/-- The physical general probability-target necessary algebraicity theorem.
The target is identified on the unit circle with an arbitrary integer PMF and
is analytic near 1; the manuscript's annular analyticity is stronger. The
same physical first-`q` endpoint observations, arbitrary preparations/rates,
and one common normalized Laurent coefficient subsequence are retained.
The polynomial can lose its leading spectral degree. -/
theorem probability_target_local_algebraicity {q R : ℕ} (hq : 0 < q)
    (p : PMF ℤ) (T : ℂ → ℂ)
    (hT : AnalyticAt ℂ T 1)
    (hchar : ∀ z : ℂ, ‖z‖ = 1 →
      T z = ∫ x : ℤ, z ^ x ∂p.toMeasure)
    (m : ℕ → Model q R)
    (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j)
    (he0 : Tendsto e atTop (𝓝 0))
    (happrox : ∀ j, ∀ k ∈ Finset.range (q + 1), k ≠ 0 →
      ∀ z : ℂ, ‖z‖ = 1 →
        ‖(T z)^k - (m j).endpoint z k‖ ≤ e j) :
    ∃ a : Coord q R → ℂ, ∃ F : (LaurentPolynomial ℂ)[X],
      ∃ ε : ℝ, 0 < ε ∧ ‖a‖ = 1 ∧ F = polyOfCoords a ∧ F ≠ 0 ∧
        EqOn (fun z : ℂ => C153.AnalyticComposition.finiteEvalComplex a z
          (Complex.log (T z))) 0 (Metric.ball 1 ε) := by
  have hT1 : T 1 = 1 :=
    C153.GeneralTargetMargin.normalized_of_probability_characteristic p hchar
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (C153.LocalTargetLog.logDomain_mem_nhds hT hT1)
  let ε : ℝ := min δ (1 / 2)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεhalf : ε ≤ (1 / 2 : ℝ) := min_le_right _ _
  let U : Set ℂ := Metric.ball 1 ε
  have hsubset : U ⊆ C153.LocalTargetLog.logDomain T := by
    exact (Metric.ball_subset_ball hεδ).trans hball
  have hUnz : ∀ z ∈ U, z ≠ 0 := by
    intro z hz hzero
    subst z
    have hdist : dist (0 : ℂ) 1 < ε := hz
    norm_num at hdist
    linarith
  have hell : AnalyticOnNhd ℂ (fun z => Complex.log (T z)) U := by
    intro z hz
    exact C153.LocalTargetLog.analyticOnNhd_log z (hsubset hz)
  have hmargin :=
    C153.GeneralTargetMargin.eventual_probability_target_margin p hT hchar q
  have hmargin' : ∀ᶠ n : ℕ in atTop,
      (Fintype.card (ZMod (n + 3) × Fin q) + 1 : ℝ) *
        (-(Complex.log (T (C153.CommonPhysicalZeros.rootZ n))).re) +
        |(Complex.log (T (C153.CommonPhysicalZeros.rootZ n))).im|
          < 2 * Real.pi := by
    simpa only [C153.CommonPhysicalZeros.rootZ, Nat.cast_add, Nat.cast_one]
      using hmargin
  have hexp := C153.GeneralTargetMargin.eventual_exp_log_target hT hT1
  obtain ⟨a, F, φ, ha, hF, hFne, hφ, hcoeff, hlocal⟩ :=
    C153.GeneralLocalIdentity.local_identity_of_margin hq m T
      (fun z => Complex.log (T z)) e he he0 happrox
      hmargin' hexp U Metric.isOpen_ball (convex_ball 1 ε).isPreconnected
      (Metric.mem_ball_self hε) hUnz hell
  exact ⟨a, F, ε, hε, ha, hF, hFne, hlocal⟩


end C153.GeneralAlgebraicity
