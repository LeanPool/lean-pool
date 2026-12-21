/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.Existence.RealWindowCover
public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.Metric
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.Modification
import Mathlib.Tactic

/-! # Continuous modifications on bounded real windows -/

@[expose] public section

namespace PathLaws

open MeasureTheory Set Filter
open scoped ENNReal

universe u v

/-- The metric Kolmogorov–Chentsov theorem gives a measurable continuous-path
modification on each closed bounded real window, as used in `thm:KC` and
`prop:polyexist`. -/
theorem exists_window_modification
    {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {S : Type u} [MetricSpace S] [CompleteSpace S] [TopologicalSpace.SeparableSpace S]
    [MeasurableSpace S] [BorelSpace S] :
    ∀ (I : Set ℝ), IsClosed I → ∀ (R : ℝ), 0 < R →
    ∀ (X : ↥I → Ω → S), (∀ u, Measurable (X u)) →
    ∀ A ν q : ℝ, 0 ≤ A → 0 < ν → 1 < q →
    (∀ u v : ↥{u : ↥I | abs (u : ℝ) ≤ R},
      (∫⁻ ω, ENNReal.ofReal (dist (X u.val ω) (X v.val ω) ^ ν) ∂μ) ≤
        ENNReal.ofReal (A * dist u v ^ q)) →
    ∃ Y : Ω → C(↥{u : ↥I | abs (u : ℝ) ≤ R}, S),
      Measurable Y ∧ ∀ u, ∀ᵐ ω ∂μ, Y ω u = X u.val ω := by
  intro I hI R hR X hX A ν q hA hν hq hmom
  let W := ↥{u : ↥I | abs (u : ℝ) ≤ R}
  let : LocallyCompactSpace ↥I := hI.locallyCompactSpace
  let : LocallyCompactSpace W :=
    (isClosed_le continuous_subtypeVal.abs continuous_const).locallyCompactSpace
  -- Use covering exponent one and a strictly positive enlarged moment constant.
  obtain ⟨hTB, hcov⟩ := real_window_coveringNumber_le I hI R hR
  obtain ⟨L, hKC⟩ := kolmogorov_chentsov_metric (4 * R) 1 ν q
    (by positivity) (by norm_num) hν hq
  obtain ⟨Z, hZm, hZae, hZh, _⟩ := hKC W hTB hcov S Ω μ
    (fun u => X u.val) (fun u => hX u.val) (A + 1) (by linarith) (fun u v =>
      (hmom u v).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (dist_nonneg) _))))
  -- A positive admissible Hölder exponent gives continuity of every sample path.
  let θ : ℝ := ((q - 1) / ν) / 2
  have hθ : θ ∈ Ioo 0 ((q - 1) / ν) := by
    have hp : 0 < (q - 1) / ν := div_pos (sub_pos.mpr hq) hν
    dsimp [θ]
    constructor <;> linarith
  have hZc (ω : Ω) : Continuous (fun u => Z u ω) := by
    obtain ⟨K, hK⟩ := hZh ω θ hθ
    exact (uniformContinuous_of_dist_le_mul_rpow hθ.1 hK).continuous
  -- Bundle the paths; evaluation measurability gives path-space measurability.
  refine ⟨fun ω => ⟨fun u => Z u ω, hZc ω⟩,
    ContinuousMap.measurable_iff_eval.mpr hZm, hZae⟩

end PathLaws

end
