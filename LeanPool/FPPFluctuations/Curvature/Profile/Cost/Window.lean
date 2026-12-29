/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPFluctuations.Lattice.PowDeduce
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Angular
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Combine
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Large
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Radius
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.RegFlat.Support
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform comparison of passage and strip times with the tangent profile (pl:2467–2489). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The statement assumed as `h_profileE_profileK_bounds_of_useful` in
`profile_cost_window_of_useful_of_inputs`. -/
private abbrev ProfileEProfileKBoundsOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ p₀ p₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 0 < c ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s →
        (∀ B : ℝ, 1 ≤ B → B * scaleU μ s t ≤ u₀ →
          c * B ^ p₀ * scaleR μ s t ≤ profileE μ t s B ∧
          profileE μ t s B ≤ C * B ^ p₁ * scaleR μ s t) ∧
        (∀ y : ℝ, 0 ≤ profileK μ t s y ∧
          profileK μ t s y ≤ C * (1 + |y| / scaleW μ s t) ^ p₁ * scaleR μ s t)

/-- The statement assumed as `h_profileK_lipschitz_of_useful` in
`profile_cost_window_of_useful_of_inputs`. -/
private abbrev ProfileKLipschitzOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw
      F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (C₀ : ℝ) (_hC₀ : 1 ≤ C₀),
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s B : ℝ, 1 ≤ s → 1 ≤ B →
      B * scaleU μ s t ≤ c₀ → ∀ a : ℝ, 0 < a → a < 1 / 10 → ∀ l y l' y' : ℝ,
      s / 2 ≤ l → l ≤ 5 * s → |y| ≤ C₀ * B * scaleW μ s t →
      |l' - l| ≤ a * s → |y' - y| ≤ a * B * scaleW μ s t →
      |profileK μ t l' y' - profileK μ t l y| ≤ C * a * profileE μ t s B

/-- The statement assumed as `h_tangent_secondDiff_scaleR_powers_of_useful` in
`profile_cost_window_of_useful_of_inputs`. -/
private abbrev TangentSecondDiffScaleRPowersOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ p₀ p₁ β₀ β₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 1 / 10 ≤ β₀ ∧ β₀ ≤ β₁ ∧ β₁ < 1 / 2 ∧
      0 < c ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 →
        (∀ u : ℝ, 0 < u → u ≤ u₀ →
          0 < secondDiff μ t u ∧
          c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) u ∧
          regTangent μ t (deriv (slopeCost μ) t) u ≤ C * secondDiff μ t u ∧
          c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) (-u) ∧
          regTangent μ t (deriv (slopeCost μ) t) (-u) ≤ C * secondDiff μ t u ∧
          c * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u))) ≤
            secondDiff μ t u ∧
          secondDiff μ t u ≤
            C * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u)))) ∧
        (∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ →
          c * (v / u) ^ p₀ * secondDiff μ t u ≤ secondDiff μ t v ∧
          secondDiff μ t v ≤ C * (v / u) ^ p₁ * secondDiff μ t u) ∧
        (∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ β₀ * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ C * (s / r) ^ β₁ * scaleR μ r t)

/-- The statement assumed as `h_measure_stripTime_sub_passageTime_stretched_of_useful` in
`profile_cost_window_of_useful_of_inputs`. -/
private abbrev MeasureStripTimeSubPassageTimeStretchedOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0)
      [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (M : ℝ),
    ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ x y : Vertex 1, x.1 + 2 ≤ y.1 →
      |((y.2 0 - x.2 0 : ℤ) : ℝ)| ≤ M * ((y.1 - x.1 : ℤ) : ℝ) → ∀ v : ℝ, 1 ≤ v →
      P {ω | v < (stripTime x.1 y.1 ω x y).toReal - (passageTime ω x y : ℝ)} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))

/-- The statement assumed as `h_scaleR_growth` in `profile_cost_window_of_useful_of_inputs`. -/
private abbrev ScaleRGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The statement assumed as `h_width_bounds_and_abs_symmSecant_sub_le` in
`profile_cost_window_of_useful_of_inputs`. -/
private abbrev WidthBoundsAndAbsSymmSecantSubLeInput : Prop :=
    ∀ (μ : PtNorm 1) {s q w : ℝ} (_hs : 0 < s)
    (_hw : 0 < w) (t : ℝ) (_hq : scaleR μ s t ≤ q) (_heq : s * secondDiff μ t (w / s) = q)
    {b : ℝ} (_hb : ∀ y : ℝ, slopeCost μ t + b * (y - t) ≤ slopeCost μ y),
    scaleR μ s t ^ 2 ≤ w ∧ w ≤ q * scaleR μ s t ∧ q * scaleR μ s t ≤ q ^ 2 ∧
      |symmSecant μ t (w / s) - b| ≤ q / w

/-- The statement assumed as `h_measure_pair_tail_of_abs_le` in
`profile_cost_window_of_useful_of_inputs`. -/
private abbrev MeasurePairTailOfAbsLeInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ) (_hT : 1 ≤ T) (K : ℝ) (_hK : 1 ≤ K),
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ T →
      ∀ n : ℕ, 1 ≤ n → ∀ q w : ℝ, 0 < q → 0 < w → envelopeB μ (1 / 10) 1 n t ≤ K * q →
      w ≤ q ^ 2 →
      ∀ a i : ℤ, ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ, |(j : ℝ) / m| ≤ 2 * T →
      ∀ v : ℝ, 1 ≤ v →
        P {ω | C * q * v ^ 2 * (intTimeFactor ((m : ℝ) / n) +
            Real.sqrt (|(j - t * m) / w|)) <
          |(passageTime ω (vtx a i) (vtx (a + m) (i + j)) : ℝ) -
            m * slopeCost μ ((j : ℝ) / m)|} ≤ ENNReal.ofReal (Real.exp (-v))

/-- The statement assumed as `h_measure_free_connect_of_abs_le` in
`profile_cost_window_of_useful_of_inputs`. -/
private abbrev MeasureFreeConnectOfAbsLeInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ) (_hT : 1 ≤ T) (_hT₂ : T ≤ 2)
    (K : ℝ) (_hK : 1 ≤ K),
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 / 32 ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ T →
        ∀ n : ℕ, n₀ ≤ n → ∀ q w : ℝ, ∀ hq : 0 < q,
        0 < w → scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t →
        envelopeB μ (1 / 10) 1 n t ≤ K * q →
        (n : ℝ) * secondDiff μ t (w / n) = q →
        ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
          P {ω | ∃ d : Vertex 1, |(d.1 : ℝ) - a * n| ≤ θ * a * n ∧
            |(d.2 0 : ℝ) - t * d.1| ≤ θ * a * w ∧
            (C * a ^ (1 / 10 : ℝ) * v ^ 2 <
                intFreeCost μ t (symmSecant μ t (w / n)) q hq ω x (x + d) ∨
              C * a ^ (1 / 10 : ℝ) * v ^ 2 <
                intFreeCost μ t (symmSecant μ t (w / n)) q hq ω (x - d) x)} ≤
            ENNReal.ofReal (C * Real.exp (-v))

/-- The statement assumed as `h_slopeCost_power_of_useful` in
`profile_cost_window_of_useful_of_inputs`. -/
private abbrev SlopeCostPowerOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ Pw c α C : ℝ, 2 ≤ Pw ∧ 0 < c ∧ 0 < α ∧ α ≤ 1 ∧ 0 < C ∧
      Differentiable ℝ (slopeCost μ) ∧
      (∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, |u| ≤ 1 →
        c * |u| ^ Pw ≤ slopeCost μ (t + u) - slopeCost μ t - deriv (slopeCost μ) t * u) ∧
      StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1} ∧
      IsC1HolderOnCircle μ α ∧
      (∀ z : Pt 1, z ≠ 0 → DifferentiableAt ℝ (powDualCost μ) z) ∧
      (∀ z z' : Pt 1, ‖z‖ = 1 → ‖z'‖ = 1 →
        ‖fderiv ℝ (powDualCost μ) z - fderiv ℝ (powDualCost μ) z'‖ ≤ C * ‖z - z'‖ ^ α)

/-- The statement assumed as `h_strictConvex_timeConstant_of_useful` in
`profile_cost_window_of_useful_of_inputs`. -/
private abbrev StrictConvexTimeConstantOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}

/-- The conclusion of `profile_cost_window_of_useful_of_inputs`. -/
private abbrev ProfileCostWindowOfUsefulOfInputsConclusion (P : Measure (Config 1))
    (μ : PtNorm 1) : Prop :=
    ∃ uₛ : ℝ, 0 < uₛ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 2 ≤ s →
      ∀ a h : ℝ, ∃ Z : Config 1 → ℝ, Measurable Z ∧ (∀ ω, 1 ≤ Z ω) ∧
        (∀ v : ℝ, 1 ≤ v → P {ω | v < Z ω} ≤ ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))) ∧
        ∀ᵐ ω ∂P, ∀ x y : Vertex 1, a ≤ x.1 → (y.1 : ℝ) ≤ a + 8 * s →
          s ≤ ((y.1 - x.1 : ℤ) : ℝ) → ((y.1 - x.1 : ℤ) : ℝ) ≤ 4 * s →
          (1 - ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) -
              C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t ≤
            (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ∧
          (|lineOffset t 0 (y - x)| ≤ uₛ * ((y.1 - x.1 : ℤ) : ℝ) →
            (stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
              (1 + ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
                C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t ∧
            (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
              (1 + ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
                C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t)

/-- The proof of `profile_cost_window_of_useful_of_inputs`, stated with names for its long
hypotheses and its conclusion. -/
private theorem profile_cost_window_of_useful_of_inputs_core
    (h_profileE_profileK_bounds_of_useful : ProfileEProfileKBoundsOfUsefulInput)
    (h_profileK_lipschitz_of_useful : ProfileKLipschitzOfUsefulInput)
    (h_tangent_secondDiff_scaleR_powers_of_useful : TangentSecondDiffScaleRPowersOfUsefulInput)
    (h_measure_stripTime_sub_passageTime_stretched_of_useful :
      MeasureStripTimeSubPassageTimeStretchedOfUsefulInput) (h_scaleR_growth : ScaleRGrowthInput)
    (h_width_bounds_and_abs_symmSecant_sub_le : WidthBoundsAndAbsSymmSecantSubLeInput)
    (h_measure_pair_tail_of_abs_le : MeasurePairTailOfAbsLeInput)
    (h_measure_free_connect_of_abs_le : MeasureFreeConnectOfAbsLeInput)
    (h_slopeCost_power_of_useful : SlopeCostPowerOfUsefulInput)
    (h_strictConvex_timeConstant_of_useful : StrictConvexTimeConstantOfUsefulInput)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ProfileCostWindowOfUsefulOfInputsConclusion P μ := by
  unfold ProfileCostWindowOfUsefulOfInputsConclusion
  obtain ⟨p, _, cP, _, δP, hp, _, hcP, _, hδP, hpower⟩ := h_profileE_profileK_bounds_of_useful F hU
    P hP μ hμ
  obtain ⟨δL, L, hδL, hL, hlip⟩ := h_profileK_lipschitz_of_useful F hU P hP μ hμ 1 le_rfl
  obtain ⟨_, p₁, _, β, ct, Ct, δt, _, _, _, _, hβ, hct, hCt, hδt, hscale⟩ :=
    h_tangent_secondDiff_scaleR_powers_of_useful F hU P hP μ hμ
  obtain ⟨cS, CS, θS, hcS, hCS, hθS, hstrip⟩ :=
    h_measure_stripTime_sub_passageTime_stretched_of_useful F hU P hP μ hμ 3
  obtain ⟨cR, hcR, hR⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨_, _, _, _, _, _, _, _, _, hd, _⟩ := h_slopeCost_power_of_useful F hU P hP μ hμ
  have hStrict := h_strictConvex_timeConstant_of_useful F hU P hP μ hμ
  let δ := min 1 (min δP (min δL δt))
  have hδ : 0 < δ := lt_min one_pos (lt_min hδP (lt_min hδL hδt))
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδp : δ ≤ δP := (min_le_right _ _).trans (min_le_left _ _)
  have hδl : δ ≤ δL := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδt' : δ ≤ δt := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let u := min (1 / 16) (δ / 4)
  have hu : 0 < u := lt_min (by norm_num) (by positivity)
  have hu' : u ≤ 1 / 16 := min_le_left _ _
  have huδ : 4 * u ≤ δ := by have H := min_le_right (1 / 16) (δ / 4); linarith only [H]
  have hut : u ≤ δt := (by linarith only [huδ, hu] : u ≤ δ).trans hδt'
  have htangent (t : ℝ) (ht : |t| ≤ 5 / 4) (v : ℝ) (hv : 0 < v) (hv' : v ≤ δt) :
      ct * secondDiff μ t v ≤ regTangent μ t (deriv (slopeCost μ) t) v ∧
        ct * secondDiff μ t v ≤ regTangent μ t (deriv (slopeCost μ) t) (-v) := by
    obtain ⟨_, hpos, _, hneg, _⟩ := (hscale t ht).1 v hv hv'
    exact ⟨hpos, hneg⟩
  obtain ⟨kFar, hkFar, hFar⟩ := profileCost_K_far_norm_lower μ hStrict hu hct
    (fun t ht => htangent t ht u hu hut)
  let k := ct / (2 * Ct * (4 : ℝ) ^ p₁)
  have hk : 0 < k := by dsimp [k]; positivity
  let K := max 1 cR⁻¹
  have hK : 1 ≤ K := le_max_left _ _
  obtain ⟨D, hD, hpair⟩ := h_measure_pair_tail_of_abs_le F hU P hP μ hμ
    (5 / 4) (by norm_num) K hK
  obtain ⟨U, θ, hU₀, hθ, hθ', hconnect⟩ := h_measure_free_connect_of_abs_le F hU P hP μ hμ
    (5 / 4) (by norm_num) (by norm_num) K hK
  obtain ⟨T, hT, hSmallU⟩ := profileCost_scaleU_le_eventually μ hCt hβ
    (fun t ht s hs => by
      simpa only [div_one] using ((hscale t ht).2.2 1 s le_rfl hs).2) hδ
  obtain ⟨D₀, hD₀, hscale₀⟩ := profileCost_scaleR_one_upper μ
  have hWidth (t : ℝ) (ht : |t| ≤ 5 / 4) (s : ℝ) (hs : 1 ≤ s) :
      scaleW μ s t ≤ max 1 (D₀ ^ 2) * s := by
    have H := (hR t ht 1 s le_rfl hs).2.1
    rw [div_one] at H
    have hs₀ := zero_lt_one.trans_le hs
    have Hr := (FPPLattice.Provider.scaleR_spec μ hs₀ t).1
    calc
      scaleW μ s t ≤ (Real.sqrt s * D₀) ^ 2 :=
        pow_le_pow_left₀ Hr.le (H.trans (mul_le_mul_of_nonneg_left (hscale₀ t ht) (Real.sqrt_nonneg
          _))) 2
      _ = D₀ ^ 2 * s := by rw [mul_pow, Real.sq_sqrt hs₀.le, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hs₀.le
  refine ⟨u, hu, ?_⟩
  intro ε hε
  let A := min (1 / 100) (ε * k / (6 * L))
  have hA : 0 < A := lt_min (by norm_num) (by positivity)
  have hA' : A ≤ 1 / 100 := min_le_left _ _
  have hA₁ : A ≤ 1 := hA'.trans (by norm_num)
  have hAL : L * (3 * A) ≤ ε / 2 * k := by
    have H := (le_div_iff₀ (show 0 < 6 * L by positivity)).mp
      (show A ≤ ε * k / (6 * L) from min_le_right _ _)
    linarith only [H]
  obtain ⟨n₀, _, hcap⟩ := hconnect A hA hA₁
  have hθA : 0 < θ * A := mul_pos hθ hA
  have hθAc : 0 < θ * A * cR ^ 2 := by positivity
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually_ge_atTop (θ * A * cR ^ 2)⁻¹)
  let S := max (max T (θ * A)⁻¹) (max T₁ (n₀ : ℝ))
  have hST : T ≤ S := (le_max_left _ _).trans (le_max_left _ _)
  have hST₁ : T₁ ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hSθ : (θ * A)⁻¹ ≤ S := (le_max_right _ _).trans (le_max_left _ _)
  have hSn : (n₀ : ℝ) ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have hS : 0 < S := (zero_lt_one.trans_le hT).trans_le hST
  obtain ⟨Br, Cr, pr, hBr, hCr, hpr, hraw⟩ :=
    profileCost_measure_raw F hU P hP μ hμ (S := S) (c := cR) (D := max 1 (D₀ ^ 2))
      (ε := ε) (hu'.trans (by norm_num)) hS hcR (le_max_left _ _) hkFar hε hcS hCS hθS hFar hstrip
  obtain ⟨Bn, Cn, hBn, hCn, hlarge⟩ :=
    profileCost_measure_large (δ := δ) P μ hA hA' hθ hθ' hU₀ hD hL hε hk hcP hAL hu' huδ
  let C := max (max 4 pr) (max (Cr + max Cr Cn) (Br + Bn))
  have h4 : 4 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hpC : pr ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCrn : Cr + max Cr Cn ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hBC : Br + Bn ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨1 / 2, C, 1, by norm_num, (by norm_num : (0 : ℝ) < 4).trans_le h4, one_pos, ?_⟩
  intro t ht s hs a h
  have hs₁ : 1 ≤ s := (by norm_num : (1 : ℝ) ≤ 2).trans hs
  have hsr := ((hR t ht 1 s le_rfl hs₁).2.2)
  apply profileCost_window_from_levels P μ t h s a u ε C (Br + Bn) hBC
  intro z hz
  have hz₁ : (1 : ℝ) ≤ z := by exact_mod_cast hz
  apply profileCost_measure_failure P μ (zero_lt_one.trans_le hs₁) hz₁ hε hCr hCn hBr.le hBn.le hpC
    h4 hCrn
    (fun x y hxy => profileCost_K_nonneg μ (hd t) ((zero_lt_one.trans_le hs₁).le.trans hxy.2.2.1) _)
    (hraw hs hz₁ ht hsr (hWidth t ht s hs₁))
  intro hsS
  let n := ⌈s⌉₊
  have hsn : s ≤ (n : ℝ) := Nat.le_ceil s
  have hn₂ : (n : ℝ) ≤ 2 * s := by
    linarith only [Nat.ceil_lt_add_one ((zero_lt_one.trans_le hs₁).le), hs₁]
  have hn₁ : 1 ≤ (n : ℝ) := hs₁.trans hsn
  have hn₁N : 1 ≤ n := by exact_mod_cast hn₁
  have hn₀ := zero_lt_one.trans_le hn₁
  have hSn' : S ≤ (n : ℝ) := hsS.le.trans hsn
  let q := scaleR μ n t
  let w := scaleW μ n t
  have hq : 0 < q := (FPPLattice.Provider.scaleR_spec μ hn₀ t).1
  have hw : 0 < w := scaleW_pos μ hn₀ t
  have hW : scaleW μ s t ≤ w := pow_le_pow_left₀
    (FPPLattice.Provider.scaleR_spec μ (zero_lt_one.trans_le hs₁) t).1.le
    (scaleR_mono μ (zero_lt_one.trans_le hs₁) hsn t) 2
  have hq' : q ≤ 2 * scaleR μ s t := by
    have hh := (hR t ht s n hs₁ hsn).2.1
    have hsq : Real.sqrt ((n : ℝ) / s) ≤ 2 := (Real.sqrt_le_iff).mpr
      ⟨by norm_num, (div_le_iff₀ (zero_lt_one.trans_le hs₁)).mpr (by nlinarith only [hn₂, hs₁])⟩
    exact hh.trans (mul_le_mul_of_nonneg_right hsq
      (FPPLattice.Provider.scaleR_spec μ (zero_lt_one.trans_le hs₁) t).1.le)
  have hUle := hSmallU n (hST.trans hSn') t ht
  have hwn : w ≤ (n : ℝ) := by
    apply (div_le_one hn₀).mp
    exact hUle.trans hδ₁
  have htime : 1 ≤ θ * (A * n) := by
    have hh := mul_le_mul_of_nonneg_left (hSθ.trans hSn') hθA.le
    rw [mul_inv_cancel₀ hθA.ne'] at hh
    simpa only [mul_assoc] using hh
  have hNq := (hR t ht 1 n le_rfl hn₁).2.2
  have hNw : cR ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ) ≤ w := by
    have hh := pow_le_pow_left₀ (show 0 ≤ cR * (n : ℝ) ^ (1 / 4 : ℝ) by positivity) hNq 2
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hn₀.le] at hh
    norm_num at hh
    exact hh
  have hheight : 1 ≤ θ * (A * w) := calc
    1 ≤ (θ * A * cR ^ 2) * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have hh := mul_le_mul_of_nonneg_left (hT₁ n (hST₁.trans hSn')) hθAc.le
      rwa [mul_inv_cancel₀ hθAc.ne'] at hh
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hNw hθA.le
      simpa only [mul_assoc] using hh
  have hEq : (n : ℝ) * secondDiff μ t (w / n) = q := mul_secondDiff_scaleU μ hn₀ t
  obtain ⟨henv₁, henv₂⟩ := profileCost_envelope_bounds μ t hn₁ hcR
    (fun r hr hrs => (hR t ht r n hr hrs).1)
  have henv₃ : envelopeB μ (1 / 10) 1 n t ≤ K * q :=
    henv₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hq.le)
  have henv₄ : q ≤ K * envelopeB μ (1 / 10) 1 n t :=
    henv₁.trans (le_mul_of_one_le_left (hq.le.trans henv₁) hK)
  let b := symmSecant μ t (w / n)
  have hsec := (h_width_bounds_and_abs_symmSecant_sub_le μ hn₀ hw t (show scaleR μ n t ≤
    q from le_rfl)
    hEq (reg_deriv_supporting_slope μ (hd t))).2.2.2
  have hcap' (x : Vertex 1) (v : ℝ) (hv : 1 ≤ v) :
      P (profileCostCapEvent μ t b q hq (A * n) (A * w) θ (U * v ^ 2) x) ≤ ENNReal.ofReal (U *
        Real.exp (-v)) := by
    have hn0 : n₀ ≤ n := by exact_mod_cast (hSn.trans hSn')
    have H := hcap t ht n hn0 q w hq hw le_rfl henv₄ henv₃ hEq x v hv
    refine (measure_mono ?_).trans H
    rintro ω ⟨d, hdx, hdy, hdf⟩
    have hAρ : A ^ (1 / 10 : ℝ) ≤ 1 := by
      simpa only [Real.one_rpow] using
        (Real.rpow_le_rpow hA.le hA₁ (by norm_num : (0 : ℝ) ≤ 1 / 10))
    have hUA : U * A ^ (1 / 10 : ℝ) ≤ U := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hAρ hU₀.le
    have hB : U * A ^ (1 / 10 : ℝ) * v ^ 2 ≤ U * v ^ 2 :=
      mul_le_mul_of_nonneg_right hUA (sq_nonneg _)
    refine ⟨d, by simpa only [mul_assoc] using hdx, ?_, hdf.imp (hB.trans_lt) (hB.trans_lt)⟩
    simpa only [lineOffset, sub_zero, mul_assoc] using hdy
  have hchord (v : ℝ) (hv : 1 ≤ v) (x y : Vertex 1) :
      P (profileCostChordEvent μ t n w (D * q * v ^ 2) x y) ≤ ENNReal.ofReal (Real.exp (-v)) :=
    profileCost_chord_event_measure μ P t n w _ v x y
      (fun a i m hm j hj => hpair t ht n hn₁N q w hq hw henv₃ (show w ≤ q ^ 2 from le_rfl) a i m hm
        j hj v hv)
  apply hlarge (a := a) (h := h) hs₁ hsn hn₂ ht hz₁ hq hq' hW hwn htime hheight hUle b hsec hcap'
    hchord
  · intro B hB hBδ l r l' r' hl hl' hr htime' hheight'
    have h3A : 3 * A < 1 / 10 := by linarith only [hA']
    exact hlip t ht n B hn₁ hB (hBδ.trans hδl) (3 * A) (by positivity) h3A l r l' r'
      hl (by linarith only [hl', hn₀]) (by simpa only [one_mul] using hr) htime' hheight'
  · exact hd t
  · intro B hB hBδ
    have H := ((hpower t ht n hn₁).1 B hB (hBδ.trans hδp)).1
    have hBp : B ≤ B ^ p := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hB hp.le
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBp hcP.le) hq.le).trans H
  · intro B l r hB hBW hBδ hl hl'
    exact profileCost_E_le_K μ hn₀ hl hl' (zero_lt_one.trans hB) hBW (hBδ.trans hδt') hct hCt
      (htangent t ht) (fun u v hu huv hv => ((hscale t ht).2.1 u v hu huv hv).2)

/-- g:cost, conditional on the published scale, window, and shape inputs. -/
theorem profile_cost_window_of_useful_of_inputs
    (h_profileE_profileK_bounds_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ p₀ p₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 0 < c ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s →
        (∀ B : ℝ, 1 ≤ B → B * scaleU μ s t ≤ u₀ →
          c * B ^ p₀ * scaleR μ s t ≤ profileE μ t s B ∧
          profileE μ t s B ≤ C * B ^ p₁ * scaleR μ s t) ∧
        (∀ y : ℝ, 0 ≤ profileK μ t s y ∧
          profileK μ t s y ≤ C * (1 + |y| / scaleW μ s t) ^ p₁ * scaleR μ s t))
    (h_profileK_lipschitz_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw
      F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (C₀ : ℝ) (_hC₀ : 1 ≤ C₀),
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s B : ℝ, 1 ≤ s → 1 ≤ B →
      B * scaleU μ s t ≤ c₀ → ∀ a : ℝ, 0 < a → a < 1 / 10 → ∀ l y l' y' : ℝ,
      s / 2 ≤ l → l ≤ 5 * s → |y| ≤ C₀ * B * scaleW μ s t →
      |l' - l| ≤ a * s → |y' - y| ≤ a * B * scaleW μ s t →
      |profileK μ t l' y' - profileK μ t l y| ≤ C * a * profileE μ t s B)
    (h_tangent_secondDiff_scaleR_powers_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ p₀ p₁ β₀ β₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 1 / 10 ≤ β₀ ∧ β₀ ≤ β₁ ∧ β₁ < 1 / 2 ∧
      0 < c ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 →
        (∀ u : ℝ, 0 < u → u ≤ u₀ →
          0 < secondDiff μ t u ∧
          c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) u ∧
          regTangent μ t (deriv (slopeCost μ) t) u ≤ C * secondDiff μ t u ∧
          c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) (-u) ∧
          regTangent μ t (deriv (slopeCost μ) t) (-u) ≤ C * secondDiff μ t u ∧
          c * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u))) ≤
            secondDiff μ t u ∧
          secondDiff μ t u ≤
            C * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u)))) ∧
        (∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ →
          c * (v / u) ^ p₀ * secondDiff μ t u ≤ secondDiff μ t v ∧
          secondDiff μ t v ≤ C * (v / u) ^ p₁ * secondDiff μ t u) ∧
        (∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ β₀ * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ C * (s / r) ^ β₁ * scaleR μ r t))
    (h_measure_stripTime_sub_passageTime_stretched_of_useful : ∀ (F : Measure ℝ≥0)
      [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (M : ℝ),
    ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ x y : Vertex 1, x.1 + 2 ≤ y.1 →
      |((y.2 0 - x.2 0 : ℤ) : ℝ)| ≤ M * ((y.1 - x.1 : ℤ) : ℝ) → ∀ v : ℝ, 1 ≤ v →
      P {ω | v < (stripTime x.1 y.1 ω x y).toReal - (passageTime ω x y : ℝ)} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v ^ θ))))
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_width_bounds_and_abs_symmSecant_sub_le : ∀ (μ : PtNorm 1) {s q w : ℝ} (_hs : 0 < s)
    (_hw : 0 < w) (t : ℝ) (_hq : scaleR μ s t ≤ q) (_heq : s * secondDiff μ t (w / s) = q)
    {b : ℝ} (_hb : ∀ y : ℝ, slopeCost μ t + b * (y - t) ≤ slopeCost μ y),
    scaleR μ s t ^ 2 ≤ w ∧ w ≤ q * scaleR μ s t ∧ q * scaleR μ s t ≤ q ^ 2 ∧
      |symmSecant μ t (w / s) - b| ≤ q / w)
    (h_measure_pair_tail_of_abs_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ) (_hT : 1 ≤ T) (K : ℝ) (_hK : 1 ≤ K),
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ T →
      ∀ n : ℕ, 1 ≤ n → ∀ q w : ℝ, 0 < q → 0 < w → envelopeB μ (1 / 10) 1 n t ≤ K * q →
      w ≤ q ^ 2 →
      ∀ a i : ℤ, ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ, |(j : ℝ) / m| ≤ 2 * T →
      ∀ v : ℝ, 1 ≤ v →
        P {ω | C * q * v ^ 2 * (intTimeFactor ((m : ℝ) / n) +
            Real.sqrt (|(j - t * m) / w|)) <
          |(passageTime ω (vtx a i) (vtx (a + m) (i + j)) : ℝ) -
            m * slopeCost μ ((j : ℝ) / m)|} ≤ ENNReal.ofReal (Real.exp (-v)))
    (h_measure_free_connect_of_abs_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ) (_hT : 1 ≤ T) (_hT₂ : T ≤ 2)
    (K : ℝ) (_hK : 1 ≤ K),
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 / 32 ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ T →
        ∀ n : ℕ, n₀ ≤ n → ∀ q w : ℝ, ∀ hq : 0 < q,
        0 < w → scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t →
        envelopeB μ (1 / 10) 1 n t ≤ K * q →
        (n : ℝ) * secondDiff μ t (w / n) = q →
        ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
          P {ω | ∃ d : Vertex 1, |(d.1 : ℝ) - a * n| ≤ θ * a * n ∧
            |(d.2 0 : ℝ) - t * d.1| ≤ θ * a * w ∧
            (C * a ^ (1 / 10 : ℝ) * v ^ 2 <
                intFreeCost μ t (symmSecant μ t (w / n)) q hq ω x (x + d) ∨
              C * a ^ (1 / 10 : ℝ) * v ^ 2 <
                intFreeCost μ t (symmSecant μ t (w / n)) q hq ω (x - d) x)} ≤
            ENNReal.ofReal (C * Real.exp (-v)))
    (h_slopeCost_power_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ Pw c α C : ℝ, 2 ≤ Pw ∧ 0 < c ∧ 0 < α ∧ α ≤ 1 ∧ 0 < C ∧
      Differentiable ℝ (slopeCost μ) ∧
      (∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, |u| ≤ 1 →
        c * |u| ^ Pw ≤ slopeCost μ (t + u) - slopeCost μ t - deriv (slopeCost μ) t * u) ∧
      StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1} ∧
      IsC1HolderOnCircle μ α ∧
      (∀ z : Pt 1, z ≠ 0 → DifferentiableAt ℝ (powDualCost μ) z) ∧
      (∀ z z' : Pt 1, ‖z‖ = 1 → ‖z'‖ = 1 →
        ‖fderiv ℝ (powDualCost μ) z - fderiv ℝ (powDualCost μ) z'‖ ≤ C * ‖z - z'‖ ^ α))
    (h_strictConvex_timeConstant_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ uₛ : ℝ, 0 < uₛ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 2 ≤ s →
      ∀ a h : ℝ, ∃ Z : Config 1 → ℝ, Measurable Z ∧ (∀ ω, 1 ≤ Z ω) ∧
        (∀ v : ℝ, 1 ≤ v → P {ω | v < Z ω} ≤ ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))) ∧
        ∀ᵐ ω ∂P, ∀ x y : Vertex 1, a ≤ x.1 → (y.1 : ℝ) ≤ a + 8 * s →
          s ≤ ((y.1 - x.1 : ℤ) : ℝ) → ((y.1 - x.1 : ℤ) : ℝ) ≤ 4 * s →
          (1 - ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) -
              C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t ≤
            (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ∧
          (|lineOffset t 0 (y - x)| ≤ uₛ * ((y.1 - x.1 : ℤ) : ℝ) →
            (stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
              (1 + ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
                C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t ∧
            (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
              (1 + ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
                C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t) :=
  profile_cost_window_of_useful_of_inputs_core h_profileE_profileK_bounds_of_useful
    h_profileK_lipschitz_of_useful h_tangent_secondDiff_scaleR_powers_of_useful
    h_measure_stripTime_sub_passageTime_stretched_of_useful h_scaleR_growth
    h_width_bounds_and_abs_symmSecant_sub_le h_measure_pair_tail_of_abs_le
    h_measure_free_connect_of_abs_le h_slopeCost_power_of_useful
    h_strictConvex_timeConstant_of_useful F hU P hP μ hμ

end FPPCurvature
