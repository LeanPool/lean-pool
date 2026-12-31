/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntPinSwitch.Costs
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPFluctuations.Lattice.IntNomeetFrame
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
import LeanPool.FPPFluctuations.Lattice.IntPinSwitch.Chart
import LeanPool.FPPFluctuations.Lattice.IntPinSwitch.Endpoint
import LeanPool.FPPFluctuations.Lattice.IntPinSwitch.Mass
import LeanPool.FPPFluctuations.Lattice.IntPinSwitch.Vertical
import LeanPool.FPPFluctuations.Lattice.Strip.Geodesic
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPFluctuations.Lattice.Convex.Strict
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The common endpoint gives a switch for the displaced pin in
`intrinsic.tex`, lines 330–348. -/

public section

open CurvatureVariance CurvatureVariance.Infra.FPP Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private structure PinData where
  slope : ℝ
  width : ℝ
  tilt : ℝ
  entrance : ℤ
  pin : ℤ

private theorem pin_switch_thresholds {κ r W H D M i : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (hW : 1 ≤ W) (hsep : r * W / 4 ≤ -i) (hD : D / (r / 4) ≤ W) (hM : M / (r / 4) ≤ W)
    (hTwo : 2 / (κ * r / 8) ≤ W) (hH : H / W < κ * r / 4) :
    0 < -i ∧ D ≤ -i ∧ M ≤ -i ∧ H / 2 + 2 ≤ κ * -i := by
  have hW₀ : 0 < W := zero_lt_one.trans_le hW
  have hi₀ : 0 < -i := (by positivity : 0 < r * W / 4).trans_le hsep
  have hr₄ : 0 < r / 4 := by positivity
  have hD' : D ≤ -i := by
    have hm := (div_le_iff₀ hr₄).mp hD
    exact (by linarith only [hm] : D ≤ r * W / 4).trans hsep
  have hM' : M ≤ -i := by
    have hm := (div_le_iff₀ hr₄).mp hM
    exact (by linarith only [hm] : M ≤ r * W / 4).trans hsep
  refine ⟨hi₀, hD', hM', ?_⟩
  have h₂ := (div_le_iff₀ (show 0 < κ * r / 8 by positivity)).mp hTwo
  have hh := (div_lt_iff₀ hW₀).mp hH
  have hs := mul_le_mul_of_nonneg_left hsep hκ.le
  linarith only [h₂, hh, hs]

/-- The statement assumed as `h_strictConvex` in `int_pin_switch_lag_mass_of_inputs`. -/
private abbrev StrictConvexInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}

/-- The statement assumed as `h_pow_common_endpoint_of_atom_lt_half` in
`int_pin_switch_lag_mass_of_inputs`. -/
private abbrev PowCommonEndpointOfAtomLtHalfInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
          (_hatom : Adm F)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
          (κ : ℝ) (_hκ : 0 < κ),
        ∃ lam₀ : ℝ, 0 < lam₀ ∧ lam₀ ≤ κ ∧ ∀ c₀ : ℝ, 0 < c₀ →
          ∀ (t w p lam : ℕ → ℝ) (i j a : ℕ → ℤ),
          Tendsto (fun n => w n / n) atTop (𝓝 0) →
          (∀ᶠ n in atTop, |t n| ≤ 3 / 2 ∧ (n : ℝ) ^ c₀ ≤ w n ∧
            |p n| ≤ μ.val (pt2 0 1) - 4 * κ ∧
            (Real.log n) ^ (-4 : ℝ) ≤ lam n ∧ lam n ≤ lam₀ ∧
            |(i n : ℝ)| ≤ w n / 8 ∧ |(j n : ℝ)| ≤ w n / 8 ∧
            i n < j n ∧ |(a n : ℝ) - n * t n| ≤ w n / 8 ∧
            (∀ u : ℝ, |u| ≤ w n / (2 * n) →
              |deriv (slopeCost μ) (t n + u) - p n| ≤ (Real.log n) ^ (-50 : ℝ))) →
          Tendsto (fun n => P {ω | ¬ ∃ y : ℤ,
            let f := fun y : ℤ => -(n * slopeCost μ (t n)) - p n * ((y : ℝ) - n * t n) +
              lam n * |(y : ℝ) - a n|
            ((stripTime 0 n ω (vtx 0 (i n)) (vtx n y) : EReal) + ↑(p n * i n + f y) =
              powPinCost μ n (t n) (p n) (lam n) (i n) (a n) ω) ∧
            ((stripTime 0 n ω (vtx 0 (j n)) (vtx n y) : EReal) + ↑(p n * j n + f y) ≤
              powPinCost μ n (t n) (p n) (lam n) (j n) (a n) ω + 1)}) atTop (𝓝 0)

/-- The statement assumed as `h_pow_scaleR_le_rpow_of_atom_lt_half` in
`int_pin_switch_lag_mass_of_inputs`. -/
private abbrev PowScaleRLeRpowOfAtomLtHalfInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
          (_hatom : Adm F)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ C ξ : ℝ, 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
          ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
            scaleR μ s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ)

/-- The statement assumed as `h_secondDiff_le_rpow_of_atom_lt_half` in
`int_pin_switch_lag_mass_of_inputs`. -/
private abbrev SecondDiffLeRpowOfAtomLtHalfInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
          (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
          (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
          (_hε' : ε < 1 / 2),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ u : ℝ, 0 < u → u ≤ 1 →
          secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε)

/-- The statement assumed as `h_slopeCost_deriv_holder_of_atom_lt_half` in
`int_pin_switch_lag_mass_of_inputs`. -/
private abbrev SlopeCostDerivHolderOfAtomLtHalfInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
          (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
          (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
          (_hε' : ε < 1 / 2),
        (∀ t : ℝ, |t| ≤ 2 → DifferentiableAt ℝ (slopeCost μ) t) ∧
          ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-2 : ℝ) 2, ∀ t ∈ Icc (-2 : ℝ) 2,
            |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε)

/-- The conclusion of `int_pin_switch_lag_mass_of_inputs`. -/
private abbrev IntPinSwitchLagMassOfInputsConclusion (_F : Measure ℝ≥0)
    (P : Measure (Config 1)) (μ : PtNorm 1) : Prop :=
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ Λ →
    ∀ (m : ℕ) (n : ℕ → ℕ) (t : ℕ → ℝ), Tendsto n atTop atTop → (∀ j, |t j| ≤ 1) →
    ∀ h : ℚ, 1 ≤ h → h ≤ 2 → ∀ γ : ℝ, |γ| ≤ 1 →
    ∀ r v₀ : ℝ, 0 < r → r < 1 →
    ∀ (H : ℕ → ℝ), Tendsto (fun j => H j / scaleR μ (n j) (t j) ^ 2) atTop (𝓝 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      let N := intDuration h (n j)
      let q := scaleR μ (n j) (t j)
      let p := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
      let W := scaleR μ (n j) (t j) ^ 2
      ∀ i a : ℤ, |(a : ℝ) - t j * N - v₀ * W| ≤ r * W →
        -(r * W / 2) ≤ (i : ℝ) → (i : ℝ) ≤ -(r * W / 4) →
        let C := intPinCompetition μ N (t j) p lam i a
        let E := intPinSmallEvent μ N (t j) p lam (H j) i a ∩
          intPinSmallEvent μ N (t j) p lam (H j) 0 a
        (volume.prod P) {s : ℝ × Config 1 | s ∈ intNomeetLagWitness C E ∧
          ¬ PowSwitch N (4 * m : ℝ) s.2 C.I₁ C.I₂ C.G₁ C.G₂ C.F s.1} ≤ ENNReal.ofReal ε

private theorem int_pin_switch_lag_mass_of_inputs_core_hfill (μ : PtNorm (1 : ℕ))
    (_hdiff : ∀ (t : ℝ), |t| ≤ (2 : ℝ) → DifferentiableAt ℝ (slopeCost μ) t) (A : ℝ)
    (hA : (0 : ℝ) < A)
    (_hholder₀ : ∀ s ∈ Icc (-2 : ℝ) (2 : ℝ), ∀ t ∈ Icc (-2 : ℝ) (2 : ℝ), |deriv (slopeCost μ) s -
        deriv (slopeCost μ) t| ≤ A * |s - t| ^ ((1 / 2 : ℝ) - (1 / 4 : ℝ)))
    (hholder : ∀ s ∈ Icc (-2 : ℝ) (2 : ℝ), ∀ t ∈ Icc (-2 : ℝ) (2 : ℝ), |deriv (slopeCost μ) s -
        deriv (slopeCost μ) t| ≤ A * |s - t| ^ (1 / 4 : ℝ)) (gap : ℝ) (_hgap : (0 : ℝ) < gap)
    (_hsub : ∀ (t : ℝ), |t| ≤ (1 : ℝ) → ∀ (b : ℝ), (∀ (s : ℝ), slopeCost μ t + b * (s - t) ≤
        slopeCost μ s) → |b| ≤ ((↑μ : Seminorm ℝ (Pt (1 : ℕ))) : Pt (1 : ℕ) → ℝ) (pt2 (0 : ℝ) (1 :
        ℝ)) - gap) :
    let κ : ℝ := gap / (5 : ℝ)
    ∀ (_hκ : (0 : ℝ) < κ)
      (_hderivGap : ∀ (s : ℝ), |s| ≤ (1 : ℝ) → |deriv (slopeCost μ) s| ≤ ((↑μ : Seminorm ℝ (Pt (1
          : ℕ))) : Pt (1 : ℕ) → ℝ) (pt2 (0 : ℝ) (1 : ℝ)) - (5 : ℝ) * κ) (Λ : ℝ) (lam : ℝ)
      (_hlam : (0 : ℝ) < lam) (_hlamΛ : lam ≤ Λ),
    let fill : ℕ → PinData := fun (k : ℕ) ↦ PinData.mk (0 : ℝ) ((↑k : ℝ) ^ (1 / 20 : ℝ)) (deriv
        (slopeCost μ) (0 : ℝ)) (-1 : ℤ) (0 : ℤ)
    let good : ℕ → PinData → Prop := fun (k : ℕ) (d : PinData) ↦ |d.slope| ≤ (3 / 2 : ℝ) ∧ (↑k :
        ℝ) ^ (1 / 20 : ℝ) ≤ d.width ∧ |d.tilt| ≤ ((↑μ : Seminorm ℝ (Pt (1 : ℕ))) : Pt (1 : ℕ) → ℝ)
        (pt2 (0 : ℝ) (1 : ℝ)) - (4 : ℝ) * κ ∧ Real.log (↑k : ℝ) ^ (-4 : ℝ) ≤ lam ∧ lam ≤ Λ ∧
        |(↑d.entrance : ℝ)| ≤ d.width / (8 : ℝ) ∧ |(↑(0 : ℤ) : ℝ)| ≤ d.width / (8 : ℝ) ∧
        d.entrance < (0 : ℤ) ∧ |(↑d.pin : ℝ) - (↑k : ℝ) * d.slope| ≤ d.width / (8 : ℝ) ∧ ∀ (u :
        ℝ), |u| ≤ d.width / ((2 : ℝ) * (↑k : ℝ)) → |deriv (slopeCost μ) (d.slope + u) - d.tilt| ≤
        Real.log (↑k : ℝ) ^ (-50 : ℝ)
    ∀ (_hlamlog : ∀ᶠ (k : ℕ) in atTop, Real.log (↑k : ℝ) ^ (-4 : ℝ) ≤ lam),
    ∀ᶠ (k : ℕ) in atTop, good k (fill k) := by
  intro κ hκ hderivGap Λ lam hlam hlamΛ fill good hlamlog
  have hwidth := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlamlog, hwidth.eventually_ge_atTop 8, int_pin_fill_deriv μ hA hholder] with k
    hk hw hd
  have hp₀ := hderivGap 0 (by norm_num)
  have hwidth₀ : (8 : ℝ) ≤ (k : ℝ) ^ (1 / 20 : ℝ) := hw
  refine ⟨by norm_num [fill], le_rfl, ?_, hk, hlamΛ, ?_, ?_, by norm_num [fill], ?_, hd⟩
  · change |deriv (slopeCost μ) 0| ≤ _
    linarith only [hp₀, hκ]
  · change |((-1 : ℤ) : ℝ)| ≤ (k : ℝ) ^ (1 / 20 : ℝ) / 8
    norm_num
    linarith only [hwidth₀]
  · change |((0 : ℤ) : ℝ)| ≤ (k : ℝ) ^ (1 / 20 : ℝ) / 8
    rw [Int.cast_zero, abs_zero]
    positivity
  · change |((0 : ℤ) : ℝ) - (k : ℝ) * 0| ≤ (k : ℝ) ^ (1 / 20 : ℝ) / 8
    simp only [Int.cast_zero, mul_zero, sub_zero, abs_zero]
    positivity

/-- The proof of `int_pin_switch_lag_mass_of_inputs`, stated with names for its long hypotheses
and its conclusion. -/
private theorem int_pin_switch_lag_mass_of_inputs_core
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_strictConvex : StrictConvexInput Adm)
    (h_assumptionW : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F), AssumptionW 1 F)
    (h_pow_common_endpoint_of_atom_lt_half : PowCommonEndpointOfAtomLtHalfInput Adm)
    (h_pow_scaleR_le_rpow_of_atom_lt_half : PowScaleRLeRpowOfAtomLtHalfInput Adm)
    (h_secondDiff_le_rpow_of_atom_lt_half : SecondDiffLeRpowOfAtomLtHalfInput Adm)
    (h_slopeCost_deriv_holder_of_atom_lt_half : SlopeCostDerivHolderOfAtomLtHalfInput Adm)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (hμ : IsTimeConstant P μ) :
    IntPinSwitchLagMassOfInputsConclusion F P μ := by
  unfold IntPinSwitchLagMassOfInputsConclusion
  obtain ⟨A₀, _, hshape⟩ :=
    h_secondDiff_le_rpow_of_atom_lt_half F hexp hatom P hP μ hμ (1 / 4) (by norm_num) (by norm_num)
  have hshape' : ∀ t : ℝ, |t| ≤ 2 → ∀ u : ℝ, 0 < u → u ≤ 1 →
      secondDiff μ t u ≤ A₀ * u ^ (5 / 4 : ℝ) := by
    simpa only [show (3 : ℝ) / 2 - 1 / 4 = 5 / 4 by norm_num] using hshape
  obtain ⟨hdiff, A, hA, hholder₀⟩ :=
    h_slopeCost_deriv_holder_of_atom_lt_half F hexp hatom P hP μ hμ (1 / 4) (by norm_num) (by
      norm_num)
  have hholder : ∀ s ∈ Icc (-2 : ℝ) 2, ∀ t ∈ Icc (-2 : ℝ) 2,
      |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ A * |s - t| ^ (1 / 4 : ℝ) := by
    simpa only [show (1 : ℝ) / 2 - 1 / 4 = 1 / 4 by norm_num] using hholder₀
  obtain ⟨C, ξ, _, hξ, _, hupper⟩ := h_pow_scaleR_le_rpow_of_atom_lt_half F hexp hatom P hP μ hμ
  have hstrict := h_strictConvex F hexp hatom P hP μ hμ
  obtain ⟨gap, hgap, hsub⟩ := exists_abs_subgradient_le_of_strictConvex μ hstrict 1
  let κ := gap / 5
  have hκ : 0 < κ := by positivity
  have hderivGap (s : ℝ) (hs : |s| ≤ 1) :
      |deriv (slopeCost μ) s| ≤ μ.val (pt2 0 1) - 5 * κ := by
    have hh := hsub s hs _ (int_pin_deriv_support μ (hdiff s (hs.trans (by norm_num))))
    simpa only [show 5 * κ = gap by dsimp [κ]; ring] using hh
  obtain ⟨Λ, hΛ, _, hendpoint⟩ := h_pow_common_endpoint_of_atom_lt_half F hexp hatom P hP μ hμ κ hκ
  refine ⟨Λ, hΛ, ?_⟩
  intro lam hlam hlamΛ m n t hn ht h hh₁ hh₂ γ hγ r v₀ hr hr₁ H hH ε hε
  let N (j : ℕ) := intDuration h (n j)
  let q (j : ℕ) := scaleR μ (n j) (t j)
  let W (j : ℕ) := q j ^ 2
  let p (j : ℕ) := symmSecant μ (t j) (W j / n j) + γ / q j
  let K := |v₀| + 4
  have hK : 0 < K := by positivity
  have hN (j : ℕ) : n j ≤ N j ∧ (N j : ℝ) ≤ 2 * n j := int_pin_duration_bounds hh₁ hh₂ _
  have hNt : Tendsto N atTop atTop := tendsto_atTop_mono (fun j => (hN j).1) hn
  have hx : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hq : ∀ᶠ j in atTop, (n j : ℝ) ^ (1 / 10 : ℝ) ≤ q j := by
    filter_upwards [hn.eventually (int_pin_eventually_q_lower μ hshape')] with j hj
    exact hj (t j) (ht j)
  have hqinf : Tendsto q atTop atTop :=
    tendsto_atTop_mono' atTop hq ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hx)
  have hWinf : Tendsto W atTop atTop := by
    apply tendsto_atTop_mono' atTop (f₁ := q) ?_ hqinf
    filter_upwards [hqinf.eventually_ge_atTop 1] with j hj
    exact le_self_pow₀ hj (by decide)
  have hratio : Tendsto (fun j => W j / (N j : ℝ)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun j => C ^ 2 * (n j : ℝ) ^ (-(2 * ξ))) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using tendsto_const_nhds (x := C ^ 2) |>.mul
        ((tendsto_rpow_neg_atTop (show 0 < 2 * ξ by positivity)).comp hx)
    apply squeeze_zero' (Eventually.of_forall fun j => div_nonneg (sq_nonneg (q j))
      (Nat.cast_nonneg (N j))) ?_ hlim
    filter_upwards [hqinf.eventually_ge_atTop 1, hx.eventually_ge_atTop 1] with j hqj hxj
    have hnj : (0 : ℝ) < n j := zero_lt_one.trans_le hxj
    exact (div_le_div_of_nonneg_left (sq_nonneg _) hnj (by exact_mod_cast (hN j).1)).trans
      (int_pin_width_ratio_le hnj (zero_le_one.trans hqj) (hupper _ (ht j) _ hxj))
  have hchart := int_pin_eventually_chart μ hn hN t ht hγ hξ hA hκ hK hupper hq hdiff hholder
    hderivGap
  let box (j : ℕ) (b : ℤ × ℤ) := |(b.2 : ℝ) - t j * N j - v₀ * W j| ≤ r * W j ∧
    -(r * W j / 2) ≤ (b.1 : ℝ) ∧ (b.1 : ℝ) ≤ -(r * W j / 4)
  let data (j : ℕ) (b : ℤ × ℤ) : PinData :=
    ⟨t j + v₀ * (W j / (N j : ℝ)), 8 * W j, p j, b.1, b.2⟩
  let fill (k : ℕ) : PinData := ⟨0, (k : ℝ) ^ (1 / 20 : ℝ), deriv (slopeCost μ) 0, -1, 0⟩
  let good (k : ℕ) (d : PinData) :=
    |d.slope| ≤ 3 / 2 ∧ (k : ℝ) ^ (1 / 20 : ℝ) ≤ d.width ∧
    |d.tilt| ≤ μ.val (pt2 0 1) - 4 * κ ∧ (Real.log k) ^ (-4 : ℝ) ≤ lam ∧ lam ≤ Λ ∧
    |(d.entrance : ℝ)| ≤ d.width / 8 ∧ |((0 : ℤ) : ℝ)| ≤ d.width / 8 ∧
    d.entrance < 0 ∧ |(d.pin : ℝ) - k * d.slope| ≤ d.width / 8 ∧
    ∀ u : ℝ, |u| ≤ d.width / (2 * k) →
      |deriv (slopeCost μ) (d.slope + u) - d.tilt| ≤ (Real.log k) ^ (-50 : ℝ)
  let ratio (k : ℕ) (d : PinData) := d.width / (k : ℝ)
  let bad (k : ℕ) (d : PinData) :=
    P {ω | ¬IntPinCommonEndpoint μ k d.slope d.tilt lam d.entrance 0 d.pin ω}
  have hlamlog : ∀ᶠ k : ℕ in atTop, (Real.log k) ^ (-4 : ℝ) ≤ lam := by
    exact (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4)).comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).eventually_lt_const
        hlam).mono
      fun _ hh => hh.le
  have hfill : ∀ᶠ k in atTop, good k (fill k) := by
    exact int_pin_switch_lag_mass_of_inputs_core_hfill μ hdiff A hA hholder₀ hholder gap hgap hsub
      hκ hderivGap Λ lam hlam hlamΛ hlamlog
  have hgood : ∀ᶠ j in atTop, ∀ b, box j b → good (N j) (data j b) := by
    filter_upwards [hchart, hq, hqinf.eventually_ge_atTop 1, hx.eventually_ge_atTop 2,
      hNt.eventually hlamlog] with j hchartj hqj hq₁ hxj hlj b hb
    obtain ⟨hpin, hi₁, hi₂⟩ := hb
    obtain ⟨hu, hp, hder⟩ := hchartj
    have hn₀ : (0 : ℝ) < n j := by linarith
    have hNN : (n j : ℝ) ≤ N j := by exact_mod_cast (hN j).1
    have hN₀ : (0 : ℝ) < N j := hn₀.trans_le hNN
    have hW₀ : 0 < W j := pow_pos (zero_lt_one.trans_le hq₁) _
    have hWn : W j / (N j : ℝ) ≤ W j / n j :=
      div_le_div_of_nonneg_left hW₀.le hn₀ hNN
    have hcenter : |v₀ * (W j / (N j : ℝ))| ≤ |v₀| * (W j / n j) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hW₀.le hN₀.le)]
      exact mul_le_mul_of_nonneg_left hWn (abs_nonneg _)
    have hi₀ : (b.1 : ℝ) < 0 := hi₂.trans_lt (neg_neg_of_pos (by positivity))
    have hWwide : (N j : ℝ) ^ (1 / 20 : ℝ) ≤ W j := by
      calc
        _ ≤ ((n j : ℝ) ^ 2) ^ (1 / 20 : ℝ) := Real.rpow_le_rpow hN₀.le
          ((hN j).2.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_right hxj hn₀.le))
          (by norm_num)
        _ = (n j : ℝ) ^ (1 / 10 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn₀.le]
          norm_num
        _ ≤ q j := hqj
        _ ≤ W j := le_self_pow₀ hq₁ (by decide)
    have hpin' : |(b.2 : ℝ) - N j * (t j + v₀ * (W j / N j))| ≤ W j := by
      have hh : (b.2 : ℝ) - N j * (t j + v₀ * (W j / N j)) =
          (b.2 : ℝ) - t j * N j - v₀ * W j := by field_simp; ring
      rw [hh]
      exact hpin.trans (mul_le_of_le_one_left hW₀.le hr₁.le)
    refine ⟨?_, ?_, hp, hlj, hlamΛ, ?_, ?_, by exact_mod_cast hi₀, ?_, ?_⟩
    · change |t j + v₀ * (W j / N j)| ≤ 3 / 2
      have hK' : |v₀| * (W j / n j) ≤ K * (W j / n j) :=
        mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (div_nonneg hW₀.le hn₀.le)
      exact (abs_add_le _ _).trans (by linarith only [ht j, hcenter, hu, hK'])
    · exact hWwide.trans (by change W j ≤ 8 * W j; linarith only [hW₀])
    · change |(b.1 : ℝ)| ≤ 8 * W j / 8
      rw [abs_of_neg hi₀, mul_div_cancel_left₀ _ (by norm_num : (8 : ℝ) ≠ 0)]
      have hh := mul_le_of_le_one_left hW₀.le hr₁.le
      linarith only [hi₁, hh, hW₀]
    · change |((0 : ℤ) : ℝ)| ≤ 8 * W j / 8
      rw [Int.cast_zero, abs_zero]
      positivity
    · simpa only [data, mul_div_cancel_left₀ _ (by norm_num : (8 : ℝ) ≠ 0)] using hpin'
    · intro u hdu
      apply hder
      change |t j + v₀ * (W j / N j) + u - t j| ≤ K * (W j / n j)
      rw [show t j + v₀ * (W j / N j) + u - t j = v₀ * (W j / N j) + u by ring]
      have hdu' : |u| ≤ 4 * (W j / (N j : ℝ)) := by
        refine hdu.trans_eq ?_
        change (8 * W j) / (2 * (N j : ℝ)) = _
        ring
      exact (abs_add_le _ _).trans ((add_le_add hcenter
        (hdu'.trans (mul_le_mul_of_nonneg_left hWn (by norm_num)))).trans_eq (by dsimp [K]; ring))
  have hbad : ∀ᶠ j in atTop, ∀ b, box j b →
      bad (N j) (data j b) ≤ ENNReal.ofReal (ε / 2) := by
    apply int_pin_eventually_uniform_of_full_sequence N hNt box data fill good ratio bad hfill
      int_pin_fill_ratio hgood ?_ ?_ (ENNReal.ofReal_pos.mpr (by positivity))
    · intro δ hδ
      have hlim : Tendsto (fun j => 8 * (W j / (N j : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds (x := (8 : ℝ)) |>.mul hratio
      filter_upwards [Metric.tendsto_nhds.mp hlim δ hδ] with j hj b _
      simpa only [ratio, data, mul_div_assoc, Real.dist_eq, sub_zero] using hj
    · intro d hd hr
      exact hendpoint (1 / 20) (by norm_num) (fun k => (d k).slope) (fun k => (d k).width)
        (fun k => (d k).tilt) (fun _ => lam) (fun k => (d k).entrance) (fun _ => 0)
        (fun k => (d k).pin) hr hd
  have hW := h_assumptionW F hexp hatom
  obtain ⟨D, _, hvert⟩ := int_pin_vertical_failure_bound F hW P hP μ hμ hκ
    (show 0 < ε / 2 by positivity)
  have hgeo := ae_exists_isStripWalk_isPath_walkCost_eq_stripTime F hW.2 P hP
  have hH' : ∀ᶠ j in atTop, H j / W j < κ * r / 4 :=
    hH.eventually_lt_const (by positivity)
  filter_upwards [hbad, hchart, hH', hNt.eventually_ge_atTop 2,
    hWinf.eventually_ge_atTop 1, hWinf.eventually_ge_atTop (D / (r / 4)),
    hWinf.eventually_ge_atTop ((4 * (m : ℝ)) / (r / 4)),
    hWinf.eventually_ge_atTop (2 / (κ * r / 8))] with j hbj hcj hHj hNj hWj hDj hmj hTwo
  dsimp only
  intro i a ha hi₁ hi₂
  have hb : box j (i, a) := ⟨ha, hi₁, hi₂⟩
  have hsep : r * W j / 4 ≤ -(i : ℝ) := by linarith only [hi₂]
  obtain ⟨hi₀, hD', hm', hlag⟩ := pin_switch_thresholds hκ hr hWj hsep hDj hmj hTwo hHj
  let B₁ := {ω | ¬IntPinCommonEndpoint μ (N j) (data j (i, a)).slope (p j) lam i 0 a ω}
  let B₂ := {ω | (stripTime 0 (N j) ω (vtx 0 i) (vtx 0 0)).toReal <
    (μ.val (pt2 0 1) - 2 * κ) * -(i : ℝ)}
  have hgeo' : ∀ᵐ ω ∂P, ∀ y : ℤ, ∃ q : (latticeGraph 1).Walk (vtx 0 0) (vtx (N j) y),
      IsStripWalk 0 (N j) q ∧ q.IsPath ∧ (walkCost ω q : ℝ≥0∞) = stripTime 0 (N j) ω
        (vtx 0 0) (vtx (N j) y) := by
    filter_upwards [hgeo] with ω hω y
    exact hω 0 (N j) (by simpa only [zero_add] using (show (2 : ℤ) ≤ N j by exact_mod_cast hNj))
      _ _ ⟨le_rfl, Int.natCast_nonneg _⟩ ⟨Int.natCast_nonneg _, le_rfl⟩
  refine (int_pin_switch_mass_le P μ (N j) hNj (t j) (p j) lam (H j) κ (4 * m) i a
    hκ hcj.2.1 hm' hi₀ hlag hgeo' (B₁ ∪ B₂) ?_).trans ?_
  · intro ω hω
    have he : IntPinCommonEndpoint μ (N j) (data j (i, a)).slope (p j) lam i 0 a ω :=
      not_not.mp (fun h => hω (Or.inl h))
    exact ⟨(int_pin_commonEndpoint_iff μ _ _ _ _ _ _ _ _ _).mp he,
      le_of_not_gt (fun h => hω (Or.inr h))⟩
  · exact (measure_union_le _ _).trans ((add_le_add (hbj (i, a) hb) (hvert _ hNj i hD')).trans_eq
      (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring))

theorem int_pin_switch_lag_mass_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_strictConvex : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_assumptionW : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F), AssumptionW 1 F)
    (h_pow_common_endpoint_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
          (_hatom : Adm F)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
          (κ : ℝ) (_hκ : 0 < κ),
        ∃ lam₀ : ℝ, 0 < lam₀ ∧ lam₀ ≤ κ ∧ ∀ c₀ : ℝ, 0 < c₀ →
          ∀ (t w p lam : ℕ → ℝ) (i j a : ℕ → ℤ),
          Tendsto (fun n => w n / n) atTop (𝓝 0) →
          (∀ᶠ n in atTop, |t n| ≤ 3 / 2 ∧ (n : ℝ) ^ c₀ ≤ w n ∧
            |p n| ≤ μ.val (pt2 0 1) - 4 * κ ∧
            (Real.log n) ^ (-4 : ℝ) ≤ lam n ∧ lam n ≤ lam₀ ∧
            |(i n : ℝ)| ≤ w n / 8 ∧ |(j n : ℝ)| ≤ w n / 8 ∧
            i n < j n ∧ |(a n : ℝ) - n * t n| ≤ w n / 8 ∧
            (∀ u : ℝ, |u| ≤ w n / (2 * n) →
              |deriv (slopeCost μ) (t n + u) - p n| ≤ (Real.log n) ^ (-50 : ℝ))) →
          Tendsto (fun n => P {ω | ¬ ∃ y : ℤ,
            let f := fun y : ℤ => -(n * slopeCost μ (t n)) - p n * ((y : ℝ) - n * t n) +
              lam n * |(y : ℝ) - a n|
            ((stripTime 0 n ω (vtx 0 (i n)) (vtx n y) : EReal) + ↑(p n * i n + f y) =
              powPinCost μ n (t n) (p n) (lam n) (i n) (a n) ω) ∧
            ((stripTime 0 n ω (vtx 0 (j n)) (vtx n y) : EReal) + ↑(p n * j n + f y) ≤
              powPinCost μ n (t n) (p n) (lam n) (j n) (a n) ω + 1)}) atTop (𝓝 0))
    (h_pow_scaleR_le_rpow_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
          (_hatom : Adm F)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ C ξ : ℝ, 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
          ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
            scaleR μ s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ))
    (h_secondDiff_le_rpow_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
          (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
          (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
          (_hε' : ε < 1 / 2),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ u : ℝ, 0 < u → u ≤ 1 →
          secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε))
    (h_slopeCost_deriv_holder_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
          (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
          (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
          (_hε' : ε < 1 / 2),
        (∀ t : ℝ, |t| ≤ 2 → DifferentiableAt ℝ (slopeCost μ) t) ∧
          ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-2 : ℝ) 2, ∀ t ∈ Icc (-2 : ℝ) 2,
            |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ Λ →
    ∀ (m : ℕ) (n : ℕ → ℕ) (t : ℕ → ℝ), Tendsto n atTop atTop → (∀ j, |t j| ≤ 1) →
    ∀ h : ℚ, 1 ≤ h → h ≤ 2 → ∀ γ : ℝ, |γ| ≤ 1 →
    ∀ r v₀ : ℝ, 0 < r → r < 1 →
    ∀ (H : ℕ → ℝ), Tendsto (fun j => H j / scaleR μ (n j) (t j) ^ 2) atTop (𝓝 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      let N := intDuration h (n j)
      let q := scaleR μ (n j) (t j)
      let p := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
      let W := scaleR μ (n j) (t j) ^ 2
      ∀ i a : ℤ, |(a : ℝ) - t j * N - v₀ * W| ≤ r * W →
        -(r * W / 2) ≤ (i : ℝ) → (i : ℝ) ≤ -(r * W / 4) →
        let C := intPinCompetition μ N (t j) p lam i a
        let E := intPinSmallEvent μ N (t j) p lam (H j) i a ∩
          intPinSmallEvent μ N (t j) p lam (H j) 0 a
        (volume.prod P) {s : ℝ × Config 1 | s ∈ intNomeetLagWitness C E ∧
          ¬ PowSwitch N (4 * m : ℝ) s.2 C.I₁ C.I₂ C.G₁ C.G₂ C.F s.1} ≤ ENNReal.ofReal ε :=
  int_pin_switch_lag_mass_of_inputs_core h_strictConvex h_assumptionW
    h_pow_common_endpoint_of_atom_lt_half h_pow_scaleR_le_rpow_of_atom_lt_half
    h_secondDiff_le_rpow_of_atom_lt_half h_slopeCost_deriv_holder_of_atom_lt_half F hexp hatom P
    hP μ hμ

end FPPLattice
