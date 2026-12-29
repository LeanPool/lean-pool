/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowPinCore
public import LeanPool.FPPFluctuations.Lattice.PowTransfer
import LeanPool.FPPFluctuations.Lattice.PowGain.Fixed
import LeanPool.FPPFluctuations.Lattice.PowGain.LagSwitch
import LeanPool.FPPFluctuations.Lattice.PowGain.Window
import LeanPool.FPPFluctuations.Lattice.Strip.Geodesic
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.MeasureTheory.Integral.Prod
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges

/-! The two-regime gain from separating the pinned routes (power.tex, lines 330–355 and 419–481). -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem pow_gain_ofReal_nat_div (r s : ℕ) (hs : 0 < s) :
    ENNReal.ofReal ((r : ℝ) / s) = (r : ℝ≥0∞) / s := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hs), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]

private theorem pow_gain_band_lag {d h lag : ℝ} (hd : |d| ≤ h - 3)
    (hlo : d + 1 < lag) (hhi : lag < d + 2) : lag ∈ Ioc (-h) h := by
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
  exact ⟨by linarith only [hlo, hd₁], by linarith only [hhi, hd₂]⟩

private theorem pow_gain_restricted_band (P : Measure (Config 1))
    [IsProbabilityMeasure P] {D : Config 1 → ℝ} (hmD : Measurable D)
    {E₁ E₂ E₃ : Set (Config 1)} (hmE : MeasurableSet (E₁ ∩ E₂ ∩ E₃))
    {H : ℝ} (hD : ∀ ω ∈ E₁, |D ω| ≤ H - 3)
    (hclose : (3 / 4 : ℝ≥0∞) ≤ P E₁) (h₂M : P E₂ᶜ ≤ 1 / 32) (h₃M : P E₃ᶜ ≤ 1 / 32)
    {B : Set (ℝ × Config 1)} (hB : MeasurableSet B)
    (hBmass : (volume.prod P) B ≤ ENNReal.ofReal (1 / 8)) :
    let E := E₁ ∩ E₂ ∩ E₃
    let S₀ := {z : ℝ × Config 1 | z.2 ∈ E ∧ D z.2 + 1 < z.1 ∧ z.1 < D z.2 + 2}
    let S := S₀ \ B
    MeasurableSet S ∧ 1 / 2 ≤ ((volume.restrict (Ioc (-H) H)).prod P).real S := by
  intro E S₀ S
  have h34 : ENNReal.ofReal (3 / 4) = 3 / 4 := pow_gain_ofReal_nat_div 3 4 (by decide)
  have h32 : ENNReal.ofReal (1 / 32) = 1 / 32 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 32), ENNReal.ofReal_one]
    norm_num
  have h58 : ENNReal.ofReal (5 / 8) = 5 / 8 := pow_gain_ofReal_nat_div 5 8 (by decide)
  have h18 : ENNReal.ofReal (1 / 8) = 1 / 8 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8), ENNReal.ofReal_one]
    norm_num
  have h12 : ENNReal.ofReal (1 / 2) = 1 / 2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one]
    norm_num
  have hEM : (5 / 8 : ℝ≥0∞) ≤ P E := by
    have hcut₁ : (3 / 4 - 1 / 32 : ℝ≥0∞) ≤ P (E₁ ∩ E₂) := by
      rw [show E₁ ∩ E₂ = E₁ \ E₂ᶜ by ext ω; simp]
      exact (tsub_le_tsub hclose h₂M).trans le_measure_sdiff
    have hcut₂ : ((3 / 4 - 1 / 32) - 1 / 32 : ℝ≥0∞) ≤ P E := by
      rw [show E = (E₁ ∩ E₂) \ E₃ᶜ by ext ω; simp [E]]
      exact (tsub_le_tsub hcut₁ h₃M).trans le_measure_sdiff
    refine (show (5 / 8 : ℝ≥0∞) ≤ (3 / 4 - 1 / 32) - 1 / 32 from ?_).trans hcut₂
    rw [← h58, ← h34, ← h32, ← ENNReal.ofReal_sub (3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 32),
      ← ENNReal.ofReal_sub (3 / 4 - 1 / 32) (by norm_num : (0 : ℝ) ≤ 1 / 32)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  obtain ⟨hmS₀, hS₀M⟩ := pow_gain_band_mass (P := P) hmE hmD
  have hmS : MeasurableSet S := hmS₀.diff hB
  have hJ (z : ℝ × Config 1) (hz : z ∈ S₀) : z.1 ∈ Ioc (-H) (H) := by
    obtain ⟨hzE, hlo, hhi⟩ := hz
    exact pow_gain_band_lag (hD z.2 hzE.1.1) hlo hhi
  have hSM : 1 / 2 ≤ ((volume.restrict (Ioc (-H) (H))).prod P).real S := by
    have hr : ((volume.restrict (Ioc (-H) (H))).prod P) S = (volume.prod P) S := by
      rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_apply hmS]
      congr 1
      exact inter_eq_left.mpr (fun z hz => ⟨hJ z hz.1, trivial⟩)
    have hBmass' : (volume.prod P) B ≤ 1 / 8 := by
      rwa [h18] at hBmass
    have hb : (5 / 8 - 1 / 8 : ℝ≥0∞) ≤ (volume.prod P) S :=
      (tsub_le_tsub (hS₀M.symm ▸ hEM) hBmass').trans le_measure_sdiff
    have hhalf : (1 / 2 : ℝ≥0∞) ≤ ((volume.restrict (Ioc (-H) (H))).prod P) S := by
      rw [hr]
      refine (show (1 / 2 : ℝ≥0∞) ≤ 5 / 8 - 1 / 8 from ?_).trans hb
      rw [← h12, ← h58, ← h18, ← ENNReal.ofReal_sub (5 / 8) (by norm_num : (0 : ℝ) ≤ 1 / 8)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    simpa only [measureReal_def, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] using
      ENNReal.toReal_mono (measure_ne_top _ _) hhalf
  exact ⟨hmS, hSM⟩

/-- The statement assumed as `h_pow_common_endpoint_of_atom_lt_half` in
`pow_pin_gain_of_contactBound_of_predictableCopy_of_inputs`. -/
private abbrev PowCommonEndpointOfAtomLtHalfInput : Prop :=
    ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2)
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

/-- The statement assumed as `h_pow_move_save_of_regularContact_of_predictableCopy` in
`pow_pin_gain_of_contactBound_of_predictableCopy_of_inputs`. -/
private abbrev PowMoveSaveOfRegularContactOfPredictableCopyInput : Prop :=
    ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (κ a : ℝ) (_hκ : 0 < κ) (_ha : (0 < a ∧ a < 1) ∨ a = 200)
      (_hcontact : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
        ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
          PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
          ∀ h : ℝ, 1 ≤ h →
            (powCompetition n I₁ I₂ g₁ g₂ f).contactMass P h ≤
              ENNReal.ofReal (C * Real.exp (C * h / (Real.log (2 + h)) ^ (a))))
      (_hcopy : ∀ n : ℕ, 2 ≤ n → ∀ m : ℕ, 1 ≤ m → ∀ (I₁ I₂ : Finset ℤ), I₁.Nonempty → I₂.Nonempty →
        ∀ (g₁ g₂ : ℤ → ℝ), ∀ᵐ lag : ℝ ∂volume,
          ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
            (∀ᵐ ω ∂P, PowCopyTrace n m I₁ I₂ g₁ g₂ lag ω (copy ω)) ∧
            Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
            (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P),
      ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε →
        ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ δ : ℝ, 0 < δ →
        ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ movementParameter : Option ℕ,
        (match movementParameter with | none => 0 < a ∧ a < 1 | some m => a = 200 ∧ m₀ ≤ m) →
        ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        let m := powMovement a movementParameter n
        ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ : ℤ → ℝ) (t p : ℝ) (ψ : ℤ → ℝ),
        (movementParameter = none → ∀ k ∈ I₁ ∪ I₂, |(k : ℝ)| ≤ n) →
        |t| ≤ 3 / 2 → |p - deriv (slopeCost μ) t| ≤ η →
        (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
        let f := fun y : ℤ => -p * y + ψ y
        PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
        ∃ L : ℝ × Config 1 → ℝ≥0∞, Measurable L ∧
          (∫⁻ lag : ℝ, ∫⁻ ω, L (lag, ω) ∂P) ≤ ENNReal.ofReal δ ∧
        ∃ B : Set (ℝ × Config 1), MeasurableSet B ∧
          (volume.prod P) B ≤ ENNReal.ofReal ε ∧
          (∀ᵐ lag : ℝ ∂volume,
            ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
              (∀ᵐ ω ∂P, PowCopyTrace n m I₁ I₂ g₁ g₂ lag ω (copy ω)) ∧
              Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
              (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P ∧
              (∀ᵐ ω ∂P, (∀ ξ : Config 1,
                powShiftedTwoMin n m (powFill (copy ω) ω ξ) I₁ I₂ g₁ g₂ f lag ≤
                  (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + (L (lag, ω) : EReal)) ∧
                ((lag, ω) ∉ B → PowSwitch n (4 * m : ℝ) ω I₁ I₂ g₁ g₂ f lag →
                  ENNReal.ofReal p₀ ≤ P {ξ |
                    powShiftedTwoMin n m (powFill (copy ω) ω ξ) I₁ I₂ g₁ g₂ f lag + 2 ≤
                      (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + (L (lag, ω) : EReal)})))

/-- The statement assumed as `hcontact` in
`pow_pin_gain_of_contactBound_of_predictableCopy_of_inputs`. -/
private abbrev PowPinGainOfContactBoundOfPredictableCopyOfInputsHcontact
    (P : Measure (Config 1)) (μ : PtNorm 1) (κ a : ℝ) : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
        PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
        ∀ h : ℝ, 1 ≤ h →
          (powCompetition n I₁ I₂ g₁ g₂ f).contactMass P h ≤
            ENNReal.ofReal (C * Real.exp (C * h / (Real.log (2 + h)) ^ (a)))

/-- The statement assumed as `hcopy` in
`pow_pin_gain_of_contactBound_of_predictableCopy_of_inputs`. -/
private abbrev PowPinGainOfContactBoundOfPredictableCopyOfInputsHcopy
    (P : Measure (Config 1)) : Prop :=
    ∀ n : ℕ, 2 ≤ n → ∀ m : ℕ, 1 ≤ m → ∀ (I₁ I₂ : Finset ℤ), I₁.Nonempty → I₂.Nonempty →
      ∀ (g₁ g₂ : ℤ → ℝ), ∀ᵐ lag : ℝ ∂volume,
        ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
          (∀ᵐ ω ∂P, PowCopyTrace n m I₁ I₂ g₁ g₂ lag ω (copy ω)) ∧
          Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
          (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P

/-- The conclusion of `pow_pin_gain_of_contactBound_of_predictableCopy_of_inputs`. -/
private abbrev PowPinGainOfContactBoundOfPredictableCopyOfInputsConclusion
    (P : Measure (Config 1)) (μ : PtNorm 1) (κ a : ℝ) : Prop :=
    ∃ eta c : ℝ, 0 < eta ∧ eta ≤ κ ∧ 0 < c ∧
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ movementParameter : Option ℕ,
      (match movementParameter with | none => 0 < a ∧ a < 1 | some m => a = 200 ∧ m₀ ≤ m) →
      ∀ c₀ : ℝ, 0 < c₀ → ∀ (t w lam H : ℕ → ℝ) (i j y₀ : ℕ → ℤ),
      Tendsto (fun n => w n / n) atTop (𝓝 0) →
      Tendsto (fun n => H n / w n) atTop (𝓝 0) →
      (∀ᶠ n in atTop, |t n| ≤ 3 / 2 ∧ (n : ℝ) ^ c₀ ≤ w n ∧
        |deriv (slopeCost μ) (t n)| ≤ μ.val (pt2 0 1) - 4 * κ ∧
        |(i n : ℝ)| ≤ w n / 8 ∧ |(j n : ℝ)| ≤ w n / 8 ∧
        w n / 100 ≤ (j n : ℝ) - i n ∧ |(y₀ n : ℝ) - n * t n| ≤ w n / 8 ∧
        (Real.log n) ^ (-4 : ℝ) ≤ lam n ∧ lam n ≤ eta ∧
        10 ≤ H n ∧ PowSlowWindow n (t n) (w n) μ) →
      (∀ᶠ n in atTop,
        let D := fun ω => (powPinCost μ n (t n) (deriv (slopeCost μ) (t n)) (lam n) (i n) (y₀ n)
          ω).toReal -
          (powPinCost μ n (t n) (deriv (slopeCost μ) (t n)) (lam n) (j n) (y₀ n) ω).toReal
        (3 / 4 : ℝ≥0∞) ≤ P {ω | |D ω| ≤ H n - 3}) →
      ∀ᶠ n in atTop,
        let m := (powMovement a movementParameter n : ℤ)
        let cost := fun k y ω => (powPinCost μ n (t n) (deriv (slopeCost μ) (t n)) (lam n) k y
          ω).toReal
        (∫ ω, powHuber (H n) (cost (i n - m) (y₀ n - m) ω - cost (j n) (y₀ n) ω) ∂P) ≥
          (∫ ω, powHuber (H n) (cost (i n) (y₀ n) ω - cost (j n) (y₀ n) ω) ∂P) + c

private theorem pow_pin_gain_of_contactBound_of_predictableCopy_of_inputs_core_hm
    (μ : PtNorm (1 : ℕ)) (t lam : ℕ → ℝ) (i j y₀ : ℕ → ℤ) :
    let p : ℕ → ℝ := fun (n : ℕ) ↦ deriv (slopeCost μ) (t n)
    ∀ (n : ℕ),
    let f : ℤ → ℝ := fun (y : ℤ) ↦ -((↑n : ℝ) * slopeCost μ (t n)) - p n * ((↑y : ℝ) - (↑n : ℝ) *
        t n) + lam n * |(↑y : ℝ) - (↑(y₀ n) : ℝ)|
    let E₃ : Set (Config (1 : ℕ)) := {ω : Config (1 : ℕ) | ∃ (y : ℤ), (↑(stripTime (0 : ℤ) (↑n :
        ℤ) ω (vtx (0 : ℤ) (i n)) (vtx (↑n : ℤ) y)) : EReal) + (↑(p n * (↑(i n) : ℝ) + f y) :
        EReal) = powPinCost μ n (t n) (p n) (lam n) (i n) (y₀ n) ω ∧ (↑(stripTime (0 : ℤ) (↑n : ℤ)
        ω (vtx (0 : ℤ) (j n)) (vtx (↑n : ℤ) y)) : EReal) + (↑(p n * (↑(j n) : ℝ) + f y) : EReal) ≤
        powPinCost μ n (t n) (p n) (lam n) (j n) (y₀ n) ω + (1 : EReal)}
    MeasurableSet E₃ := by
  intro p n f E₃
  dsimp only [E₃]
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro y
  have hmPin (k : ℤ) : Measurable (fun ω => powPinCost μ n (t n) (p n) (lam n) k (y₀ n) ω) :=
    pow_gain_measurable_termCost n _ k
  have hsi := ((measurable_stripTime 0 n (vtx 0 (i n)) (vtx n y)).coe_ereal_ennreal).add_const
    (↑(p n * i n + f y))
  have hsj := ((measurable_stripTime 0 n (vtx 0 (j n)) (vtx n y)).coe_ereal_ennreal).add_const
    (↑(p n * j n + f y))
  exact (measurableSet_eq_fun hsi (hmPin (i n))).inter
    (measurableSet_le hsj ((hmPin (j n)).add_const 1))

/-- The proof of `pow_pin_gain_of_contactBound_of_predictableCopy_of_inputs`, stated with names
for its long hypotheses and its conclusion. -/
private theorem pow_pin_gain_of_contactBound_of_predictableCopy_of_inputs_core
    (h_pow_common_endpoint_of_atom_lt_half : PowCommonEndpointOfAtomLtHalfInput)
    (h_pow_move_save_of_regularContact_of_predictableCopy :
      PowMoveSaveOfRegularContactOfPredictableCopyInput) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (κ a : ℝ) (hκ : 0 < κ)
    (ha : (0 < a ∧ a < 1) ∨ a = 200)
    (hcontact : PowPinGainOfContactBoundOfPredictableCopyOfInputsHcontact P μ κ a)
    (hcopy : PowPinGainOfContactBoundOfPredictableCopyOfInputsHcopy P) :
    PowPinGainOfContactBoundOfPredictableCopyOfInputsConclusion P μ κ a := by
  unfold PowPinGainOfContactBoundOfPredictableCopyOfInputsConclusion
  classical
  obtain ⟨endpointLam, hEndpointLam, hEndpointLamκ, hend⟩ :=
    h_pow_common_endpoint_of_atom_lt_half F hexp hatom P hP μ hμ κ hκ
  obtain ⟨savingLam, hSavingLam, hsave⟩ :=
    h_pow_move_save_of_regularContact_of_predictableCopy F hexp hatom P hP μ hμ κ a hκ ha hcontact
      hcopy
  obtain ⟨p₀, hp₀, hsave⟩ := hsave (1 / 8) (by norm_num)
  obtain ⟨m₀, hm₀, hsave⟩ := hsave (p₀ / 2) (by positivity)
  let eta := min endpointLam savingLam
  have heκ : eta ≤ κ := (min_le_left _ _).trans hEndpointLamκ
  refine ⟨eta, p₀ - p₀ / 2, lt_min hEndpointLam hSavingLam, heκ, by linarith only [hp₀], m₀, hm₀,
    ?_⟩
  intro movementParameter hconstant c₀ hc₀ t w lam H i j y₀ hw hHw hdata hmass
  let p n := deriv (slopeCost μ) (t n)
  have hepos : ∀ᶠ n in atTop, 0 < w n ∧ i n < j n := by
    filter_upwards [hdata, eventually_ge_atTop 2] with n hn hn₂
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hwp := (Real.rpow_pos_of_pos hn' c₀).trans_le hn.2.1
    have hd := (by positivity : 0 < w n / 100).trans_le hn.2.2.2.2.2.1
    exact ⟨hwp, by exact_mod_cast (sub_pos.mp hd)⟩
  have hedata : ∀ᶠ n in atTop, |t n| ≤ 3 / 2 ∧ (n : ℝ) ^ c₀ ≤ w n ∧
      |p n| ≤ μ.val (pt2 0 1) - 4 * κ ∧ (Real.log n) ^ (-4 : ℝ) ≤ lam n ∧
      lam n ≤ endpointLam ∧ |(i n : ℝ)| ≤ w n / 8 ∧ |(j n : ℝ)| ≤ w n / 8 ∧
      i n < j n ∧ |(y₀ n : ℝ) - n * t n| ≤ w n / 8 ∧
      (∀ u : ℝ, |u| ≤ w n / (2 * n) →
        |deriv (slopeCost μ) (t n + u) - p n| ≤ (Real.log n) ^ (-50 : ℝ)) := by
    filter_upwards [hdata, hepos] with n hn hpos
    obtain ⟨ht, hw, hp, hi, hj, _, hy, hlo, hhi, _, hs⟩ := hn
    exact ⟨ht, hw, hp, hlo, hhi.trans (min_le_left _ _), hi, hj, hpos.2, hy, hs.2⟩
  have hvertical := pow_gain_eventually_vertical_lower F hexp
    (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP μ hμ hκ hc₀ i j (by
    filter_upwards [hdata] with n hn
    exact (div_le_div_of_nonneg_right hn.2.1 (by norm_num)).trans hn.2.2.2.2.2.1)
  have hmove := pow_gain_eventually_movement_le (a := a) hc₀ movementParameter (by
    intro m hm
    rw [hm] at hconstant
    exact hm₀.trans hconstant.2)
  have hEnd := (hend c₀ hc₀ t w p lam i j y₀ hw hedata).eventually
    (eventually_lt_nhds (show (0 : ℝ≥0∞) < 1 / 32 by norm_num))
  obtain ⟨n₀, hn₀, hsave⟩ := hsave movementParameter hconstant
  let kNN : ℝ≥0 := ⟨κ, hκ.le⟩
  obtain ⟨C, c, hC, hc, hpin⟩ :=
    pow_ae_terminalMin_attained_of_atom_lt_half F hexp (zero_atom_lt_bondCriticalProb_of_minWeight
      hatom) P hP μ hμ kNN hκ
  have hgeo := ae_exists_isStripWalk_isPath_walkCost_eq_stripTime F
    (assumptionW_of_atom_lt_half F hexp hatom).2 P hP
  filter_upwards [hdata, hepos, hmass, hvertical, hmove, hEnd, eventually_ge_atTop n₀,
    hw.eventually (eventually_lt_nhds zero_lt_one),
    hHw.eventually (eventually_lt_nhds (show (0 : ℝ) < κ / 100 by positivity))]
    with n hn hpos hclose hVert hMov hEnd hn₀' hwsmall hHsmall
  obtain ⟨ht, hwidth, hp, hi, hj, hsep, _, hlog, hlam, hH, _⟩ := hn
  let m := powMovement a movementParameter n
  let g := fun k : ℤ => p n * k
  let ψ := fun y : ℤ => -(n * slopeCost μ (t n)) + p n * (n * t n) + lam n * |(y : ℝ) - y₀ n|
  let f := fun y : ℤ => -(n * slopeCost μ (t n)) - p n * ((y : ℝ) - n * t n) +
    lam n * |(y : ℝ) - y₀ n|
  let cost := fun k b ω => (powPinCost μ n (t n) (p n) (lam n) k b ω).toReal
  let D := fun ω => cost (i n) (y₀ n) ω - cost (j n) (y₀ n) ω
  let M := μ.val (pt2 0 1)
  have h₂ : 2 ≤ n := hn₀.trans hn₀'
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn₂r : (2 : ℝ) ≤ n := by exact_mod_cast h₂
  have hn₁r : (1 : ℝ) ≤ n := by linarith only [hn₂r]
  have hl₀ : 0 ≤ lam n := (Real.rpow_nonneg (Real.log_nonneg hn₁r) _).trans hlog
  have hfl : ∀ x y : ℤ, |f x - f y| ≤ (M - κ) * |(x : ℝ) - y| := by
    intro x y
    have hf (y : ℤ) : f y = -p n * y + ψ y := by dsimp [f, ψ]; ring
    rw [hf x, hf y]
    refine (pow_gain_termCost_lipschitz (p n) (lam n) _ _ _ _).trans ?_
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [abs_of_nonneg hl₀]
    linarith only [hp, hlam.trans heκ, hκ]
  have hψ : ∀ x y : ℤ, |ψ x - ψ y| ≤ savingLam * |(x : ℝ) - y| := by
    intro x y
    dsimp only [ψ]
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hl₀]
    refine (mul_le_mul_of_nonneg_left ?_ hl₀).trans
      (mul_le_mul_of_nonneg_right (hlam.trans (min_le_right _ _)) (abs_nonneg _))
    simpa only [sub_sub_sub_cancel_right] using
      abs_abs_sub_abs_le_abs_sub ((x : ℝ) - y₀ n) ((y : ℝ) - y₀ n)
  have hord : PowOrderedOffers μ κ {i n} {j n} g g f :=
    ⟨hfl, Or.inl ⟨i n, j n, hpos.2, rfl, rfl⟩⟩
  have hfw : (fun y : ℤ => -p n * y + ψ y) = f := by funext y; dsimp [ψ, f]; ring
  have hstarts (_hnone : movementParameter = none) :
      ∀ k ∈ ({i n} ∪ {j n} : Finset ℤ), |(k : ℝ)| ≤ n := by
    have hwl : w n < (n : ℝ) := (div_lt_iff₀ hnpos).mp hwsmall |>.trans_eq (one_mul _)
    intro k hk
    simp only [Finset.mem_union, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · linarith only [hi, hwl, hnpos]
    · linarith only [hj, hwl, hnpos]
  have horder : PowOrderedOffers μ κ {i n} {j n} g g (fun y : ℤ => -p n * y + ψ y) :=
    hfw.symm ▸ hord
  obtain ⟨L, hL, hbudget, B, hB, hBmass, hsave⟩ :=
    hsave n hn₀' {i n} {j n} g g (t n) (p n) ψ hstarts ht
      (by dsimp only [p]; simpa only [sub_self, abs_zero] using hSavingLam.le) hψ horder
  rw [hfw] at hsave
  have hCst (k b : ℤ) : Measurable (cost k b) ∧ Integrable (cost k b) P ∧
      ∀ᵐ ω ∂P, powPinCost μ n (t n) (p n) (lam n) k b ω = (cost k b ω : EReal) := by
    let f₀ := fun y : ℤ => -(n * slopeCost μ (t n)) - p n * ((y : ℝ) - k - n * t n) +
      lam n * |(y : ℝ) - b|
    have hf₀ (x y : ℤ) : |f₀ x - f₀ y| ≤ (M - κ) * |(x : ℝ) - y| := by
      refine (pow_gain_pin_lipschitz μ n (t n) (p n) (lam n) k b x y).trans ?_
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [abs_of_nonneg hl₀]
      linarith only [hp, hlam.trans heκ, hκ]
    obtain ⟨hm, hatt, hpmb⟩ := hpin n h₂ f₀ hf₀ k
    refine ⟨hm.ereal_toReal, pow_gain_termCost_integrable P f₀ k hC hc ?_, ?_⟩
    · intro u hu
      exact (measure_mono (fun _ hw => Or.inl hw)).trans (hpmb u hu)
    · filter_upwards [hatt] with ω ⟨y, hy⟩
      change termCost n ω f₀ (vtx 0 k) = ((termCost n ω f₀ (vtx 0 k)).toReal : EReal)
      rw [hy, EReal.toReal_coe]
  have hst : (∫ ω, cost (i n - m) (y₀ n - m) ω ∂P) =
      ∫ ω, cost (i n) (y₀ n) ω ∂P := by
    have hT := IsIIDWeights.measurePreserving_translate hP (vtx 0 (-(m : ℤ)))
    have h := integral_map hT.measurable.aemeasurable (μ := P)
      (f := cost (i n) (y₀ n)) (hCst (i n) (y₀ n)).1.aestronglyMeasurable
    rw [hT.map_eq] at h
    rw [h]
    apply integral_congr_ae
    exact ae_of_all _ fun ω => by
      simp only [cost, pow_gain_pinCost_translate, sub_eq_add_neg]
  let E₁ : Set (Config 1) := {ω | |D ω| ≤ H n - 3}
  let E₂ : Set (Config 1) := {ω | (M - 2 * κ) * ((j n : ℝ) - i n) ≤
    contactDist n ω (vtx 0 (i n)) (vtx 0 (j n))}
  let E₃ : Set (Config 1) := {ω | ∃ y : ℤ,
    ((stripTime 0 n ω (vtx 0 (i n)) (vtx n y) : EReal) + ↑(p n * i n + f y) =
      powPinCost μ n (t n) (p n) (lam n) (i n) (y₀ n) ω) ∧
    ((stripTime 0 n ω (vtx 0 (j n)) (vtx n y) : EReal) + ↑(p n * j n + f y) ≤
      powPinCost μ n (t n) (p n) (lam n) (j n) (y₀ n) ω + 1)}
  let E := E₁ ∩ E₂ ∩ E₃
  have hmD : Measurable D := (hCst (i n) (y₀ n)).1.sub (hCst (j n) (y₀ n)).1
  have hm₁ : MeasurableSet E₁ := measurableSet_le
    (by simpa only [Real.norm_eq_abs] using hmD.norm) measurable_const
  have hm₂ : MeasurableSet E₂ := measurableSet_le measurable_const
    (measurable_stripTime 0 n (vtx 0 (i n)) (vtx 0 (j n))).ennreal_toReal
  have hm₃ : MeasurableSet E₃ := by
    exact pow_pin_gain_of_contactBound_of_predictableCopy_of_inputs_core_hm μ t lam i j y₀ n
  have hmE : MeasurableSet E := (hm₁.inter hm₂).inter hm₃
  have h₂M : P E₂ᶜ ≤ 1 / 32 := by
    simpa only [E₂, Set.compl_ofPred, not_le, contactDist] using hVert
  let S₀ := {z : ℝ × Config 1 | z.2 ∈ E ∧ D z.2 + 1 < z.1 ∧ z.1 < D z.2 + 2}
  let S := S₀ \ B
  obtain ⟨hmS, hSM⟩ := pow_gain_restricted_band P hmD hmE
    (fun _ hω => hω) hclose h₂M hEnd.le hB hBmass
  refine pow_gain_of_lagged_min P μ n m (t n) (p n) (lam n) (H n) p₀ (p₀ / 2)
    (i n) (j n) (y₀ n) (by linarith only [hH]) hp₀.le (by positivity) cost hCst hst
    L hL hbudget S hmS hSM ?_
  have hHsep : H n ≤ κ * ((j n : ℝ) - i n) := by
    have hh := (div_lt_iff₀ hpos.1).mp hHsmall
    have hs := mul_le_mul_of_nonneg_left hsep hκ.le
    linarith only [hh, hs]
  have hms : (4 * m : ℝ) ≤ (j n : ℝ) - i n := by
    have hh := hMov.2.trans hwidth
    linarith only [hh, hsep]
  have hds : 0 < (j n : ℝ) - i n := sub_pos.mpr (by exact_mod_cast hpos.2)
  filter_upwards [hsave, pow_gain_ae_no_ties P n (i n) (j n) (p n)] with lag hsave hnotie
  obtain ⟨copy, _, hmcopy, hlaw, hs⟩ := hsave
  refine ⟨_, ⟨hmcopy, hlaw⟩, ?_⟩
  filter_upwards [hs, hnotie, hgeo, (hCst (i n) (y₀ n)).2.2, (hCst (j n) (y₀ n)).2.2]
    with ω hs hnotie hgeo hfi hfj
  refine ⟨hs.1, fun hω => hs.2 hω.2 ?_⟩
  have hwit (y : ℤ) := hgeo 0 n (by exact_mod_cast h₂) (vtx 0 (j n)) (vtx n y)
    ⟨le_rfl, Int.natCast_nonneg n⟩ ⟨Int.natCast_nonneg n, le_rfl⟩
  have hmin₁ : famMin n ω {i n} g f = powPinCost μ n (t n) (p n) (lam n) (i n) (y₀ n) ω :=
    pow_gain_famMin_pinCost μ n (t n) (p n) (lam n) (i n) (y₀ n) ω
  have hmin₂ : famMin n ω {j n} g f = powPinCost μ n (t n) (p n) (lam n) (j n) (y₀ n) ω :=
    pow_gain_famMin_pinCost μ n (t n) (p n) (lam n) (j n) (y₀ n) ω
  refine pow_gain_switch_of_common_endpoint h₂ ω (i n) (j n) (p n) M κ (H n) lag
    (4 * m) f hκ hp hms hds hHsep
    (pow_gain_band_lag hω.1.1.1.1 hω.1.2.1 hω.1.2.2).2 hω.1.1.1.2
    ⟨_, hmin₁.trans hfi⟩ ⟨_, hmin₂.trans hfj⟩ hwit ?_ hnotie ?_ ?_
  · obtain ⟨y, hy₁, hy₂⟩ := hω.1.1.2
    exact ⟨y, hy₁.trans hmin₁.symm, by rwa [hmin₂]⟩
  · rw [hmin₁, hmin₂]; exact hω.1.2.1
  · rw [hmin₁, hmin₂]; exact hω.1.2.2

theorem pow_pin_gain_of_contactBound_of_predictableCopy_of_inputs
    (h_pow_common_endpoint_of_atom_lt_half : ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2)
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
    (h_pow_move_save_of_regularContact_of_predictableCopy : ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (κ a : ℝ) (_hκ : 0 < κ) (_ha : (0 < a ∧ a < 1) ∨ a = 200)
      (_hcontact : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
        ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
          PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
          ∀ h : ℝ, 1 ≤ h →
            (powCompetition n I₁ I₂ g₁ g₂ f).contactMass P h ≤
              ENNReal.ofReal (C * Real.exp (C * h / (Real.log (2 + h)) ^ (a))))
      (_hcopy : ∀ n : ℕ, 2 ≤ n → ∀ m : ℕ, 1 ≤ m → ∀ (I₁ I₂ : Finset ℤ), I₁.Nonempty → I₂.Nonempty →
        ∀ (g₁ g₂ : ℤ → ℝ), ∀ᵐ lag : ℝ ∂volume,
          ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
            (∀ᵐ ω ∂P, PowCopyTrace n m I₁ I₂ g₁ g₂ lag ω (copy ω)) ∧
            Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
            (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P),
      ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε →
        ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ δ : ℝ, 0 < δ →
        ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ movementParameter : Option ℕ,
        (match movementParameter with | none => 0 < a ∧ a < 1 | some m => a = 200 ∧ m₀ ≤ m) →
        ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        let m := powMovement a movementParameter n
        ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ : ℤ → ℝ) (t p : ℝ) (ψ : ℤ → ℝ),
        (movementParameter = none → ∀ k ∈ I₁ ∪ I₂, |(k : ℝ)| ≤ n) →
        |t| ≤ 3 / 2 → |p - deriv (slopeCost μ) t| ≤ η →
        (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
        let f := fun y : ℤ => -p * y + ψ y
        PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
        ∃ L : ℝ × Config 1 → ℝ≥0∞, Measurable L ∧
          (∫⁻ lag : ℝ, ∫⁻ ω, L (lag, ω) ∂P) ≤ ENNReal.ofReal δ ∧
        ∃ B : Set (ℝ × Config 1), MeasurableSet B ∧
          (volume.prod P) B ≤ ENNReal.ofReal ε ∧
          (∀ᵐ lag : ℝ ∂volume,
            ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
              (∀ᵐ ω ∂P, PowCopyTrace n m I₁ I₂ g₁ g₂ lag ω (copy ω)) ∧
              Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
              (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P ∧
              (∀ᵐ ω ∂P, (∀ ξ : Config 1,
                powShiftedTwoMin n m (powFill (copy ω) ω ξ) I₁ I₂ g₁ g₂ f lag ≤
                  (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + (L (lag, ω) : EReal)) ∧
                ((lag, ω) ∉ B → PowSwitch n (4 * m : ℝ) ω I₁ I₂ g₁ g₂ f lag →
                  ENNReal.ofReal p₀ ≤ P {ξ |
                    powShiftedTwoMin n m (powFill (copy ω) ω ξ) I₁ I₂ g₁ g₂ f lag + 2 ≤
                      (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + (L (lag, ω) : EReal)}))))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ a : ℝ) (hκ : 0 < κ)
    (ha : (0 < a ∧ a < 1) ∨ a = 200)
    (hcontact : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
        PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
        ∀ h : ℝ, 1 ≤ h →
          (powCompetition n I₁ I₂ g₁ g₂ f).contactMass P h ≤
            ENNReal.ofReal (C * Real.exp (C * h / (Real.log (2 + h)) ^ (a))))
    (hcopy : ∀ n : ℕ, 2 ≤ n → ∀ m : ℕ, 1 ≤ m → ∀ (I₁ I₂ : Finset ℤ), I₁.Nonempty → I₂.Nonempty →
      ∀ (g₁ g₂ : ℤ → ℝ), ∀ᵐ lag : ℝ ∂volume,
        ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
          (∀ᵐ ω ∂P, PowCopyTrace n m I₁ I₂ g₁ g₂ lag ω (copy ω)) ∧
          Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
          (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P) :
    ∃ eta c : ℝ, 0 < eta ∧ eta ≤ κ ∧ 0 < c ∧
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ movementParameter : Option ℕ,
      (match movementParameter with | none => 0 < a ∧ a < 1 | some m => a = 200 ∧ m₀ ≤ m) →
      ∀ c₀ : ℝ, 0 < c₀ → ∀ (t w lam H : ℕ → ℝ) (i j y₀ : ℕ → ℤ),
      Tendsto (fun n => w n / n) atTop (𝓝 0) →
      Tendsto (fun n => H n / w n) atTop (𝓝 0) →
      (∀ᶠ n in atTop, |t n| ≤ 3 / 2 ∧ (n : ℝ) ^ c₀ ≤ w n ∧
        |deriv (slopeCost μ) (t n)| ≤ μ.val (pt2 0 1) - 4 * κ ∧
        |(i n : ℝ)| ≤ w n / 8 ∧ |(j n : ℝ)| ≤ w n / 8 ∧
        w n / 100 ≤ (j n : ℝ) - i n ∧ |(y₀ n : ℝ) - n * t n| ≤ w n / 8 ∧
        (Real.log n) ^ (-4 : ℝ) ≤ lam n ∧ lam n ≤ eta ∧
        10 ≤ H n ∧ PowSlowWindow n (t n) (w n) μ) →
      (∀ᶠ n in atTop,
        let D := fun ω => (powPinCost μ n (t n) (deriv (slopeCost μ) (t n)) (lam n) (i n) (y₀ n)
          ω).toReal -
          (powPinCost μ n (t n) (deriv (slopeCost μ) (t n)) (lam n) (j n) (y₀ n) ω).toReal
        (3 / 4 : ℝ≥0∞) ≤ P {ω | |D ω| ≤ H n - 3}) →
      ∀ᶠ n in atTop,
        let m := (powMovement a movementParameter n : ℤ)
        let cost := fun k y ω => (powPinCost μ n (t n) (deriv (slopeCost μ) (t n)) (lam n) k y
          ω).toReal
        (∫ ω, powHuber (H n) (cost (i n - m) (y₀ n - m) ω - cost (j n) (y₀ n) ω) ∂P) ≥
          (∫ ω, powHuber (H n) (cost (i n) (y₀ n) ω - cost (j n) (y₀ n) ω) ∂P) + c :=
  pow_pin_gain_of_contactBound_of_predictableCopy_of_inputs_core
    h_pow_common_endpoint_of_atom_lt_half h_pow_move_save_of_regularContact_of_predictableCopy F
    hexp hatom P hP μ hμ κ a hκ ha hcontact hcopy

end FPPLattice
