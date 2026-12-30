/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTransfer
public import LeanPool.FPPFluctuations.Lattice.PowTree.Defs
public import LeanPool.FPPFluctuations.Lattice.CorRate.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.PowCopy
import LeanPool.FPPFluctuations.Lattice.Move.Trace
import LeanPool.FPPFluctuations.Lattice.PowContact.FirstContact
import LeanPool.FPPFluctuations.Lattice.PowContact.Axis
import LeanPool.FPPFluctuations.Lattice.PowAllContact.OfRate
import LeanPool.FPPFluctuations.Lattice.PowShrink
import LeanPool.FPPFluctuations.Lattice.PowShrink.Direction
import LeanPool.FPPFluctuations.Lattice.PowWidth.Regularity
import LeanPool.FPPFluctuations.Lattice.PowWidth.VariableDelay
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Strict
import LeanPool.FPPFluctuations.Lattice.ThmD
import Mathlib.Analysis.Convex.Deriv
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges
import LeanPool.FPPFluctuations.Lattice.StrictCmp

/-! Predictable copying and fixed-distance movement for ordered strip offers
(power.tex, lines 369–387 and 419–481, and intrinsic.tex, lines 273–292).
The first width estimate supplies the improved contact bound used for the fixed movement. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

theorem pow_exists_predictableCopy
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) :
    ∀ n : ℕ, 2 ≤ n → ∀ m : ℕ, 1 ≤ m → ∀ (I₁ I₂ : Finset ℤ), I₁.Nonempty → I₂.Nonempty →
      ∀ (g₁ g₂ : ℤ → ℝ), ∀ᵐ lag : ℝ ∂volume,
        ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
          (∀ᵐ ω ∂P, PowCopyTrace n m I₁ I₂ g₁ g₂ lag ω (copy ω)) ∧
          Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
          (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P := by
  exact pow_exists_predictableCopy_of_readTrace P F hP
    (pow_source_readTrace_of_atom_lt_half F hexp hzero P hP)

private theorem powMove_deriv_support (μ : PtNorm 1) {t : ℝ}
    (hd : DifferentiableAt ℝ (slopeCost μ) t) (s : ℝ) :
    slopeCost μ t + deriv (slopeCost μ) t * (s - t) ≤ slopeCost μ s := by
  have hc := slopeCost_convexOn μ
  rcases lt_trichotomy s t with hst | rfl | hts
  · have hs := hc.slope_le_deriv (mem_univ _) (mem_univ _) hst hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hst)] at hs
    linarith only [hs]
  · rw [sub_self, mul_zero, add_zero]
  · have hs := hc.deriv_le_slope (mem_univ _) (mem_univ _) hts hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hts)] at hs
    linarith only [hs]

theorem pow_contact200_of_atom_lt_half_of_inputs
    (h_pow_obstruction_of_contactBound_of_predictableCopy :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (κ a : ℝ) (_hκ : 0 < κ)
      (_ha : (0 < a ∧ a < 1) ∨ a = 200)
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
      ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ movementParameter : Option ℕ,
        (match movementParameter with | none => 0 < a ∧ a < 1 | some m => a = 200 ∧ m₀ ≤ m) →
        ∀ c₀ : ℝ, 0 < c₀ → ∀ (t w : ℕ → ℝ),
        Tendsto (fun n => w n / n) atTop (𝓝 0) →
        (∀ᶠ n in atTop, |t n| ≤ 3 / 2 ∧ (n : ℝ) ^ c₀ ≤ w n ∧
          |deriv (slopeCost μ) (t n)| ≤ μ.val (pt2 0 1) - 4 * κ ∧ PowSlowWindow n (t n) (w n) μ) →
        ∀ᶠ n in atTop, c * w n / (powMovement a movementParameter n : ℝ) ≤
          powErrorScale μ n (t n) (w n) ^ 2)
    (h_isC1HolderOnCircle_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
        (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) →
        F {minWeight F} < 1 / 2 → ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
          IsIIDWeights P F → ∀ μ : PtNorm 1, IsTimeConstant P μ →
            ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → IsC1HolderOnCircle μ (1 / 2 - ε))
    (h_pow_corRate_secants_of_log_direction :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (_hdir : ∀ γ K : ℝ, 0 < γ → 0 < K →
        ∀ᶠ s : ℝ in atTop, ∀ e e' : Pt 1, ‖e‖ = 1 → ‖e'‖ = 1 →
          μ.val e - fderiv ℝ (fun z => μ.val z) e' e ≤ s ^ (-γ) → ‖e - e'‖ ≤ (Real.log s) ^ (-K)),
      ∀ K : ℝ, 0 < K → ∃ s₀ : ℕ, 2 ≤ s₀ ∧ ∀ s : ℕ, s₀ ≤ s →
        ∀ k : ℤ, |k| ≤ 1 → ∀ v : {z : Vertex 1 // z ≠ 0},
        ∀ r t : ℝ, 0 ≤ r → r ≤ t → t ≤ 1 / (s : ℝ) →
          let u := corRate P μ k v r
          let w := corRate P μ k v t
          0 ≤ u ∧ u ≤ w ∧ w < ⊤ ∧ w ≤ u + (((Real.log s) ^ (-K) * (t - r) : ℝ) : EReal))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
        PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
        ∀ h : ℝ, 1 ≤ h →
          (powCompetition n I₁ I₂ g₁ g₂ f).contactMass P h ≤
            ENNReal.ofReal (C * Real.exp (C * h / (Real.log (2 + h)) ^ ((200 : ℝ)))) := by
  have hstrict := strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ
  have hC1 : IsC1HolderOnCircle μ (1 / 4) := by
    simpa only [show (1 : ℝ) / 2 - 1 / 4 = 1 / 4 by norm_num] using
      h_isC1HolderOnCircle_of_atom_lt_half F hexp hatom P hP μ hμ (1 / 4)
        (by norm_num) (by norm_num)
  obtain ⟨hd, _, _, _⟩ := pow_slopeCost_deriv_holder μ hC1
  obtain ⟨gap, hgap, hvertical⟩ := exists_abs_subgradient_le_of_strictConvex μ hstrict (3 / 2)
  let κ₁ := gap / 4
  have hκ₁ : 0 < κ₁ := div_pos hgap (by norm_num)
  obtain ⟨a, ha, ha₁, hfirst⟩ := pow_first_contact_of_atom_lt_half F hexp hatom P hP μ hμ κ₁ hκ₁
  have hcontact := pow_contactBound_of_corridorBound P μ κ₁ a hfirst
  obtain ⟨c, hc, m₀, _, hobstruction⟩ :=
    h_pow_obstruction_of_contactBound_of_predictableCopy F hexp hatom P hP μ hμ κ₁ a hκ₁
      (Or.inl ⟨ha, ha₁⟩) hcontact (pow_exists_predictableCopy F hexp
        (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP)
  have hfirstObstruction := hobstruction none ⟨ha, ha₁⟩
  obtain ⟨l₀, ε, _, hl₀, hε, _, hshrink⟩ :=
    pow_shrink_of_obstruction μ hstrict hC1 a none (Or.inl ⟨rfl, ha, ha₁⟩) (by
      refine ⟨c, hc, fun c₀ hc₀ t w hw hwindow => ?_⟩
      apply hfirstObstruction c₀ hc₀ t w hw
      filter_upwards [hwindow] with n hn
      refine ⟨hn.1, hn.2.1, ?_, hn.2.2⟩
      have h := hvertical (t n) hn.1 _ (powMove_deriv_support μ (hd (t n)))
      dsimp only [κ₁]
      linarith only [h])
  let σ := a / 200
  have hσ : 0 < σ := div_pos ha (by norm_num)
  have hσ₁ : σ < 1 := by dsimp only [σ]; linarith only [ha₁]
  obtain ⟨C, b, hC, hb, hwidth⟩ :=
    pow_width_le_doubleExp_of_shrink μ l₀ σ ε hl₀ hσ hσ₁ hε hshrink
  have hdir := pow_direction_le_log_of_width_of_inputs h_isC1HolderOnCircle_of_atom_lt_half
    F hexp hatom P hP μ hμ ⟨C, b, σ, hC, hb, hσ, hwidth⟩
  have hrate := h_pow_corRate_secants_of_log_direction F hexp hatom P hP μ hμ hdir
  exact pow_contactBound_of_corridorBound P μ κ 200
    (pow_all_contact_of_rate F hexp (zero_atom_lt_bondCriticalProb_of_minWeight hatom)
      (exists_gap_of_atom_lt_half F hatom) P hP μ hμ κ hκ hrate 200 (by norm_num))

theorem pow_move_save_of_atom_lt_half_of_inputs
    (h_pow_obstruction_of_contactBound_of_predictableCopy :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (κ a : ℝ) (_hκ : 0 < κ)
      (_ha : (0 < a ∧ a < 1) ∨ a = 200)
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
      ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ movementParameter : Option ℕ,
        (match movementParameter with | none => 0 < a ∧ a < 1 | some m => a = 200 ∧ m₀ ≤ m) →
        ∀ c₀ : ℝ, 0 < c₀ → ∀ (t w : ℕ → ℝ),
        Tendsto (fun n => w n / n) atTop (𝓝 0) →
        (∀ᶠ n in atTop, |t n| ≤ 3 / 2 ∧ (n : ℝ) ^ c₀ ≤ w n ∧
          |deriv (slopeCost μ) (t n)| ≤ μ.val (pt2 0 1) - 4 * κ ∧ PowSlowWindow n (t n) (w n) μ) →
        ∀ᶠ n in atTop, c * w n / (powMovement a movementParameter n : ℝ) ≤
          powErrorScale μ n (t n) (w n) ^ 2)
    (h_isC1HolderOnCircle_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
        (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) →
        F {minWeight F} < 1 / 2 → ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
          IsIIDWeights P F → ∀ μ : PtNorm 1, IsTimeConstant P μ →
            ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → IsC1HolderOnCircle μ (1 / 2 - ε))
    (h_pow_corRate_secants_of_log_direction :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (_hdir : ∀ γ K : ℝ, 0 < γ → 0 < K →
        ∀ᶠ s : ℝ in atTop, ∀ e e' : Pt 1, ‖e‖ = 1 → ‖e'‖ = 1 →
          μ.val e - fderiv ℝ (fun z => μ.val z) e' e ≤ s ^ (-γ) → ‖e - e'‖ ≤ (Real.log s) ^ (-K)),
      ∀ K : ℝ, 0 < K → ∃ s₀ : ℕ, 2 ≤ s₀ ∧ ∀ s : ℕ, s₀ ≤ s →
        ∀ k : ℤ, |k| ≤ 1 → ∀ v : {z : Vertex 1 // z ≠ 0},
        ∀ r t : ℝ, 0 ≤ r → r ≤ t → t ≤ 1 / (s : ℝ) →
          let u := corRate P μ k v r
          let w := corRate P μ k v t
          0 ≤ u ∧ u ≤ w ∧ w < ⊤ ∧ w ≤ u + (((Real.log s) ^ (-K) * (t - r) : ℝ) : EReal))
    (h_pow_move_save_of_regularContact_of_predictableCopy :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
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
    (κ : ℝ) (hκ : 0 < κ)
    :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε →
      ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ δ : ℝ, 0 < δ →
      ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ : ℤ → ℝ) (t p : ℝ) (ψ : ℤ → ℝ),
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
                    (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + (L (lag, ω) : EReal)}))) := by
  have hcontact := pow_contact200_of_atom_lt_half_of_inputs
    h_pow_obstruction_of_contactBound_of_predictableCopy h_isC1HolderOnCircle_of_atom_lt_half
    h_pow_corRate_secants_of_log_direction F hexp hatom P hP μ hμ κ hκ
  obtain ⟨η, hη, hsave⟩ := h_pow_move_save_of_regularContact_of_predictableCopy
    F hexp hatom P hP μ hμ κ 200 hκ (Or.inr rfl) hcontact
    (pow_exists_predictableCopy F hexp (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP)
  refine ⟨η, hη, fun ε hε => ?_⟩
  obtain ⟨p₀, hp₀, hbudget⟩ := hsave ε hε
  refine ⟨p₀, hp₀, fun δ hδ => ?_⟩
  obtain ⟨m₀, hm₀, hmove⟩ := hbudget δ hδ
  refine ⟨m₀, hm₀, fun m hm => ?_⟩
  obtain ⟨n₀, hn₀, hcompare⟩ := hmove (some m) ⟨rfl, hm⟩
  refine ⟨n₀, hn₀, fun n hn I₁ I₂ g₁ g₂ t p ψ => ?_⟩
  exact hcompare n hn I₁ I₂ g₁ g₂ t p ψ (fun h => nomatch h)

end FPPLattice
