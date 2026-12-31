/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Lattice.IntCuts.Defs
public import LeanPool.FPPFluctuations.Lattice.IntEpiProps
public import LeanPool.FPPFluctuations.Lattice.IntLaws
public import LeanPool.FPPFluctuations.Lattice.IntWindow
public import LeanPool.FPPFluctuations.Lattice.ScWidth.Defs
import LeanPool.FPPFluctuations.Curvature.Natural.Windows.Local
import LeanPool.FPPFluctuations.Curvature.Natural.Inputs.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Windows.Finishing

/-! Unconditional exports for CD-WINFIN. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- (U)-twin of `FPPLattice.int_pair_tail` (`Lattice/IntPair/Finishing.lean`). -/
theorem int_pair_tail_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) :
    ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 →
      ∀ n : ℕ, 1 ≤ n → ∀ q w : ℝ, 0 < q → 0 < w → envelopeB μ (1 / 10) 1 n t ≤ K * q → w ≤ q ^ 2 →
      ∀ a i : ℤ, ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ, |(j : ℝ) / m| ≤ 2 →
      ∀ v : ℝ, 1 ≤ v →
        P {ω | C * q * v ^ 2 * (intTimeFactor ((m : ℝ) / n) +
            Real.sqrt (|(j - t * m) / w|)) <
          |(passageTime ω (vtx a i) (vtx (a + m) (i + j)) : ℝ) -
            m * slopeCost μ ((j : ℝ) / m)|} ≤ ENNReal.ofReal (Real.exp (-v)) := by
  exact @int_pair_tail_of_useful_of_inputs
    @measure_abs_passageTime_sub_gt_le_envelopeB_input_of_useful
    F _ _hexp hU P _ _hP μ _hμ

/-- (U)-twin of `FPPLattice.int_free_connect` (`Lattice/IntCaps/Finishing.lean`). -/
theorem int_free_connect_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ K : ℝ, 1 ≤ K → ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 / 32 ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 →
        ∀ n : ℕ, n₀ ≤ n → ∀ q w : ℝ, ∀ hq : 0 < q,
        0 < w → scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1 n t
          ≤ K * q →
        (n : ℝ) * secondDiff μ t (w / n) = q →
        ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
          let b := symmSecant μ t (w / n)
          P {ω | ∃ d : Vertex 1, |(d.1 : ℝ) - a * n| ≤ θ * a * n ∧
            |(d.2 0 : ℝ) - t * d.1| ≤ θ * a * w ∧
            (C * a ^ (1 / 10 : ℝ) * v ^ 2 < intFreeCost μ t b q hq ω x (x + d) ∨
              C * a ^ (1 / 10 : ℝ) * v ^ 2 < intFreeCost μ t b q hq ω (x - d) x)} ≤
            ENNReal.ofReal (C * Real.exp (-v)) := by
  exact @int_free_connect_of_useful_of_inputs
    @strictConvex_timeConstant_input_of_useful
    @measure_abs_passageTime_sub_gt_le_envelopeB_input_of_useful
    F _ hexp hU P _ hP μ hμ

/-- (U)-twin of `FPPLattice.int_cell_deficit` (`Lattice/IntCells/Finishing.lean`). -/
theorem int_cell_deficit_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ K H : ℝ, 1 ≤ K → 0 < H → ∃ c A b θ : ℝ, 0 < c ∧ 0 < A ∧ 0 < b ∧ 0 < θ ∧
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
      ∀ q w : ℝ, ∀ hq : 0 < q, ∀ hw : 0 < w,
      scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1 n t ≤ K * q →
      (n : ℝ) * secondDiff μ t (w / n) = q →
      ∀ a i : ℤ, ∀ v : ℝ, 1 ≤ v →
        let p := symmSecant μ t (w / n)
        P {ω | ∃ x y : Vertex 1,
          x.1 = a ∧ 0 ≤ (y.1 - a : ℤ) ∧ (y.1 - a : ℝ) ≤ H * n ∧
          intSpace t w hw a (x.2 0) ∈ Icc (i : ℝ) (i + 1) ∧
          intFreeCost μ t p q hq ω x y <
            c * |intSpace t w hw y.1 (y.2 0) - intSpace t w hw a (x.2 0)| - v} ≤
          ENNReal.ofReal (A * Real.exp (-(b * v ^ θ))) := by
  exact @int_cell_deficit_of_useful_of_inputs
    @strictConvex_timeConstant_input_of_useful
    @measure_abs_passageTime_sub_gt_le_envelopeB_input_of_useful
    F _ hexp hU P _ hP μ hμ

/-- (U)-twin of `FPPLattice.int_strip_compare_on_window` (`Lattice/IntStripWindow/Finishing.lean`).
-/
theorem int_strip_compare_on_window_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (a : ℕ → ℤ) (m : ℕ → ℕ) (α β : ℝ) (hα : 0 < α)
    (hm : ∀ᶠ j in atTop, α * n j ≤ (m j : ℝ) ∧ (m j : ℝ) ≤ β * n j)
    (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    Tendsto (fun j =>
      let q := scaleR μ (n j) (t j)
      let w := q ^ 2
      let hw := sq_pos_of_pos (hq j)
      let b := a j + (m j : ℤ)
      P {ω | ∃ u v : ℤ, |intSpace (t j) w hw (a j) u| ≤ B ∧
        |intSpace (t j) w hw b v| ≤ B ∧
        (passageTime ω (vtx (a j) u) (vtx b v) : ℝ≥0∞) + ENNReal.ofReal (ε * q) <
          stripTime (a j) b ω (vtx (a j) u) (vtx b v)}) atTop (𝓝 0) := by
  exact @int_strip_compare_on_window_of_useful_of_inputs
    @strictConvex_timeConstant_input_of_useful
    @secondDiff_le_rpow_input_of_useful
    @pow_scaleB_le_rpow_input_of_useful
    F _ hexp hU P _ hP μ hμ n t hn ht hq a m α β hα hm B ε hB hε

/-- (U)-twin of `FPPLattice.int_limit_point_upper_tail` (`Lattice/IntLimitPoint/Finishing.lean`). -/
theorem int_limit_point_upper_tail_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (K : ℝ) (hK : 1 ≤ K)
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
    (L : {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (Ldisc : ℕ → {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j h, (Ldisc j h : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (intDuration h.val (n j))))
    (hlim : ∀ h, Tendsto (fun j => Ldisc j h) atTop (𝓝 (L h))) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : {h : ℚ // 0 < h}, ∀ d : ℝ, |d| ≤ (h.val : ℝ) →
      ∀ u : ℝ, 1 ≤ u →
        1 - ENNReal.ofReal (Real.exp (-u)) ≤
          (L h : Measure intEpiSpace)
            {E | intEpiReach E 0 d ((h.val : ℝ) +
              C * u ^ 2 * (intTimeFactor (h.val : ℝ) + Real.sqrt |d|))} := by
  exact @int_limit_point_upper_tail_of_useful_of_inputs
    @strictConvex_timeConstant_input_of_useful
    @measure_abs_passageTime_sub_gt_le_envelopeB_input_of_useful
    @secondDiff_le_rpow_input_of_useful
    @pow_scaleB_le_rpow_input_of_useful
    F _ hexp hU P _ hP μ hμ n t hn ht hq K hK hcmp L Ldisc hmap hlim

/-- (U)-twin of `FPPLattice.int_limit_point_integrable` (`Lattice/IntLimitPoint/Finishing.lean`). -/
theorem int_limit_point_integrable_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (K : ℝ) (hK : 1 ≤ K)
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
    (L : {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (Ldisc : ℕ → {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j h, (Ldisc j h : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (intDuration h.val (n j))))
    (hlim : ∀ h, Tendsto (fun j => Ldisc j h) atTop (𝓝 (L h)))
    (γ : ℝ)
    (hsupport : ∀ h, ∀ᵐ E ∂(L h : Measure intEpiSpace),
      ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z) :
    ∀ y : ℝ, |y| ≤ 1 →
      let h : {h : ℚ // 0 < h} := ⟨1, zero_lt_one⟩
      (∀ᵐ E ∂(L h : Measure intEpiSpace), ∃ z : ℝ, intEpiCost E 0 y = (z : EReal)) ∧
        Integrable (fun E => (intEpiCost E 0 y).toReal) (L h : Measure intEpiSpace) := by
  exact @int_limit_point_integrable_of_useful_of_inputs
    @strictConvex_timeConstant_input_of_useful
    @measure_abs_passageTime_sub_gt_le_envelopeB_input_of_useful
    @secondDiff_le_rpow_input_of_useful
    @pow_scaleB_le_rpow_input_of_useful
    F _ hexp hU P _ hP μ hμ n t hn ht hq K hK hcmp L Ldisc hmap hlim γ hsupport

/-- (U)-twin of `FPPLattice.int_measure_windowed_cheap_crossing` (`Lattice/IntWindowFin.lean`). -/
theorem int_measure_windowed_cheap_crossing_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hnear : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ 2 * scaleR μ (n j) (t j))
    (h : ℚ) (hh : 0 < h) (η : ℝ) (hη : 0 < η)
    (hcheap : ∀ᶠ j in atTop, ENNReal.ofReal η ≤ P (intCheapEvent μ (n j) (t j) h η)) :
    ∃ R p : ℝ, 0 < R ∧ 0 < p ∧ ∀ᶠ j in atTop,
      let m := intDuration h (n j)
      let q := scaleR μ (n j) (t j)
      let w := q ^ 2
      ∃ hw : 0 < w, ∀ a i v : ℤ,
        |v - i - round ((m : ℝ) * t j)| ≤ 1 →
        ENNReal.ofReal p ≤ P (intWindowLinks μ (t j) (symmSecant μ (t j) (w / n j)) w hw
          a (a + m) (intSpace (t j) w hw a i) R (-(η / 4) * q) {i} {v}) := by
  exact @int_measure_windowed_cheap_crossing_of_useful_of_inputs
    @strictConvex_timeConstant_input_of_useful
    @measure_abs_passageTime_sub_gt_le_envelopeB_input_of_useful
    @isC1HolderOnCircle_input_of_useful
    F _ hexp hU P _ hP μ hμ n t hn ht hnear h hh η hη hcheap

/-- (U)-twin of `FPPLattice.int_measure_windowed_caps` (`Lattice/IntLocalCaps/Finishing.lean`). -/
theorem int_measure_windowed_caps_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 12 ≤ D →
      ∃ R p : ℝ, 0 < R ∧ 0 < p ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
        ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 1 →
        envelopeB μ (1 / 10) 1 n t ≤ K * scaleR μ n t →
        let q := scaleR μ n t
        let w := q ^ 2
        let b := symmSecant μ t (w / n)
        ∃ hw : 0 < w, ∀ (a u v : ℤ) (m : ℕ) (s : ℝ),
          D * n ≤ (m : ℝ) → (m : ℝ) ≤ 2 * D * n →
          (|intSpace t w hw (a + m) v - s| ≤ 1 →
            ENNReal.ofReal p ≤ P (intWindowLinks μ t b w hw a (a + m) s R (C * D * q)
              {i | |intSpace t w hw a i - s| ≤ D / 4} {v})) ∧
          (|intSpace t w hw a u - s| ≤ 1 →
            ENNReal.ofReal p ≤ P (intWindowLinks μ t b w hw a (a + m) s R (C * D * q)
              {u} {i | |intSpace t w hw (a + m) i - s| ≤ D / 4})) := by
  exact @int_measure_windowed_caps_of_useful_of_inputs
    @strictConvex_timeConstant_input_of_useful
    @measure_abs_passageTime_sub_gt_le_envelopeB_input_of_useful
    @isC1HolderOnCircle_input_of_useful
    F _ hexp hU P _ hP μ hμ K hK

/-- (U)-twin of `FPPLattice.int_measure_good_cuts` (`Lattice/IntCuts/Finishing.lean`). -/
theorem int_measure_good_cuts_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hplateau : ∀ k : ℝ, 1 ≤ k → ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (k * n j) (t j) = k ^ (1 / 10 : ℝ) * envelopeB μ (1 / 10) 1 (n j) (t
        j))
    (hnear : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ 2 * scaleR μ (n j) (t j)) :
    ∃ M : ℝ, 0 < M ∧ ∀ L : ℕ, 1 ≤ L →
      ∃ A : ℝ, 0 < A ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
        ∀ᶠ j in atTop,
          let N := L * n j
          let Q := envelopeB μ (1 / 10) 1 N (t j)
          let w := scWidth μ N (t j) Q
          ∃ hw : 0 < w, ENNReal.ofReal (1 / 2 : ℝ) ≤
            P (intGoodCuts μ (t j) (symmSecant μ (t j) (w / N)) Q w M A hw N k) := by
  exact @int_measure_good_cuts_of_useful_of_inputs
    @strictConvex_timeConstant_input_of_useful
    @measure_abs_passageTime_sub_gt_le_envelopeB_input_of_useful
    @measure_abs_passageTime_round_sub_gt_le_envelopeB_input_of_useful
    @isC1HolderOnCircle_input_of_useful
    F _ hexp hU P _ hP μ hμ n t hn ht hplateau hnear

/-- Pair tail in the unit slope chart (pl:1867–1874). -/
theorem measure_pair_tail
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 →
      ∀ n : ℕ, 1 ≤ n → ∀ q w : ℝ, 0 < q → 0 < w → envelopeB μ (1 / 10) 1 n t ≤ K * q →
      w ≤ q ^ 2 →
      ∀ a i : ℤ, ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ, |(j : ℝ) / m| ≤ 2 →
      ∀ v : ℝ, 1 ≤ v →
        P {ω | C * q * v ^ 2 * (intTimeFactor ((m : ℝ) / n) +
            Real.sqrt (|(j - t * m) / w|)) <
          |(passageTime ω (vtx a i) (vtx (a + m) (i + j)) : ℝ) -
            m * slopeCost μ ((j : ℝ) / m)|} ≤ ENNReal.ofReal (Real.exp (-v)) := by
  exact @measure_pair_tail_of_inputs
    @measure_abs_passageTime_sub_gt_le_envelopeB_input_of_useful
    F _ hF P _ hP μ hμ K hK

/-- Free connector bounds in both orientations (pl:1876–1886). -/
theorem measure_free_connect
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (K : ℝ) (hK : 1 ≤ K) :
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 / 32 ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 →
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
            ENNReal.ofReal (C * Real.exp (-v)) := by
  exact @measure_free_connect_of_inputs
    @strictConvex_timeConstant_input_of_useful
    @measure_abs_passageTime_sub_gt_le_envelopeB_input_of_useful
    F _ hF P _ hP μ hμ K hK

end FPPCurvature
