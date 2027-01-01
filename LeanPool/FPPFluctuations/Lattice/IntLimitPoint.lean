/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntLimitPoint.UpperTail
public import LeanPool.FPPFluctuations.Lattice.IntEpiProps
import LeanPool.FPPFluctuations.Lattice.IntLimitPoint.Integrability

/-! Fixed-offset cost integrability used in intrinsic.tex, line 525. -/

public section

namespace FPPLattice

open CurvatureVariance Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

theorem int_limit_point_integrable_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_strictConvex : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_int_pair_tail : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 →
        ∀ n : ℕ, 1 ≤ n → ∀ q w : ℝ, 0 < q → 0 < w → envelopeB μ (1 / 10) 1 n t ≤ K * q → w ≤ q ^ 2 →
        ∀ a i : ℤ, ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ, |(j : ℝ) / m| ≤ 2 →
        ∀ v : ℝ, 1 ≤ v →
          P {ω | C * q * v ^ 2 * (intTimeFactor ((m : ℝ) / n) +
              Real.sqrt (|(j - t * m) / w|)) <
            |(passageTime ω (vtx a i) (vtx (a + m) (i + j)) : ℝ) -
              m * slopeCost μ ((j : ℝ) / m)|} ≤ ENNReal.ofReal (Real.exp (-v)))
    (h_int_strip_compare_on_window : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
      (hq : ∀ j, 0 < scaleR μ (n j) (t j))
      (a : ℕ → ℤ) (m : ℕ → ℕ) (α β : ℝ) (_hα : 0 < α)
      (_hm : ∀ᶠ j in atTop, α * n j ≤ (m j : ℝ) ∧ (m j : ℝ) ≤ β * n j)
      (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε),
      Tendsto (fun j =>
        let q := scaleR μ (n j) (t j)
        let w := q ^ 2
        let hw := sq_pos_of_pos (hq j)
        let b := a j + (m j : ℤ)
        P {ω | ∃ u v : ℤ, |intSpace (t j) w hw (a j) u| ≤ B ∧
          |intSpace (t j) w hw b v| ≤ B ∧
          (passageTime ω (vtx (a j) u) (vtx b v) : ℝ≥0∞) + ENNReal.ofReal (ε * q) <
            stripTime (a j) b ω (vtx (a j) u) (vtx b v)}) atTop (𝓝 0))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : Adm F)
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
  obtain ⟨C, hC, htail⟩ :=
    int_limit_point_upper_tail_of_inputs (Adm := Adm) h_strictConvex h_int_pair_tail
      h_int_strip_compare_on_window
      F hexp hatom P hP μ hμ n t hn ht hq K hK hcmp L Ldisc hmap hlim
  intro y hy h
  have hh : (h.val : ℝ) = 1 := by norm_num [h]
  let A := C * (intTimeFactor 1 + Real.sqrt |y|)
  have hA : 0 < A := mul_pos hC
    (add_pos_of_pos_of_nonneg (by simp [intTimeFactor]) (Real.sqrt_nonneg _))
  refine intPoint_epiCost_integrable_of_tail (L h : Measure intEpiSpace) 0 y (γ * y) ?_ A hA ?_
  · filter_upwards [hsupport h] with E hE z hz
    simpa only [sub_zero] using hE 0 y z hz
  · intro u hu
    have hh' : |y| ≤ (h.val : ℝ) := hh.symm ▸ hy
    have hcut : (h.val : ℝ) + C * u ^ 2 * (intTimeFactor (h.val : ℝ) + Real.sqrt |y|) =
        1 + A * u ^ 2 := by rw [hh]; dsimp only [A]; ring
    simpa only [hcut] using htail h y hh' u hu

end FPPLattice
