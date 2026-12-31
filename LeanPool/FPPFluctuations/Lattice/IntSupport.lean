/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.IntLaws
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Algebra.Order.Round
public import Mathlib.MeasureTheory.Measure.Support
import LeanPool.FPPFluctuations.Lattice.IntLimitLogic.Deterministic
import LeanPool.FPPFluctuations.Lattice.IntSupport.Cancellation
import Mathlib.Tactic.Linarith

/-! The limiting epigraphs admit a common supporting slope (intrinsic.tex, lines 401–417). -/

public section

open CurvatureVariance Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

private theorem int_support_large_chords
    (L : {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (C : ℝ) (hC : 0 < C)
    (htail : ∀ h : {h : ℚ // 0 < h}, ∀ d : ℝ, |d| ≤ (h.val : ℝ) →
      ∀ u : ℝ, 1 ≤ u →
        1 - ENNReal.ofReal (Real.exp (-u)) ≤
          (L h : Measure intEpiSpace)
            {E | intEpiReach E 0 d ((h.val : ℝ) +
              C * u ^ 2 * (intTimeFactor (h.val : ℝ) + Real.sqrt |d|))})
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ d : ℝ, |d| = r →
      ∃ (h : {h : ℚ // 0 < h}) (E : intEpiSpace) (z : ℝ),
        E ∈ (L h : Measure intEpiSpace).support ∧ intEpiReach E 0 d z ∧ z ≤ (1 + ε) * r := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 ((2 * C / ε) ^ 2))
  let r : ℝ := N
  have hr₁ : 1 < r := (le_max_left ..).trans_lt hN
  have hr : 0 < r := zero_lt_one.trans hr₁
  have hN₀ : 0 < (N : ℚ) := by exact_mod_cast (show (0 : ℝ) < (N : ℝ) from hr)
  let h : {h : ℚ // 0 < h} := ⟨N, hN₀⟩
  have hhr : (h.val : ℝ) = r := Rat.cast_natCast N
  have hf : intTimeFactor r = Real.sqrt r := ite_eq_right hr₁.not_ge
  have hroot := Real.sqrt_lt_sqrt (sq_nonneg (2 * C / ε)) ((le_max_right ..).trans_lt hN)
  rw [Real.sqrt_sq (by positivity : 0 ≤ 2 * C / ε), div_lt_iff₀ hε] at hroot
  have hcost : r + C * (Real.sqrt r + Real.sqrt r) ≤ (1 + ε) * r := by
    change 2 * C < Real.sqrt r * ε at hroot
    have hh : 2 * C * Real.sqrt r ≤ ε * r := calc
      _ ≤ (Real.sqrt r * ε) * Real.sqrt r := mul_le_mul_of_nonneg_right hroot.le (Real.sqrt_nonneg
        r)
      _ = ε * Real.sqrt r ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hr.le]
    nlinarith only [hh]
  refine ⟨r, hr, fun d hd => ?_⟩
  let z := r + C * (Real.sqrt r + Real.sqrt r)
  have he := htail h d (by rw [hhr, hd]) 1 le_rfl
  rw [hhr, hf, hd, one_pow, mul_one] at he
  have hpos : 0 < (1 : ℝ≥0∞) - ENNReal.ofReal (Real.exp (-1)) := by
    apply tsub_pos_of_lt
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by simp)
  obtain ⟨E, hreach, hE⟩ :=
    (L h : Measure intEpiSpace).nonempty_inter_support_of_pos (hpos.trans_le he)
  exact ⟨h, E, z, hE, hreach, hcost⟩

/-- All positive rational durations share a supporting slope, given the three deferred estimates. -/
theorem int_limit_supporting_slope_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_int_support_point_connection : ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
      (hq : ∀ j, 0 < scaleR μ (n j) (t j))
      (K : ℝ) (_hK : 1 ≤ K)
      (_hcmp : ∀ᶠ j in atTop,
        envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
      (L : {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
      (Ldisc : ℕ → {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
      (_hmap : ∀ j h, (Ldisc j h : Measure intEpiSpace) =
        P.map (intNaturalEpi μ (n j) (t j) (hq j) (intDuration h.val (n j))))
      (_hlim : ∀ h, Tendsto (fun j => Ldisc j h) atTop (𝓝 (L h)))
      (h : {h : ℚ // 0 < h}) (E : intEpiSpace)
      (_hE : E ∈ (L h : Measure intEpiSpace).support)
      (x y z : ℝ) (_hreach : intEpiReach E x y z)
      (ε : ℝ) (_hε : 0 < ε),
      ∃ τ : ℚ, 0 < τ ∧ ∃ p : ℝ, 0 < p ∧
        ∀ᶠ j in atTop, ∀ a i : ℤ,
          let m := intDuration (h.val + 2 * τ) (n j)
          let q := scaleR μ (n j) (t j)
          let w := q ^ 2
          let b := symmSecant μ (t j) (w / n j)
          let u := vtx a i
          let v := vtx (a + m) (i + round ((m : ℝ) * t j + (y - x) * w))
          ENNReal.ofReal p ≤ P {ω | intFreeCost μ (t j) b q (hq j) ω u v ≤ z + ε})
    (h_int_limit_point_upper_tail : ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
      (hq : ∀ j, 0 < scaleR μ (n j) (t j))
      (K : ℝ) (_hK : 1 ≤ K)
      (_hcmp : ∀ᶠ j in atTop,
        envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
      (L : {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
      (Ldisc : ℕ → {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
      (_hmap : ∀ j h, (Ldisc j h : Measure intEpiSpace) =
        P.map (intNaturalEpi μ (n j) (t j) (hq j) (intDuration h.val (n j))))
      (_hlim : ∀ h, Tendsto (fun j => Ldisc j h) atTop (𝓝 (L h))),
      ∃ C : ℝ, 0 < C ∧ ∀ h : {h : ℚ // 0 < h}, ∀ d : ℝ, |d| ≤ (h.val : ℝ) →
        ∀ u : ℝ, 1 ≤ u →
          1 - ENNReal.ofReal (Real.exp (-u)) ≤
            (L h : Measure intEpiSpace)
              {E | intEpiReach E 0 d ((h.val : ℝ) +
                C * u ^ 2 * (intTimeFactor (h.val : ℝ) + Real.sqrt |d|))})
    (h_int_pair_tail : ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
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
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (K : ℝ) (hK : 1 ≤ K)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
    (hneg : intNoNegative P μ n t)
    (L : {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (Ldisc : ℕ → {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j h, (Ldisc j h : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (intDuration h.val (n j))))
    (hlim : ∀ h, Tendsto (fun j => Ldisc j h) atTop (𝓝 (L h))) :
    ∃ γ : ℝ, |γ| ≤ 1 ∧ ∀ h, ∀ᵐ E ∂(L h : Measure intEpiSpace),
      ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z := by
  obtain ⟨C, hC, htail⟩ := h_int_pair_tail F hexp hatom P hP μ hμ K hK
  obtain ⟨C', hC', hpoint⟩ :=
    h_int_limit_point_upper_tail F hexp hatom P hP μ hμ n t hn ht hq K hK hcmp L Ldisc hmap hlim
  let S : Set (ℝ × ℝ) := {p | ∃ (h : {h : ℚ // 0 < h}) (E : intEpiSpace),
    E ∈ (L h : Measure intEpiSpace).support ∧
      ∃ x y : ℝ, p.1 = y - x ∧ intEpiReach E x y p.2}
  have hclose : ∀ p p' : ℝ × ℝ, p ∈ S → p' ∈ S → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a * p.1 + b * p'.1 = 0 → 0 ≤ a * p.2 + b * p'.2 := by
    rintro ⟨d₁, z₁⟩ ⟨d₂, z₂⟩ ⟨h₁, E₁, hE₁, x₁, y₁, rfl, hr₁⟩
      ⟨h₂, E₂, hE₂, x₂, y₂, rfl, hr₂⟩ a b ha hb hzero
    change 0 ≤ a * z₁ + b * z₂
    by_contra! hbad
    let ε := -(a * z₁ + b * z₂) / (2 * (1 + a + b))
    have hden : 0 < 2 * (1 + a + b) := by positivity
    have hε : 0 < ε := div_pos (neg_pos.mpr hbad) hden
    have hεeq : ε * (2 * (1 + a + b)) = -(a * z₁ + b * z₂) := div_mul_cancel₀ _ hden.ne'
    obtain ⟨τ₁, hτ₁, p₁, hp₁, hj₁⟩ :=
      h_int_support_point_connection F hexp hatom P hP μ hμ n t hn ht hq K hK hcmp
        L Ldisc hmap hlim h₁ E₁ hE₁ x₁ y₁ z₁ hr₁ ε hε
    obtain ⟨τ₂, hτ₂, p₂, hp₂, hj₂⟩ :=
      h_int_support_point_connection F hexp hatom P hP μ hμ n t hn ht hq K hK hcmp
        L Ldisc hmap hlim h₂ E₂ hE₂ x₂ y₂ z₂ hr₂ ε hε
    have hh := int_support_two_point_nonneg hP μ n t hn ht hq K hK hcmp hneg C hC htail
      (y₁ - x₁) (y₂ - x₂) (z₁ + ε) (z₂ + ε) a b ha hb hzero
      (h₁.val + 2 * τ₁) (h₂.val + 2 * τ₂)
      (add_pos h₁.property (by positivity)) (add_pos h₂.property (by positivity)) p₁ p₂ hp₁ hp₂ hj₁
          hj₂
    nlinarith only [hh, hεeq, hε, mul_nonneg hε.le ha, mul_nonneg hε.le hb]
  have hchords (ε : ℝ) (hε : 0 < ε) :
      ∃ r : ℝ, 0 < r ∧ ∀ d : ℝ, |d| = r → ∃ z, (d, z) ∈ S ∧ z ≤ (1 + ε) * r := by
    obtain ⟨r, hr, hchord⟩ := int_support_large_chords L C' hC' hpoint ε hε
    refine ⟨r, hr, fun d hd => ?_⟩
    obtain ⟨h, E, z, hE, hreach, hz⟩ := hchord d hd
    exact ⟨z, ⟨h, E, hE, 0, d, (sub_zero d).symm, hreach⟩, hz⟩
  have hplus (ε : ℝ) (hε : 0 < ε) :
      ∃ d z : ℝ, (d, z) ∈ S ∧ 0 < d ∧ z ≤ (1 + ε) * d := by
    obtain ⟨r, hr, hchord⟩ := hchords ε hε
    obtain ⟨z, hz, hbound⟩ := hchord r (abs_of_pos hr)
    exact ⟨r, z, hz, hr, hbound⟩
  have hminus (ε : ℝ) (hε : 0 < ε) :
      ∃ d z : ℝ, (d, z) ∈ S ∧ d < 0 ∧ z ≤ (1 + ε) * (-d) := by
    obtain ⟨r, hr, hchord⟩ := hchords ε hε
    obtain ⟨z, hz, hbound⟩ := hchord (-r) ((abs_neg r).trans (abs_of_pos hr))
    exact ⟨-r, z, hz, neg_lt_zero.mpr hr, by simpa only [neg_neg] using hbound⟩
  obtain ⟨γ, hγ, hsupport⟩ := int_supporting_slope S hclose hplus hminus
  refine ⟨γ, hγ, fun h => ?_⟩
  filter_upwards [(L h : Measure intEpiSpace).support_mem_ae] with E hE x y z hreach
  exact hsupport (y - x, z) ⟨h, E, hE, x, y, rfl, hreach⟩

end FPPLattice

end
