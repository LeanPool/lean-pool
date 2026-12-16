/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs
public import LeanPool.FPPFluctuations.Lattice.ScTail.Defs
import LeanPool.FPPFluctuations.Lattice.ScTightGlobal.Near
import LeanPool.FPPFluctuations.Lattice.ScTightGlobal.Far
import LeanPool.FPPFluctuations.Lattice.ScWidth.Bounds
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import Mathlib.Tactic.Linarith

/-! Uniform coercivity for the free kernel, from scales.tex, lines 436–450. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- The probability of a shortfall somewhere on the two faces has a uniform
stretched exponential bound in the additive allowance. -/
theorem sc_measure_free_kernel_shortfall_le_of_atom_lt_half
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2)
    (X₀ H : ℝ) (_hX₀ : 1 ≤ X₀) (hH : 0 < H) :
    ∃ (C c₀ ε₀ : ℝ) (n₀ : ℕ), 0 < C ∧ 0 < c₀ ∧ 0 < ε₀ ∧ 2 ≤ n₀ ∧
    ∀ (c : ScStripFrame) (A x : ℝ), n₀ ≤ c.n → 1 ≤ A → 1 ≤ x → x ≤ X₀ → |c.t| ≤ 2 →
      ScRecordTail P μ ρ c.n A → c.Q = envelopeB μ ρ (A * x) c.n c.t →
      c.width μ ≤ ε₀ * c.n →
      ∀ (o : Vertex 1) (N : ℕ), 2 ≤ N → (N : ℝ) ≤ H * c.n → ∀ l : ℝ, 0 ≤ l →
        P {ω | ∃ i j : ℤ,
          c.freeKernel μ o N ω i j <
            c₀ * |c.startHeight μ i - c.endHeight μ N j| -
              l - (|c.startHeight μ i| + |c.endHeight μ N j|) / 4} ≤
          ENNReal.ofReal (C * Real.exp (-(c₀ * (1 + l) ^ ((1 : ℝ) / 4)))) := by
  obtain ⟨q, hq, hwidth⟩ := scWidth_bounds μ hρ hρ'.le
  obtain ⟨B₁, b₁, ε₁, L, n₁, hB₁, hb₁, hε₁, hL, hn₁, hnear⟩ :=
    sc_tight_measure_near F hexp hatom P hP μ hμ ρ hρ hρ' hH hq
  obtain ⟨B₂, b₂, β, ε₂, n₂, hB₂, hb₂, hβ, hε₂, hfar⟩ :=
    sc_tight_measure_far F hexp hatom P hP μ hμ hH hq
  let c₀ := min (min 1 β) (min b₁ b₂)
  have hc₀ : 0 < c₀ := lt_min (lt_min one_pos hβ) (lt_min hb₁ hb₂)
  have hc₀₁ : c₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hc₀β : c₀ ≤ β := (min_le_left _ _).trans (min_le_right _ _)
  have hcb₁ : c₀ ≤ b₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hcb₂ : c₀ ≤ b₂ := (min_le_right _ _).trans (min_le_right _ _)
  let C := B₁ + B₂ + Real.exp (c₀ * (1 + L) ^ (1 / 4 : ℝ))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, c₀, min ε₁ ε₂, max n₁ n₂, hC, hc₀, lt_min hε₁ hε₂,
    hn₁.trans (le_max_left _ _), ?_⟩
  intro c A x hn hA hx _hx₀ ht hreg hQ hw o N hN hHN l hl
  have hnR : (1 : ℝ) ≤ c.n := by exact_mod_cast c.hn
  obtain ⟨hlow, hqw, _, _⟩ :=
    hwidth c.n (A * x) c.t c.hn (one_le_mul_of_one_le_of_one_le hA hx) (ht.trans (by norm_num))
  rw [← hQ] at hlow hqw
  have hqQ : q ≤ c.Q := calc
    q = q * 1 := by rw [mul_one]
    _ ≤ q * (A * x) ^ 2 := mul_le_mul_of_nonneg_left
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hA hx)) hq.le
    _ ≤ q * (A * x) ^ 2 * (c.n : ℝ) ^ ρ :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hnR hρ.le)
    _ ≤ _ := hlow
  by_cases hlarge : L ≤ l
  · have hn₁' := (le_max_left n₁ n₂).trans hn
    have hn₂' := (le_max_right n₁ n₂).trans hn
    have hw₁ : c.width μ ≤ ε₁ * c.n :=
      hw.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
    have hw₂ : c.width μ ≤ ε₂ * c.n :=
      hw.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
    have h₁ := hnear c A x hn₁' hA hx ht hreg hQ hw₁ hqQ o N hHN l hlarge
    have h₂ := hfar c hn₂' ht hw₂ hqQ hqw o N hN hHN l hl
    refine (measure_mono ?_).trans ((measure_union_le _ _).trans
      ((add_le_add h₁ h₂).trans ?_))
    · rintro ω ⟨i, j, hbad⟩
      rcases le_or_gt (c.width μ * |c.startHeight μ i - c.endHeight μ N j|) ((c.n : ℝ) / 2) with h |
      h
      · exact Or.inl ⟨i, j, h, hbad.trans_le (by
          have hh := mul_le_mul_of_nonneg_right hc₀₁ (abs_nonneg
            (c.startHeight μ i - c.endHeight μ N j))
          linarith only [hh])⟩
      · exact Or.inr ⟨i, j, h, hbad.trans_le (by
          have hh := mul_le_mul_of_nonneg_right hc₀β (abs_nonneg
            (c.startHeight μ i - c.endHeight μ N j))
          linarith only [hh])⟩
    · let s := (1 + l) ^ (1 / 4 : ℝ)
      have hs : 0 ≤ s := by dsimp [s]; positivity
      have hex {b : ℝ} (hb : c₀ ≤ b) :
          Real.exp (-(b * s)) ≤ Real.exp (-(c₀ * s)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hb hs))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      change B₁ * Real.exp (-(b₁ * s)) + B₂ * Real.exp (-(b₂ * s)) ≤ C * Real.exp (-(c₀ * s))
      calc
        _ ≤ B₁ * Real.exp (-(c₀ * s)) + B₂ * Real.exp (-(c₀ * s)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hex hcb₁) hB₁.le)
            (mul_le_mul_of_nonneg_left (hex hcb₂) hB₂.le)
        _ ≤ _ := by
          rw [← add_mul]
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          dsimp [C]
          exact le_add_of_nonneg_right (Real.exp_pos _).le
  · have hs : (1 + l) ^ (1 / 4 : ℝ) ≤ (1 + L) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith only [lt_of_not_ge hlarge]) (by norm_num)
    have hle : 1 ≤ C * Real.exp (-(c₀ * (1 + l) ^ (1 / 4 : ℝ))) := calc
      1 = Real.exp (c₀ * (1 + L) ^ (1 / 4 : ℝ)) * Real.exp (-(c₀ * (1 + L) ^ (1 / 4 : ℝ))) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ _ := mul_le_mul (by dsimp [C]; exact le_add_of_nonneg_left (by positivity))
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hs hc₀.le)))
        (Real.exp_pos _).le hC.le
    exact prob_le_one.trans (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hle)

theorem ScStripFrame.freeKernel_le_stripKernel (c : ScStripFrame) (μ : PtNorm 1)
    (o : Vertex 1) (N : ℕ) (ω : Config 1) (i j : ℤ) :
    (c.freeKernel μ o N ω i j : EReal) ≤ c.stripKernel μ o N ω i j := by
  have hdiff : (o + vtx N j) - (o + vtx 0 i) = vtx N (j - i) := by
    ext
    · simp [vtx]
    · simp [vtx, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  unfold ScStripFrame.freeKernel ScStripFrame.reduced ScStripFrame.stripKernel
  rw [hdiff, div_eq_mul_one_div, EReal.coe_mul, EReal.coe_sub, ← EReal.coe_nnreal_eq_coe_real]
  exact mul_le_mul_of_nonneg_right (EReal.sub_le_sub
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (passageTime_le_stripTime _ _ _ _ _)) le_rfl)
    (EReal.coe_nonneg.mpr (one_div_nonneg.mpr c.hQ.le))

/-- The free-kernel estimate bounds the same shortfalls for the strip kernel. -/
theorem sc_stripKernel_shortfall_subset_freeKernel (c : ScStripFrame) (μ : PtNorm 1)
    (o : Vertex 1) (N : ℕ) (a : ℤ → ℤ → ℝ) :
    {ω | ∃ i j : ℤ, c.stripKernel μ o N ω i j < (a i j : EReal)} ⊆
      {ω | ∃ i j : ℤ, c.freeKernel μ o N ω i j < a i j} := by
  rintro ω ⟨i, j, h⟩
  exact ⟨i, j, EReal.coe_lt_coe_iff.mp ((c.freeKernel_le_stripKernel μ o N ω i j).trans_lt h)⟩

end FPPLattice
