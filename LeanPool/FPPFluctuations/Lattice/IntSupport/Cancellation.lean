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
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Algebra.Order.Round
import LeanPool.FPPFluctuations.Lattice.IntSupport.Connections
import LeanPool.FPPFluctuations.Lattice.IntSupport.Geometry
import LeanPool.FPPFluctuations.Lattice.IntSupport.Rounding
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
import Mathlib.Tactic.Linarith

/-! A negative two-point cancellation would give persistent cheap central crossings. -/

public section

open CurvatureVariance Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace FPPLattice

/-- Concatenation bounds the total cost of two supported displacements with net displacement zero.
-/
theorem int_support_two_point_nonneg
    {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop)
    (ht : ∀ j, |t j| ≤ 1) (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (K : ℝ) (hK : 1 ≤ K)
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
    (hneg : intNoNegative P μ n t) (C : ℝ) (hC : 0 < C)
    (htail : ∀ t : ℝ, |t| ≤ 1 →
      ∀ n : ℕ, 1 ≤ n → ∀ q w : ℝ, 0 < q → 0 < w → envelopeB μ (1 / 10) 1 n t ≤ K * q → w ≤ q ^ 2 →
      ∀ a i : ℤ, ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ, |(j : ℝ) / m| ≤ 2 →
      ∀ v : ℝ, 1 ≤ v →
        P {ω | C * q * v ^ 2 * (intTimeFactor ((m : ℝ) / n) +
            Real.sqrt (|(j - t * m) / w|)) <
          |(passageTime ω (vtx a i) (vtx (a + m) (i + j)) : ℝ) -
            m * slopeCost μ ((j : ℝ) / m)|} ≤ ENNReal.ofReal (Real.exp (-v)))
    (d₁ d₂ c₁ c₂ α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hzero : α * d₁ + β * d₂ = 0)
    (h₁ h₂ : ℚ) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (p₁ p₂ : ℝ) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hjoin₁ : ∀ᶠ j in atTop, ∀ a i : ℤ,
      let m := intDuration h₁ (n j)
      let q := scaleR μ (n j) (t j)
      let w := q ^ 2
      let b := symmSecant μ (t j) (w / n j)
      ENNReal.ofReal p₁ ≤ P {ω | intFreeCost μ (t j) b q (hq j) ω
        (vtx a i) (vtx (a + m) (i + round ((m : ℝ) * t j + d₁ * w))) ≤ c₁})
    (hjoin₂ : ∀ᶠ j in atTop, ∀ a i : ℤ,
      let m := intDuration h₂ (n j)
      let q := scaleR μ (n j) (t j)
      let w := q ^ 2
      let b := symmSecant μ (t j) (w / n j)
      ENNReal.ofReal p₂ ≤ P {ω | intFreeCost μ (t j) b q (hq j) ω
        (vtx a i) (vtx (a + m) (i + round ((m : ℝ) * t j + d₂ * w))) ≤ c₂}) :
    0 ≤ α * c₁ + β * c₂ := by
  by_contra! hbad
  obtain ⟨hqT, U, hU, hwidth⟩ := int_support_scale_bounds μ K hK n t hn ht hcmp
  let D := |d₁| + |d₂|
  have hD : 0 ≤ D := add_nonneg (abs_nonneg _) (abs_nonneg _)
  obtain ⟨l, hl⟩ := exists_nat_gt (max (D + 1) ((D + 1) * U) + 2)
  let H : ℚ := l
  have hH : max (D + 1) ((D + 1) * U) + 2 ≤ (H : ℝ) := by
    simpa only [H, Rat.cast_natCast] using hl.le
  have hH₀ : 0 < H := by
    have hh := (add_le_add (le_max_left (D + 1) ((D + 1) * U)) (le_refl 2)).trans hH
    exact_mod_cast (show (0 : ℝ) < H by linarith only [hh, hD])
  let R : ℝ := (H : ℝ) + 1
  let c := R + C * (1 + R + Real.sqrt R)
  obtain ⟨A, B, hdisp, hcost⟩ := int_support_round_counts α β d₁ d₂ c₁ c₂ c hα hβ hzero hbad
  let T := (A : ℚ) * h₁ + (B : ℚ) * h₂ + H
  have hT : 0 < T := by dsimp only [T]; positivity
  let p := ENNReal.ofReal p₁ ^ A * ENNReal.ofReal p₂ ^ B * (1 / 2)
  have hp : 0 < p := by
    dsimp only [p]
    exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.mul_pos_iff.mpr
      ⟨ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hp₁) A,
        ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hp₂) B⟩, by norm_num⟩
  have hbig := hqT.eventually_ge_atTop ((A : ℝ) + B + 1)
  have hscale := hqT.eventually_ge_atTop (μ.val (pt2 0 1) / 2)
  have hprob : ∀ᶠ j in atTop, p ≤ P (intCheapEvent μ (n j) (t j) T 1) := by
    filter_upwards [hjoin₁, hjoin₂, hwidth, hcmp, hbig, hscale,
      hn.eventually_ge_atTop (A + B + 1)] with j hj₁ hj₂ hjw hjcmp hjq hjscale hjn
    let s := n j
    let u := t j
    let q := scaleR μ s u
    let w := q ^ 2
    let b := symmSecant μ u (w / s)
    let m₁ := intDuration h₁ s
    let m₂ := intDuration h₂ s
    let k₁ := round ((m₁ : ℝ) * u + d₁ * w)
    let k₂ := round ((m₂ : ℝ) * u + d₂ * w)
    let N := intDuration T s
    let a := A * m₁ + B * m₂
    let i := (A : ℤ) * k₁ + (B : ℤ) * k₂
    let m := N - a
    let k := round ((N : ℝ) * u) - i
    have hq₁ : 1 ≤ q := by
      change (A : ℝ) + B + 1 ≤ q at hjq
      linarith only [hjq, Nat.cast_nonneg (α := ℝ) A, Nat.cast_nonneg (α := ℝ) B]
    have hw : (A : ℝ) + B + 1 ≤ w := by
      refine hjq.trans ?_
      dsimp only [w]
      nlinarith only [sq_nonneg (q - 1), hq₁]
    have hs : 1 ≤ s := (Nat.le_add_left 1 (A + B)).trans hjn
    have hs₀ : 0 < (s : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hs |> Nat.pos_of_ne_zero)
    have hq₀ : 0 < q := hq j
    have heq : (s : ℝ) * secondDiff μ u (q ^ 2 / s) = q := (scaleR_spec μ hs₀ u).2
    have hgeom : a + m = N ∧ 1 ≤ m ∧ |((k : ℝ) - u * m) / w| ≤ (m : ℝ) / s ∧
        (m : ℝ) / s ≤ R ∧ |(k : ℝ) / m| ≤ 2 :=
      int_support_correction_geometry s A B hjn h₁ h₂ hh₁.le hh₂.le H D U u w d₁ d₂
        hD hU hH (ht j) hw hjw hdisp
    obtain ⟨ha, hm, hd, hr, hk⟩ := hgeom
    have hm₀ : 0 < (m : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hm |> Nat.pos_of_ne_zero)
    have ht' := htail u (ht j) s hs q w hq₀ (sq_pos_of_pos hq₀) hjcmp le_rfl a i m hm k hk 1 le_rfl
    simp only [one_pow, mul_one] at ht'
    have hcorr := int_support_correction_cost μ hs₀ hm₀ hq₀ heq (a : ℤ) i k hC hd hr ht'
    have h₁' := int_support_repeat_cost hP μ u b q hq₀ m₁ k₁ c₁ (ENNReal.ofReal p₁) hj₁ A 0 0
    have h₂' := int_support_repeat_cost hP μ u b q hq₀ m₂ k₂ c₂ (ENNReal.ofReal p₂) hj₂ B ((A : ℤ)
      * m₁) ((A : ℤ) * k₁)
    simp only [zero_add] at h₁'
    have h₁'' : ENNReal.ofReal p₁ ^ A ≤ P {ω | intFreeCost μ u b q hq₀ ω 0
        (vtx ((A : ℤ) * m₁) ((A : ℤ) * k₁)) ≤ (A : ℝ) * c₁} := h₁'
    have h₂'' : ENNReal.ofReal p₂ ^ B ≤ P {ω | intFreeCost μ u b q hq₀ ω
        (vtx ((A : ℤ) * m₁) ((A : ℤ) * k₁)) (vtx a i) ≤ (B : ℝ) * c₂} := by
      simpa only [a, i, Nat.cast_add, Nat.cast_mul] using h₂'
    have hjoined := int_support_join_costs hP μ u b q hq₀ _ _ _ _ _ _ _ h₁'' h₂''
    have hac : (a : ℤ) + (m : ℤ) = (N : ℤ) := by exact_mod_cast ha
    have hik : i + k = round ((N : ℝ) * u) := add_sub_cancel ..
    rw [hac, hik] at hcorr
    have hfull := int_support_join_costs hP μ u b q hq₀ _ _ _ _ _ _ _ hjoined hcorr
    refine hfull.trans ((measure_mono ?_).trans
      (measure_mono (int_support_cheap_of_free μ hs₀ u T (hq j) hjscale)))
    exact fun ω hω => hω.trans hcost
  have hsmall := (hneg T hT 1 zero_lt_one).eventually_lt_const hp
  obtain ⟨j, hj, hj'⟩ := (hprob.and hsmall).exists
  exact hj'.not_ge hj

end FPPLattice

end
