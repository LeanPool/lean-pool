/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScBalLimit.Comparison
import LeanPool.FPPFluctuations.Lattice.ScBal.Moments
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Weak convergence of the integrated winner comparison via bounded continuous tests. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Field" => C(Plane, ℝ)
local notation "step" => (fun k : ℕ => 1 / ((k : ℝ) + 1))

theorem sc_bal_limit_clamped_quotients {f : Field} {z : Plane} {L : ℝ}
    (hf : DifferentiableAt ℝ (f : Plane → ℝ) z)
    (hL : ∀ x y : Plane, |f x - f y| ≤ L * (|x 0 - y 0| + |x 1 - y 1|))
    (i : Fin 2) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    Tendsto (fun k => scBalLimitDifference z (ε * step k) L i f) atTop
      (𝓝 (-fderiv ℝ (f : Plane → ℝ) z (EuclideanSpace.single i 1))) := by
  let v : Plane := EuclideanSpace.single i 1
  let t (k : ℕ) := ε * step k
  have ha (k : ℕ) : 0 < step k := by positivity
  have hεabs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have ht (k : ℕ) : t k ≠ 0 := mul_ne_zero hεne (ha k).ne'
  have hv (s : ℝ) : EuclideanSpace.single i s = s • v := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [v, PiLp.smul_apply]
    · simp [v, PiLp.smul_apply, hj]
  have hb (s : ℝ) (hs : s ≠ 0) : |-(f (z + EuclideanSpace.single i s) - f z) / s| ≤ L := by
    rw [abs_div, abs_neg, div_le_iff₀ (abs_pos.mpr hs)]
    have hh := hL (z + EuclideanSpace.single i s) z
    fin_cases i <;> simpa [PiLp.add_apply, PiLp.single_apply] using hh
  have hmain := (sc_bal_limit_tendsto_quotient hf (ε • v)).const_mul (-ε)
  have heq : -ε * fderiv ℝ (f : Plane → ℝ) z (ε • v) =
      -fderiv ℝ (f : Plane → ℝ) z v := by
    rw [map_smul, smul_eq_mul]
    rcases hε with rfl | rfl <;> ring
  rw [heq] at hmain
  refine hmain.congr' (.of_forall fun k => ?_)
  change -ε * ((f (z + step k • (ε • v)) - f z) / step k) =
    scBalLimitClamp L (-(f (z + EuclideanSpace.single i (t k)) - f z) / t k)
  rw [sc_bal_limit_clamp_eq _ _ (hb _ (ht k)), hv]
  dsimp only [t]
  rw [mul_smul,
    smul_comm ε (step k)]
  have hεsq : ε ^ 2 = 1 := by rw [← sq_abs, hεabs]; norm_num
  field_simp [(ha k).ne', hεne]
  linear_combination -(f (z + step k • ε • v) - f z) * hεsq

/-- The first-offer comparison yields a weighted derivative identity for the limiting test law. -/
theorem sc_bal_limit_weighted
    (c : ℕ → ScStripFrame) (μ : PtNorm 1) (N : ℕ → ℕ) (φ : ℕ → Fin 2 → ℝ → ℝ)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (z : Plane)
    (U : ℕ → Config 1 → Field) (hU : ∀ j, Measurable (U j))
    (hrep : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ v,
      (c j).penalized μ 0 (N j) (φ j) ω v = (U j ω v : EReal))
    (Λ : ProbabilityMeasure Field) (W : Field → Field) (hW : Continuous W)
    (hlim : Tendsto (fun j => ProbabilityMeasure.map (⟨P, inferInstance⟩ :
      ProbabilityMeasure (Config 1)) (U j)) atTop (𝓝 (Λ.map W)))
    (L D R : ℝ) (hL₀ : 0 ≤ L) (hD₀ : 0 ≤ D) (hR : L ≤ R)
    (ξ B : ℕ → ℝ) (hξ : ∀ j, 0 < ξ j) (hξlim : Tendsto ξ atTop (𝓝 0))
    (hBlim : Tendsto B atTop (𝓝 0))
    (hpen : ∀ᶠ j in atTop,
      (∀ i u, HasDerivAt (φ j i) (deriv (φ j i) u) u) ∧
      (∀ i u, |deriv (φ j i) u| ≤ L) ∧
      ∀ i u v, |deriv (φ j i) u - deriv (φ j i) v| ≤ D * |u - v|)
    (win : ℕ → Config 1 × ℝ → Bool × ℤ × ℤ) (hm : ∀ j, Measurable (win j))
    (hwin : ∀ᶠ j in atTop,
      (∀ᵐ ω ∂P, ∀ r : ℝ, let a := win j (ω, r)
        (c j).twoOffer μ (N j) (φ j) (ξ j) r ω z a.1 a.2.1 a.2.2 =
          (c j).twoMin μ (N j) (φ j) (ξ j) r ω z) ∧
      |∫ r in (-R)..R, ∫ ω,
        let a := win j (ω, r)
        if a.1 then deriv (φ j 0) ((c j).startHeight μ a.2.1 - z 0 + ξ j) +
          deriv (φ j 1) ((c j).endHeight μ (N j) a.2.2 - z 1) else 0 ∂P| ≤ B j)
    (p : Fin 2 → Field → ℝ)
    (hp : ∀ᵐ (f : Field) ∂(Λ : Measure Field), ∀ (i : Fin 2) (ε : ℝ), ε = 1 ∨ ε = -1 →
      Tendsto (fun k => scBalLimitDifference z (ε * step k) L i (W f)) atTop (𝓝 (p i f))) :
    (∫ f, (R - p 0 f) * (p 0 f + p 1 f) ∂(Λ : Measure Field)) = 0 := by
  let q (s : ℝ) := scBalLimitDifference z (-s) L
  let T (s : ℝ) (f : Field) := (R - q s 0 f) * (q s 0 f + q s 1 f)
  let G (s : ℝ) := scBalLimitGap z s L
  have hR₀ := hL₀.trans hR
  have hcT (s : ℝ) : Continuous (T s) :=
    (continuous_const.sub (sc_bal_limit_difference_continuous z (-s) L 0)).mul
      ((sc_bal_limit_difference_continuous z (-s) L 0).add (sc_bal_limit_difference_continuous z
        (-s) L 1))
  have hb (s : ℝ) (i : Fin 2) (f : Field) : |q s i f| ≤ L := sc_bal_limit_clamp_abs _ _ hL₀
  have hTb (s : ℝ) (f : Field) : |T s f| ≤ (R + L) * (2 * L) := by
    rw [show T s f = (R - q s 0 f) * (q s 0 f + q s 1 f) from rfl, abs_mul]
    exact mul_le_mul
      ((abs_sub _ _).trans (by rw [abs_of_nonneg hR₀]; linarith only [hb s 0 f]))
      ((abs_add_le ..).trans (by linarith only [hb s 0 f, hb s 1 f]))
      (abs_nonneg _) (by positivity)
  have htest (g : Field → ℝ) (hg : Continuous g) (M : ℝ) (hM : ∀ f, |g f| ≤ M) :
      Tendsto (fun j => ∫ ω, g (U j ω) ∂P) atTop (𝓝 (∫ f, g (W f) ∂(Λ : Measure Field))) := by
    have hh := sc_bal_tendsto_integral_test P U hU _ hlim g hg M hM
    change Tendsto _ _ (𝓝 (∫ f, g f ∂Measure.map W (Λ : Measure Field))) at hh
    rwa [integral_map hW.measurable.aemeasurable hg.measurable.aestronglyMeasurable] at hh
  have hfinite (s : ℝ) (hs : 0 < s) : |∫ f, T s (W f) ∂(Λ : Measure Field)| ≤
      (4 * R + 4 * L) * ((∫ f, G s (W f) ∂(Λ : Measure Field)) + D * s) := by
    have ht := (htest (T s) (hcT s) _ (hTb s)).abs
    have hg := htest (G s) (sc_bal_limit_gap_continuous z s L) _
      (sc_bal_limit_gap_abs z s L hL₀)
    let e (j : ℕ) := D * s + 2 * ((L + 2 * R) * ξ j) / s
    have he : Tendsto e atTop (𝓝 (D * s)) := by
      simpa only [e, mul_zero, zero_div, add_zero] using
        (((hξlim.const_mul (L + 2 * R)).const_mul 2).div_const s).const_add (D * s)
    have hlast : Tendsto (fun j => (2 * R + 4 * L) * (D * ξ j)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hξlim.const_mul D).const_mul (2 * R + 4 * L)
    apply le_of_tendsto_of_tendsto ht
      (show Tendsto (fun j => B j + ((4 * R + 4 * L) * ((∫ ω, G s (U j ω) ∂P) + e j) +
        (2 * R + 4 * L) * (D * ξ j))) atTop _ from by
          simpa only [zero_add, add_zero] using hBlim.add (((hg.add he).const_mul _).add hlast))
    filter_upwards [hrep, hpen, hwin] with j hj hpj hwj
    have hh := sc_bal_limit_two_offer_comparison (c j) μ (N j) (φ j) P z (U j) (hU j)
      hj L D R (ξ j) hL₀ hD₀ hR (hξ j) hpj.1 hpj.2.1 hpj.2.2 (win j) (hm j) hwj.1 s hs
    dsimp only at hh
    let I : ℝ := ∫ r in (-R)..R, ∫ ω,
      let a := win j (ω, r)
      if a.1 then deriv (φ j 0) ((c j).startHeight μ a.2.1 - z 0 + ξ j) +
        deriv (φ j 1) ((c j).endHeight μ (N j) a.2.2 - z 1) else 0 ∂P
    have htri := abs_sub_le (∫ ω, T s (U j ω) ∂P) I 0
    rw [sub_zero, sub_zero, abs_sub_comm _ I] at htri
    exact htri.trans ((add_le_add hh hwj.2).trans_eq (add_comm _ _))
  have hGlim : Tendsto (fun k => ∫ f, G (step k) (W f) ∂(Λ : Measure Field)) atTop (𝓝 0) := by
    have hh := tendsto_integral_of_dominated_convergence (μ := (Λ : Measure Field))
      (fun _ => 4 * L) (F := fun k f => G (step k) (W f)) (f := fun _ => 0)
      (fun k => ((sc_bal_limit_gap_continuous z (step k) L).comp
        hW).measurable.aestronglyMeasurable)
      (integrable_const _) (fun k => .of_forall fun f => by
        rw [Real.norm_eq_abs]; exact sc_bal_limit_gap_abs z _ L hL₀ (W f)) ?_
    · rwa [integral_zero] at hh
    · filter_upwards [hp] with f hf
      have hh (i : Fin 2) := (hf i 1 (Or.inl rfl)).sub (hf i (-1) (Or.inr rfl))
      simpa only [G, scBalLimitGap, one_mul, neg_one_mul, sub_self, abs_zero, add_zero] using
        (hh 0).abs.add (hh 1).abs
  have htlim : Tendsto (fun k => ∫ f, T (step k) (W f) ∂(Λ : Measure Field)) atTop
      (𝓝 (∫ f, (R - p 0 f) * (p 0 f + p 1 f) ∂(Λ : Measure Field))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (R + L) * (2 * L))
      (fun k => ((hcT _).comp hW).measurable.aestronglyMeasurable) (integrable_const _)
      (fun k => .of_forall fun f => by rw [Real.norm_eq_abs]; exact hTb _ _)
    filter_upwards [hp] with f hf
    have hh (i : Fin 2) := hf i (-1) (Or.inr rfl)
    simpa only [T, q, Function.comp_apply, neg_one_mul] using (tendsto_const_nhds.sub (hh 0)).mul
      ((hh 0).add (hh 1))
  have herr := (hGlim.add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul D)).const_mul
    (4 * R + 4 * L)
  simp only [mul_zero, add_zero] at herr
  exact abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto htlim.abs herr
    (.of_forall fun k => hfinite _ (by positivity))) (abs_nonneg _))

end FPPLattice
