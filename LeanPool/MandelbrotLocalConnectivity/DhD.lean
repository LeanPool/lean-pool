/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LyItf
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.QC.MRMT.SmoothCase.Regularity

/-! # The principal solution to first order

`Dh.firstOrder : Ly.FirstOrder`: for a coefficient `μ`, `|μ| ≤ k`, `μ = 0` for `|z| > R`, the
principal solution is `z + (Cμ)(z) + O(k²)`, uniformly in `z`. From the fixed point `h = μ S h +
μ` in `L^p`: `h - μ = μ S h` has norm `O(k²)`.
-/

public section

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal

namespace MLC.Dh
open NoWanderingDomains

/-- a bounded function that vanishes for `|z| > R` is in `L^p`, with norm `O(k)` -/
lemma lp_bd {p : ℝ≥0∞} (R : ℝ) :
    ∃ V : ℝ,
      0 ≤ V ∧
        ∀ (u : ℂ → ℂ) (k : ℝ),
          Measurable u →
            (∀ z, ‖u z‖ ≤ k) →
              (∀ z, R < ‖z‖ → u z = 0) →
                MemLp u p volume ∧ eLpNorm u p volume ≤ ENNReal.ofReal (k * V) :=
  by
  set I : ℂ → ℝ := (closedBall (0 : ℂ) R).indicator fun _ => 1 with hI
  have hIm : MemLp I p volume :=
    memLp_indicator_const p
      (measurableSet_closedBall (x := (0 : ℂ)) (ε := R)).nullMeasurableSet (1 : ℝ)
      (.inr (isCompact_closedBall (0 : ℂ) R).measure_lt_top.ne)
  refine ⟨(eLpNorm I p volume).toReal, ENNReal.toReal_nonneg, fun u k hu hk h0 => ?_⟩
  have hk0 : 0 ≤ k := (norm_nonneg _).trans (hk 0)
  have h1 : ∀ z, ‖u z‖ ≤ k * ‖I z‖ := fun z =>
    by
    by_cases hz : R < ‖z‖
    · rw [h0 z hz, norm_zero]; positivity
    · rw [hI, indicator_of_mem (mem_closedBall_zero_iff.2 (not_lt.1 hz)), norm_one,
        mul_one];
      exact hk z
  have h2 :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hu.aestronglyMeasurable (Eventually.of_forall h1) p
      (μ := volume)
  refine
    ⟨MemLp.of_le_mul hIm hu.aestronglyMeasurable (Eventually.of_forall h1), h2.trans_eq ?_⟩
  rw [ENNReal.ofReal_mul hk0, ENNReal.ofReal_toReal hIm.eLpNorm_lt_top.ne]

/-- **the principal solution to first order** -/
theorem firstOrder : Ly.FirstOrder := by
  intro R _
  obtain ⟨p, hp, hp', S, hS1, hS⟩ := beurling_opNorm_continuous 1 one_pos
  obtain ⟨V, hV, hVb⟩ := lp_bd (p := p) R
  obtain ⟨A, hA, hAb⟩ := norm_cauchyTransform_le_of_memLp_support (R := R) hp hp'
  have hS0 := hS.1
  refine ⟨A * (2 * (2 * V)), 1 / 4, by norm_num, fun b φ k hk hb h0 hφ z => ?_⟩
  have hk0 : 0 ≤ k := (norm_nonneg _).trans (hb 0)
  have hess : eLpNormEssSup b.μ volume ≤ ENNReal.ofReal k := eLpNormEssSup_le_of_ae_bound
      (.of_forall hb)
  have hessk : (eLpNormEssSup b.μ volume).toReal ≤ k := ENNReal.toReal_le_of_le_ofReal hk0 hess
  have hfin : eLpNormEssSup b.μ volume ≠ ⊤ := (hess.trans_lt ENNReal.ofReal_lt_top).ne
  have hkS : (eLpNormEssSup b.μ volume).toReal * S ≤ 1 / 2 :=
      by nlinarith [ENNReal.toReal_nonneg (a := eLpNormEssSup b.μ volume)]
  obtain ⟨m1, m2⟩ := hVb b.μ k b.measurable hb h0
  obtain ⟨h, a1, a2, a3⟩ := exists_lp_fixedPoint_beltrami hp hp' b.measurable hfin hS (by
      linarith) m1
  -- the representative that vanishes for `|z| > R`
  set h' : ℂ → ℂ := fun z => b.μ z * beurling h z + b.μ z with hh'
  have b1 : MemLp h' p volume := a1.ae_eq a2
  have b2 : ∀ z, R < ‖z‖ → h' z = 0 := fun z hz => by simp only [hh', h0 z hz, zero_mul, zero_add]
  have l2 : MemLp h' 2 volume := MemLp.mono_exponent_of_measure_support_ne_top b1 (s :=
      closedBall 0 R) (fun z hz => b2 z (by rwa [mem_closedBall_zero_iff, not_le] at hz))
      (isCompact_closedBall _ _).measure_lt_top.ne hp.le
  have b3 : h' =ᵐ[volume] fun z => b.μ z * beurling h' z + b.μ z := by
    filter_upwards [beurling_congr_ae (l2.ae_eq a2.symm) l2 a2] with z hz
    rw [← hz]
  rw [isPrincipalSolution_unique hφ ⟨p, h', R, hp, hp', b1, b2, b3, fun z => rfl⟩]
  -- the remainder
  have c1 : cauchyTransform h' z - cauchyTransform b.μ z = cauchyTransform (fun z => h' z - b.μ z)
      z := by
    simp only [cauchyTransform]
    rw [← mul_sub, ← integral_sub (integrable_div_sub_of_memLp_of_support hp hp' b1 b2 z)
        (integrable_div_sub_of_memLp_of_support hp hp' m1 h0 z)]
    simp only [sub_div]
  have c2 := hAb _ (b1.sub m1) (fun z hz => by simp only [Pi.sub_apply, b2 z hz, h0 z hz,
      sub_zero]) z
  have c3 : eLpNorm (h' - b.μ) p volume ≤ ENNReal.ofReal (k * (2 * (2 * (k * V)))) := by
    have e1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (b1.sub m1).aestronglyMeasurable (f :=
        h' - b.μ) (g := beurling h) (c := k) (.of_forall fun z => by
      simp only [Pi.sub_apply, hh', add_sub_cancel_right, norm_mul]; exact
          mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)) p (μ := volume)
    refine e1.trans ?_
    rw [ENNReal.ofReal_mul hk0, ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_mul two_pos.le]
    gcongr
    refine (hS.2 h a1).trans ?_
    gcongr
    · linarith
    · refine a3.trans ?_
      gcongr
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  have c4 : (eLpNorm (h' - b.μ) p volume).toReal ≤ k * (2 * (2 * (k * V))) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) c3
  rw [add_sub_cancel_left, c1]
  calc _ ≤ A * (k * (2 * (2 * (k * V)))) := c2.trans (mul_le_mul_of_nonneg_left c4 hA)
    _ = _ := by ring
end MLC.Dh
