/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.CellSmoothLimit
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # An explicit smooth positive periodic speed-cell family -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology ContDiff

namespace C201.AppendixB.SmoothCell

private def wrap (L t : ℝ) : ℝ :=
  L * Int.fract (t / L)

private theorem wrap_formula {L : ℝ} (hL : 0 < L) (t : ℝ) :
    wrap L t = t - (⌊t / L⌋ : ℤ) * L := by
  unfold wrap Int.fract
  field_simp

private theorem wrap_mem {L : ℝ} (hL : 0 < L) (t : ℝ) : wrap L t ∈ Ico 0 L :=
  ⟨mul_nonneg hL.le (Int.fract_nonneg _), by
    simpa only [wrap, mul_one] using mul_lt_mul_of_pos_left (Int.fract_lt_one (t / L)) hL⟩

private theorem wrap_of_mem {L t : ℝ} (hL : 0 < L) (ht : t ∈ Ico 0 L) : wrap L t = t := by
  rw [wrap_formula hL,
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg ht.1 hL.le, (div_lt_one hL).mpr ht.2⟩]
  simp

private theorem wrap_of_neg {L t : ℝ} (hL : 0 < L) (ht : t ∈ Ico (-L) 0) : wrap L t = t + L := by
  have hf : ⌊t / L⌋ = -1 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor
    · exact (le_div_iff₀ hL).mpr (by simpa using ht.1)
    · simpa using div_neg_of_neg_of_pos ht.2 hL
  rw [wrap_formula hL, hf]
  push_cast
  ring

private theorem periodic_wrap {L : ℝ} (hL : 0 < L) : Periodic (wrap L) L := by
  intro t
  unfold wrap
  rw [add_div, div_self hL.ne', ← Int.cast_one, Int.fract_add_intCast]

/-- A smooth function constant near both sides of a period cut gives a smooth
periodic function by taking the usual representative in [0,L). -/
private theorem smooth_wrap {L w c : ℝ} {f : ℝ → ℝ} (hL : 0 < L) (hw : 0 < w) (hwL : w < L)
    (hf : ContDiff ℝ ∞ f) (hleft : ∀ t ∈ Icc 0 w, f t = c)
    (hright : ∀ t ∈ Icc (L - w) L, f t = c) : ContDiff ℝ ∞ (f ∘ wrap L) := by
  let ρ := f ∘ wrap L
  have hp : Periodic ρ L := fun t ↦ congrArg f (periodic_wrap hL t)
  have hzero : ContDiffAt ℝ ∞ ρ 0 := by
    apply (contDiffAt_const (c := c)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hw) hw] with t ht
    change f (wrap L t) = c
    by_cases ht0 : 0 ≤ t
    · rw [wrap_of_mem hL ⟨ht0, ht.2.trans hwL⟩]
      exact hleft t ⟨ht0, ht.2.le⟩
    · have ht' : t ∈ Ico (-L) 0 := ⟨by linarith [ht.1], lt_of_not_ge ht0⟩
      rw [wrap_of_neg hL ht']
      exact hright _ ⟨by linarith [ht.1], by linarith [ht'.2]⟩
  have hIco (t : ℝ) (ht : t ∈ Ico 0 L) : ContDiffAt ℝ ∞ ρ t := by
    rcases ht.1.eq_or_lt with he | hp0
    · rwa [← he]
    · apply hf.contDiffAt.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hp0 ht.2] with q hq
      exact congrArg f (wrap_of_mem hL ⟨hq.1.le, hq.2⟩)
  apply contDiff_iff_contDiffAt.mpr
  intro t
  let a : ℝ := (⌊t / L⌋ : ℤ) * L
  have ht : t - a ∈ Ico 0 L := by simpa only [wrap_formula hL t] using wrap_mem hL t
  have hshift : ContDiffAt ℝ ∞ (fun s : ℝ ↦ ρ (s - a)) t := by
    have hc : ContDiffAt ℝ ∞ (fun s : ℝ ↦ s - a) t := by fun_prop
    exact (hIco (t - a) ht).comp (g := ρ) (f := fun s : ℝ ↦ s - a) t hc
  exact
    hshift.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (hp.sub_int_mul_eq (x := s) (⌊t / L⌋ : ℤ)).symm)

theorem exists_smooth_positive_cell_family {L : ℝ} (hL : 0 < L) :
    ∃ δ r : ℕ → ℝ,
      ∃ ρ : ℕ → ℝ → ℝ,
        (∀ k, δ k ∈ Icc 0 L) ∧
          Tendsto δ atTop (𝓝 0) ∧
            Tendsto r atTop (𝓝 0) ∧
              (∀ k, ContDiff ℝ ∞ (ρ k) ∧ Periodic (ρ k) L ∧ ∀ t, 0 < ρ k t) ∧
                (∀ k t, t ∈ Icc (δ k) L → ρ k t = r k) ∧ (∀ k, (∫ t in 0..L, ρ k t) = L) := by
  let a := fun k : ℕ ↦ 1 / ((k : ℝ) + 1)
  let δ := fun k ↦ (L / 2) * a k
  let r := fun k ↦ (1 / 2 : ℝ) * a k
  have ha0 : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hap (k : ℕ) : 0 < a k := by dsimp [a]; positivity
  have hale (k : ℕ) : a k ≤ 1 := by
    dsimp [a]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hdp (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have hdlt (k : ℕ) : δ k < L := by
    calc
      δ k ≤ L / 2 * 1 := mul_le_mul_of_nonneg_left (hale k) (by positivity)
      _ < L := by linarith
  have hrp (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hrlt (k : ℕ) : r k < 1 := by
    calc
      r k ≤ (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left (hale k) (by norm_num)
      _ < 1 := by norm_num
  let bump (k : ℕ) : ContDiffBump (δ k / 2) :=
    ⟨δ k / 8, δ k / 4, by have := hdp k; positivity, by linarith [hdp k]⟩
  let ψ := fun k ↦ (bump k).normed volume
  let h := fun k t ↦ r k + (L * (1 - r k)) * ψ k t
  let ρ := fun k t ↦ h k (wrap L t)
  have hψzero (k : ℕ) (t : ℝ) (hn : ¬t ∈ Ioo (δ k / 4) (3 * δ k / 4)) : ψ k t = 0 := by
    by_contra hv
    have hs : t ∈ support (ψ k) := hv
    rw [show support (ψ k) = Metric.ball (δ k / 2) (δ k / 4) from
        (bump k).support_normed_eq] at hs
    simp only [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    exact hn ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hconst (k : ℕ) (t : ℝ) (hn : ¬t ∈ Ioo (δ k / 4) (3 * δ k / 4)) : h k t = r k := by
    simp [h, hψzero k t hn]
  have hleft (k : ℕ) (t : ℝ) (ht : t ∈ Icc 0 (δ k / 4)) : h k t = r k :=
    hconst k t (fun hn ↦ hn.1.not_ge ht.2)
  have hright (k : ℕ) (t : ℝ) (ht : t ∈ Icc (L - δ k / 4) L) : h k t = r k :=
    hconst k t (fun hn ↦ by linarith [hdlt k, hn.2, ht.1])
  have hwrap (k : ℕ) (t : ℝ) (ht : t ∈ Icc 0 L) : ρ k t = h k t := by
    rcases ht.2.eq_or_lt with he | hlt
    · subst t
      have hwe : wrap L L = 0 := by
        rw [wrap_formula hL, div_self hL.ne', Int.floor_one]
        simp
      dsimp only [ρ]
      rw [hwe, hleft k 0 ⟨le_rfl, by have := hdp k; positivity⟩,
        hright k L ⟨by linarith [hdp k], le_rfl⟩]
    · change h k (wrap L t) = h k t
      rw [wrap_of_mem hL ⟨ht.1, hlt⟩]
  refine ⟨δ, r, ρ, fun k ↦ ⟨(hdp k).le, (hdlt k).le⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [δ, mul_zero] using (tendsto_const_nhds (x := L / 2)).mul ha0
  · simpa only [r, mul_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul ha0
  · intro k
    refine
      ⟨smooth_wrap hL (by linarith [hdp k]) (by linarith [hdlt k])
          (contDiff_const.add (contDiff_const.mul (bump k).contDiff_normed)) (hleft k)
          (hright k),
        fun t ↦ congrArg (h k) (periodic_wrap hL t), fun t ↦ ?_⟩
    exact
      add_pos_of_pos_of_nonneg (hrp k)
        (mul_nonneg (mul_nonneg hL.le (sub_nonneg.mpr (hrlt k).le))
          ((bump k).nonneg_normed (wrap L t)))
  · intro k t ht
    rw [hwrap k t ⟨(hdp k).le.trans ht.1, ht.2⟩]
    exact hconst k t (fun hn ↦ by linarith [hdp k, ht.1, hn.2])
  · intro k
    have hs : support (ψ k) ⊆ Ioc 0 L := by
      intro t ht
      by_contra hbad
      apply ht
      apply hψzero
      intro hin
      refine hbad ⟨by linarith [hdp k, hin.1], by linarith [hdlt k, hdp k, hin.2]⟩
    have hmass : ∫ t in 0..L, ψ k t = 1 := by
      rw [intervalIntegral.integral_eq_integral_of_support_subset hs]
      exact (bump k).integral_normed
    rw [intervalIntegral.integral_congr
        (fun t ht ↦ hwrap k t (by simpa only [uIcc_of_le hL.le] using ht))]
    change (∫ t in 0..L, r k + (L * (1 - r k)) * ψ k t) = L
    have ha : IntervalIntegrable (fun _ : ℝ ↦ r k) volume 0 L :=
      continuous_const.intervalIntegrable _ _
    have hb : IntervalIntegrable (fun t : ℝ ↦ (L * (1 - r k)) * ψ k t) volume 0 L :=
      (continuous_const.mul (bump k).continuous_normed).intervalIntegrable _ _
    rw [intervalIntegral.integral_add ha hb,
      intervalIntegral.integral_const_mul (L * (1 - r k)) (ψ k), hmass]
    simp
    ring

end C201.AppendixB.SmoothCell
