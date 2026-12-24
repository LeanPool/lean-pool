/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GreenBound

/-! # The Dirichlet inverse on an interior ball -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable {r s t : ℝ} {a : F} {o : X}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]

variable {U : Set X} {v : Lp ℝ 2 μ}

omit [MetricSpace X] [BorelSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] [SigmaFinite μ]
    [CompleteSpace X] [μ.IsOpenPosMeasure] in
theorem cut_norm_bound (i : MeasurableSet U) (k : μ U < ⊤)
    (b : ∀ᵐ x ∂μ, |v x| ≤ M) :
    ‖cutL2 i v‖^2 ≤ M^2 * (μ U).toReal := by
  let : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.mpr k.ne
  have e : ‖cutL2 i v‖^2 = ∫ x in U, v x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,← integral_subtype_comap i]
    apply integral_congr_ae
    filter_upwards [cutL2_ae i v] with x hx
    simp [hx,sq]
  rw [e]
  refine (integral_mono_ae (Lp.memLp _ |>.integrable_sq.integrableOn)
    (integrable_const (M^2)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_of_ae b] with x hx
    exact sq_le_sq.mpr (hx.trans (le_abs_self _))
  rw [setIntegral_const,smul_eq_mul,Measure.real,mul_comm]

namespace Kernel

variable (K : h.Kernel p)
include K m
variable (hc : 1 ≤ c) (Dbl : VolumeBound μ R c)
    (hC : 0 ≤ C) (P : h.HasPoincare d R C)
include hc Dbl hC P
open ShortTimeKernel

theorem green_part (hr : 0 < r) (j : 3 * r ≤ R) (far : ∃ z, 2 * r ≤ dist o z)
    (hM : 0 ≤ M) (b : ∀ᵐ x ∂μ, |v x| ≤ M) :
    ∃ a : F, (∀ φ ∈ D.partSpace (ball o r), D.energy a φ = inner ℝ v (D.j φ)) ∧
      (∀ᵐ x ∂μ.restrict (ball o r), |D.j a x| ≤ greenCost hc hC * r^2 * M) ∧
      D.energy a a ≤ greenCost hc hC * r^2 * M^2 * (μ (ball o (2*r))).toReal := by
  let U := ball o r
  have l : IsOpen U := isOpen_ball
  let H := h.part_dirichlet l
  let G := K.intrinsicShort h d m
  have g : ∀ a, ‖(D.part l.measurableSet).j a‖^2 ≤
      gapCost c C * r^2 * (D.part l.measurableSet).energy a a := by
    intro a
    rw [part_norm]
    exact K.green_gap h d m hc Dbl hC P hr j far a.val (part_zero a.property)
  have f := gapCost_pos (c:=c) hC
  obtain ⟨_,⟨a,rfl,e⟩,n⟩ := H.green_inverse (by positivity) g (cutL2 l.measurableSet v)
  have p' : ∀ φ ∈ D.partSpace U, D.energy a.val φ = inner ℝ v (D.j φ) := by
    intro φ hφ
    exact (e ⟨φ,hφ⟩).trans (cutL2_inner l.measurableSet v _ (part_zero hφ))
  have z := cut_norm_bound l.measurableSet (G.measure_ball_lt_top o r) b
  have q : ‖D.j a.val‖^2 ≤ (gapCost c C * r^2 * M)^2 * (μ (ball o (2*r))).toReal := by
    rw [part_norm] at n
    refine (pow_le_pow_left₀ (norm_nonneg _) n 2).trans ?_
    rw [mul_pow,mul_pow (gapCost c C * r^2),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact z.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono
      (G.measure_ball_lt_top _ _).ne (measure_mono (ball_subset_ball (by linarith)))) (sq_nonneg _))
  have t := pow_pos hr 2
  have u := H.green_ceiling t hM (show (D.part l.measurableSet).HasOperator
      ((D.part l.measurableSet).j a) (cutL2 l.measurableSet v) from ⟨a,rfl,e⟩) (by
    filter_upwards [cutL2_ae l.measurableSet v,(ae_restrict_iff_subtype l.measurableSet).mp
      (ae_restrict_of_ae b)] with x hx hy
    rwa [hx])
  change ∀ᵐ x ∂subMeasure μ U, |cutL2 l.measurableSet (D.j a.val) x| ≤
    |h.partHeat l (r^2) (cutL2 l.measurableSet (D.j a.val)) x| + r^2*M at u
  rw [← h.cut_killed l t] at u
  have w : ∀ᵐ x ∂μ.restrict U, |D.j a.val x| ≤ greenCost hc hC * r^2 * M := by
    apply (ae_restrict_iff_subtype l.measurableSet).mpr
    filter_upwards [u,cutL2_ae l.measurableSet (D.j a.val),
      cutL2_ae l.measurableSet (h.killed l (r^2) (D.j a.val)),
      (ae_restrict_iff_subtype l.measurableSet).mp
        (ae_restrict_of_ae (K.killed_eval h l t (D.j a.val)))] with x hx he hf hi
    rw [he,hf] at hx
    exact hx.trans ((add_le_add_left hi _).trans
      (K.green_bound h d m hc Dbl hC P hr (by linarith) x.property hM q))
  refine ⟨a.val,p',w,?_⟩
  rw [p' _ a.property,L2.inner_def]
  have z' : ∀ᵐ x ∂μ, x ∉ U → inner ℝ (v x) (D.j a.val x) = 0 := by
    filter_upwards [part_zero a.property] with x hx hi
    rw [hx hi,inner_zero_right]
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero z']
  let : IsFiniteMeasure (μ.restrict U) :=
    isFiniteMeasure_restrict.mpr (G.measure_ball_lt_top o r).ne
  refine (integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) v (D.j a.val)).integrableOn
    (integrable_const (greenCost hc hC * r^2 * M * M)) ?_).trans ?_
  · filter_upwards [w,ae_restrict_of_ae b] with x hx hy
    rw [Real.inner_apply]
    apply (le_abs_self _).trans
    rw [abs_mul,mul_comm |v x|]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  rw [setIntegral_const,smul_eq_mul,Measure.real,mul_comm, mul_assoc (greenCost hc hC * r^2),← sq]
  have := greenCost_pos hc hC
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (G.measure_ball_lt_top _ _).ne
    (measure_mono (ball_subset_ball (by linarith)))) (by positivity)

end Kernel
end
end LiYau.FormData.IsDirichlet
