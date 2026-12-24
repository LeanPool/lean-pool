/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.Inversion
public import LeanPool.LiYau.Nash.GradientL1

/-! # Weak Bakry–Émery on a unimodular group from local doubling alone -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [Group X]
  [IsTopologicalGroup X] [SecondCountableTopology X] [BorelSpace X]
  {μ : Measure X} [μ.IsMulLeftInvariant]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ}
  {t r s c R M N : ℝ} {a b : F} {f g : X → ℝ}

variable [LocallyCompactSpace X] [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
namespace Kernel
variable (K : h.Kernel p) (L : LeftKernel p)
include K L
variable [μ.IsMulRightInvariant] {w : Lp ℝ 2 μ} {U : Set X}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
include m
variable [IsIsometricSMul X X] (hc : 1 ≤ c) (Dbl : VolumeBound μ R c)
include hc Dbl

theorem group_wbe (hR : 0 < R) : h.HasWBE d p R (gradL1Cost hc) := by
  let : ProperSpace X := h.intrinsic_proper d m
  let : μ.IsInvInvariant := group_inversion μ 1 one_pos (h.intrinsic_ball_finite d m 1 1)
  intro t ht j f i M b k
  have hM := (abs_nonneg _).trans (b 1)
  let a := K.formRow 0 t 1
  have l : D.HasOperator (D.j a) (-K.rowD 1 t 1) := by
    unfold a
    rw [K.j_formRow 0 ht]
    exact K.rowD_operator 0 ht 1
  have v (x : X) : |p t 1 x| ≤ ‖K.row (t/2) 1‖ * ‖K.row (t/2) 1‖ := by
    have e := K.row_inner (half_pos ht) (half_pos ht) 1 x
    rw [add_halves] at e
    rw [← e]
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [K.row_norm_one L (half_pos ht) x])
  have u : Continuous (p t 1) := (K.spatial _ ht).comp (continuous_const.prodMk continuous_id)
  let g := fun z => f z⁻¹
  let S := (Inv.inv ⁻¹' tsupport f) ∪ closedBall (1:X) 1
  have s : IsCompact S := by
    have E : Inv.inv ⁻¹' tsupport f = Inv.inv '' tsupport f := by ext x; simp
    unfold S
    rw [E]
    exact (IsCompact.image k continuous_inv).union (isCompact_closedBall _ _)
  have z : μ S ≠ 0 := (lt_of_lt_of_le (measure_closedBall_pos μ (1:X) one_pos)
    (measure_mono (subset_union_right (s:=Inv.inv ⁻¹' tsupport f)))).ne'
  obtain ⟨y,e,r⟩ := K.convolution_gradient d L l (K.row_rep h ht 1) v u.measurable
    (K.translate_row_continuous L ht) (g:=g) (by unfold g;fun_prop) (fun _ => b _)
    z s.measure_lt_top
  have q : ⇑(D.j y) =ᵐ[μ] fun x => ∫ y, p t x y * f y ∂μ := by
    refine e.trans (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s:=S) (fun z hz => by
      have a : z⁻¹ ∉ tsupport f := fun h => hz (Or.inl h)
      simp [g,image_eq_zero_of_notMem_tsupport a]),
      ← integral_inv_eq_self (fun z => p t x z * f z) μ]
    apply integral_congr_ae
    filter_upwards with z
    have w := L t ht z z⁻¹ x
    rw [mul_inv_cancel,K.symm _ ht z⁻¹ x] at w
    rw [w,mul_comm]
  have c' := K.nash_gradient_L1 h d m hc Dbl (K.group_nash d L m hc Dbl)
    (sqrt_pos.mpr ht) ((sqrt_le_sqrt j).trans_eq (sqrt_sq hR.le)) 1
  rw [sq_sqrt ht.le] at c'
  filter_upwards [r,h.localGamma_global d q] with x hx hy
  rw [hy]
  refine hx.trans ?_
  let G := fun y => √(h.localGamma d (p t 1) y)
  have I : Integrable (fun z => G (z*x)) μ := c'.1.comp_mul_right x
  have D' : ∀ z, |g z| * G (z*x) ≤ G (z*x)*M := fun z =>
    (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left (b _) (sqrt_nonneg _))
  have F' : Integrable (fun z => |g z| * G (z*x)) μ := by
    refine (I.mul_const M).mono' ?_ ?_
    · have := h.localGamma_measurable d (p t 1)
      unfold g G
      exact Measurable.aestronglyMeasurable (by fun_prop)
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (sqrt_nonneg _))]
    exact D' z
  refine (setIntegral_le_integral F' (Eventually.of_forall fun _ =>
    mul_nonneg (abs_nonneg _) (sqrt_nonneg _))).trans
      ((integral_mono F' (I.mul_const M) D').trans ?_)
  rw [integral_mul_const,integral_mul_right_eq_self G x]
  exact mul_le_mul_of_nonneg_right c'.2 hM

end Kernel
end
end LiYau.FormData.IsDirichlet
