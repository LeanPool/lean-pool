/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module


public import LeanPool.SolaUnique.Paper.Existence.Lift.Step4
public import LeanPool.SolaUnique.Library.DMOP.Products.Bands
public import LeanPool.SolaUnique.Library.DMOP.Products.Compact
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
public import LeanPool.SolaUnique.Library.Common.Sobolev.EnergyNorms
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation

/-! # prop:lift#step5

The signed ramp is `σ * df3Ramp σ N`. Its weak gradient is supported on the open
band. The graph estimate is also recorded for energy functions, to use with the
lift and the fixed-height approximants.
-/

public section

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction ContDiff

namespace PLaplace.Paper.prop_lift

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
  {p : ℝ} [Fact (1 ≤ p)]

variable {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
  {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))}
  {u ut : (Fin n → ℝ) → ℝ} {D : (Fin n → ℝ) → (Fin n → ℝ)}
  {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
  {ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ}
  {μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
  {μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
  {σ N : ℝ}

private theorem ramp_formula (σ : ℝ) (hN : 0 < N) (s : ℝ) :
    DMOP.df3Ramp σ N s = max 0 (min 1 ((σ * s - N) / N)) := by
  rcases le_or_gt (σ * s) N with h | h
  · rw [DMOP.DF3_ramp_eq_zero hN h, max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hN.le))]
  rcases le_or_gt (2 * N) (σ * s) with h' | h'
  · rw [DMOP.DF3_ramp_eq_one hN h', min_eq_left ((le_div_iff₀ hN).mpr (by linarith)),
      max_eq_right zero_le_one]
  rw [DMOP.DF3_ramp_eq_mid hN h.le h'.le, min_eq_right ((div_le_iff₀ hN).mpr (by linarith)),
    max_eq_right (div_nonneg (sub_nonneg.mpr h.le) hN.le)]

private theorem ramp_lip (σ : ℝ) (hN : 0 < N) :
    ∃ K : NNReal, LipschitzWith K (fun t => σ * DMOP.df3Ramp σ N t) := by
  have ha : LipschitzWith ‖σ / N‖₊ (fun t : ℝ => (σ * t - N) / N) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq, coe_nnNorm, Real.norm_eq_abs, ← abs_mul]
    exact le_of_eq (congrArg abs (by ring))
  have hb : LipschitzWith ‖σ‖₊ (fun t : ℝ => σ * t) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq, coe_nnNorm, Real.norm_eq_abs, ← abs_mul, mul_sub]
  simp_rw [ramp_formula σ hN]
  exact ⟨_, hb.comp ((ha.const_min 1).const_max 0)⟩

private theorem abs_ramp (hσ : σ = 1 ∨ σ = -1) (N t : ℝ) :
    |σ * DMOP.df3Ramp σ N t| ≤ 1 := by
  rw [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul]
  exact DMOP.DF3_abs_ramp_le _ _ _

private theorem ramp_deriv (hσ : σ = 1 ∨ σ = -1) (hN : 0 < N) (t : ℝ) :
    deriv (fun s => σ * DMOP.df3Ramp σ N s) t =
      if N < σ * t ∧ σ * t < 2 * N then N⁻¹ else 0 := by
  split_ifs with h
  · have he : (fun s => σ * DMOP.df3Ramp σ N s) =ᶠ[𝓝 t]
        (fun s => (s - σ * N) / N) := by
      filter_upwards [(continuous_const.mul continuous_id).continuousAt
        (Ioo_mem_nhds h.1 h.2)] with s hs
      rw [DMOP.DF3_ramp_eq_mid (σ := σ) (s := s) hN hs.1.le hs.2.le]
      rcases hσ with rfl | rfl <;> ring
    rw [he.deriv_eq, ((hasDerivAt_id' t).sub_const (σ * N) |>.div_const N).deriv, one_div]
  have h0 (s : ℝ) : 0 ≤ DMOP.df3Ramp σ N s := by
    rw [ramp_formula σ hN]; exact le_max_left _ _
  have h1 (s : ℝ) : DMOP.df3Ramp σ N s ≤ 1 := (le_abs_self _).trans (DMOP.DF3_abs_ramp_le _ _ _)
  rcases le_or_gt (σ * t) N with ht | ht
  · have he := DMOP.DF3_ramp_eq_zero hN ht
    rcases hσ with rfl | rfl
    · refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => ?_)
      simpa only [one_mul, he] using h0 s
    · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s => ?_)
      simpa only [neg_one_mul, he, neg_le_neg_iff] using h0 s
  · have he := DMOP.DF3_ramp_eq_one hN (not_lt.mp fun hh => h ⟨ht, hh⟩)
    rcases hσ with rfl | rfl
    · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s => ?_)
      simpa only [one_mul, he] using h1 s
    · refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => ?_)
      simpa only [neg_one_mul, he, neg_le_neg_iff] using h1 s

private theorem ramp_jet (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hσ : σ = 1 ∨ σ = -1) (hN : 0 < N)
    (z : SobolevSpace Ω p)
    (hz : z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => trunc (2 * N) (by positivity) (u x))
    (hgz : (fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      {x | |u x| < 2 * N}.indicator D) :
    ∃ w : SobolevSpace Ω p,
      (w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => σ * DMOP.df3Ramp σ N (u x)) ∧
      MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => N⁻¹ • {y | N < σ * u y ∧ σ * u y < 2 * N}.indicator D x := by
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  obtain ⟨K, hK⟩ := ramp_lip σ hN
  have hzb : MemLp ((fun t => σ * DMOP.df3Ramp σ N t) ∘ ⇑z.value) ⊤ m :=
    memLp_top_of_bound (hK.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) 1
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_ramp hσ N _)
  have hz' : MemSobolev Ω p Fact.out (⇑z.value) (fun x => WithLp.ofLp (z.grad x)) :=
    ⟨Lp.memLp _, (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp z.grad,
      z.property⟩
  obtain ⟨w, hw, hgw⟩ := DMOP.DR1_exists_of_jet
    (lipschitz_comp_jet Fact.out hz' hK (hzb.mono_exponent le_top))
  refine ⟨w, ?_, MemLp.ae_eq hw.symm hzb, ?_⟩
  · filter_upwards [hw, hz] with x hx hy
    rw [hx, Function.comp_apply, hy, trunc, DMOP.DF3_ramp_trunc hσ hN]
  filter_upwards [hgw, hz, hgz] with x hx hy hg
  rw [hx, ramp_deriv hσ hN, hy, hg]
  by_cases hu : |u x| < 2 * N
  · have hb := abs_lt.mp hu
    rw [Set.indicator_of_mem (show x ∈ {y | |u y| < 2 * N} from hu), trunc,
      min_eq_left hb.2.le, max_eq_right hb.1.le]
    simp only [Set.indicator, Set.mem_ofPred_eq, ite_smul, smul_ite, zero_smul, smul_zero]
  · have hb : ¬ (N < σ * u x ∧ σ * u x < 2 * N) := by
      intro h
      apply hu
      rw [abs_lt]
      rcases hσ with rfl | rfl <;> constructor <;> linarith
    simp only [Set.indicator, Set.mem_ofPred_eq, ite_eq_right hu, ite_eq_right hb, smul_zero]

private theorem ramp_energy (hp : 1 < p) (hσ : σ = 1 ∨ σ = -1)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ (k : ℝ) (hk : 0 < k), ∃ z : SobolevSpace Ω p,
      (z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x)) ∧
      ((fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |u x| < k}.indicator D) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), ‖z.grad x‖ ^ p ≤ C * (1 + k))
    (R : ℝ → SobolevSpace Ω p) (hR : (∀ N : ℝ, 0 < N →
      ((R N).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => σ * DMOP.df3Ramp σ N (u x)) ∧
      MemLp (R N).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      (fun x => WithLp.ofLp ((R N).grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => N⁻¹ • {y | N < σ * u y ∧ σ * u y < 2 * N}.indicator D x)) :
    (∀ N : ℝ, 0 < N →
      Integrable ({y | N < σ * u y ∧ σ * u y < 2 * N}.indicator (fun x => len (D x) ^ p))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ‖(R N).grad‖ = N⁻¹ * (∫ x in (Ω : Set (Fin n → ℝ)),
        {y | N < σ * u y ∧ σ * u y < 2 * N}.indicator (fun y => len (D y) ^ p) x) ^ (1 / p) ∧
      ‖(R N).grad‖ ≤ C ^ (1 / p) * (1 + 2 * N) ^ (1 / p) / N) := by
  intro t ht
  have hp0 : 0 < p := by linarith
  obtain ⟨z, -, hz, hzE⟩ := hbound (2 * t) (by positivity)
  let A := {x | t < σ * u x ∧ σ * u x < 2 * t}
  let f := A.indicator (fun x => len (D x) ^ p)
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  have he : f =ᵐ[m] fun x => t ^ p * ‖(R t).grad x‖ ^ p := by
    filter_upwards [(hR t ht).2.2] with x hx
    rw [← Real.mul_rpow ht.le (norm_nonneg _), ← len_eq_euclideanNorm (WithLp.ofLp ((R t).grad
        x)), hx]
    by_cases h : x ∈ A
    · rw [Set.indicator_of_mem h, len_eq_euclideanNorm,
        WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ t⁻¹),
        mul_inv_cancel_left₀ ht.ne', ← len_eq_euclideanNorm]
      exact Set.indicator_of_mem h _
    · rw [Set.indicator_of_notMem h, smul_zero, len_eq_euclideanNorm, WithLp.toLp_zero,
        norm_zero, mul_zero, Real.zero_rpow hp0.ne']
      exact Set.indicator_of_notMem h _
  have hi : Integrable f m :=
    ((DMOP.DR1_integrable_norm_rpow hp0 (R t).grad).const_mul (t ^ p)).congr he.symm
  have heq : ‖(R t).grad‖ = t⁻¹ * (∫ x, f x ∂m) ^ (1 / p) := by
    rw [integral_congr_ae he, integral_const_mul, ← DMOP.DR1_norm_rpow_eq hp0,
      ← Real.mul_rpow ht.le (norm_nonneg _), one_div, Real.rpow_rpow_inv (by positivity) hp0.ne',
      inv_mul_cancel_left₀ ht.ne']
  refine ⟨hi, heq, ?_⟩
  have hb : (∫ x, f x ∂m) ≤ C * (1 + 2 * t) := by
    refine (integral_mono_ae hi (DMOP.DR1_integrable_norm_rpow hp0 z.grad) ?_).trans hzE
    filter_upwards [hz] with x hx
    by_cases h : x ∈ A
    · have h' : x ∈ {y | |u y| < 2 * t} := by
        change t < σ * u x ∧ σ * u x < 2 * t at h
        change |u x| < 2 * t
        rw [abs_lt]
        rcases hσ with rfl | rfl <;> constructor <;> linarith
      rw [← len_eq_euclideanNorm (WithLp.ofLp (z.grad x)), hx, Set.indicator_of_mem h']
      exact (Set.indicator_of_mem h _).le
    · unfold f
      rw [Set.indicator_of_notMem h]
      positivity
  have hnn : 0 ≤ ∫ x, f x ∂m := integral_nonneg_of_ae
    (he.mono fun x hx => by rw [hx]; positivity)
  rw [heq, ← Real.mul_rpow hC.le (by positivity), div_eq_inv_mul _ t]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnn hb (by positivity)) (by positivity)

omit [Fact (1 ≤ p)] in
private theorem ramp_rate (hp : 1 < p) {C : ℝ} (hC : 0 < C) :
    Tendsto (fun t : ℝ => C ^ (1 / p) * (1 + 2 * t) ^ (1 / p) / t) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hq : 1 / p < 1 := (div_lt_one hp0).mpr hp
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hq)).const_mul (C ^ (1 / p) * 3 ^ (1 / p))
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    positivity
  filter_upwards [eventually_gt_atTop 1] with t ht
  have ht0 : 0 < t := by linarith
  rw [neg_sub, Real.rpow_sub_one ht0.ne', ← mul_div_assoc, mul_assoc,
    ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) ht0.le]
  gcongr
  linarith

private theorem ramp_small (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hp : 1 < p) (hσ : σ = 1 ∨ σ = -1)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ (k : ℝ) (hk : 0 < k), ∃ z : SobolevSpace Ω p,
      (z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x)) ∧
      ((fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |u x| < k}.indicator D) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), ‖z.grad x‖ ^ p ≤ C * (1 + k)) :
    ∃ R : ℝ → SobolevSpace Ω p, (∀ N : ℝ, 0 < N →
      ((R N).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => σ * DMOP.df3Ramp σ N (u x)) ∧
      MemLp (R N).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      (fun x => WithLp.ofLp ((R N).grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => N⁻¹ • {y | N < σ * u y ∧ σ * u y < 2 * N}.indicator D x) ∧
    (∀ N : ℝ, 0 < N →
      Integrable ({y | N < σ * u y ∧ σ * u y < 2 * N}.indicator (fun x => len (D x) ^ p))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ‖(R N).grad‖ = N⁻¹ * (∫ x in (Ω : Set (Fin n → ℝ)),
        {y | N < σ * u y ∧ σ * u y < 2 * N}.indicator (fun y => len (D y) ^ p) x) ^ (1 / p) ∧
      ‖(R N).grad‖ ≤ C ^ (1 / p) * (1 + 2 * N) ^ (1 / p) / N) ∧
    Tendsto (fun N => ‖(R N).grad‖) atTop (𝓝 0) ∧
    Tendsto (fun N => ‖(R N).value‖) atTop (𝓝 0) ∧ Tendsto R atTop (𝓝 0) := by
  have hex (t : ℝ) (ht : 0 < t) :
    ∃ w : SobolevSpace Ω p,
      (w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => σ * DMOP.df3Ramp σ t (u x)) ∧
      MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => t⁻¹ • {y | t < σ * u y ∧ σ * u y < 2 * t}.indicator D x := by
    obtain ⟨z, hz, hgz, -⟩ := hbound (2 * t) (by positivity)
    exact ramp_jet hΩb hσ ht z hz hgz
  choose! R hR using hex
  have hE := ramp_energy hp hσ hC hbound R hR
  have hg : Tendsto (fun t => ‖(R t).grad‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ramp_rate hp hC)
      (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_gt_atTop 0).mono fun t ht => (hE t ht).2.2)
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  have hp0 : 0 < p := by linarith
  let f := fun t x => ‖σ * DMOP.df3Ramp σ t (u x)‖ ^ p
  have he (t : ℝ) (ht : 0 < t) :
      (fun x => ‖(R t).value x‖ ^ p) =ᵐ[m] f t :=
    (hR t ht).1.mono fun x hx => by simp only [hx, f]
  have hv : Tendsto (fun t => ∫ x, f t x ∂m) atTop (𝓝 (∫ _ : (Fin n → ℝ), (0 : ℝ) ∂m)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      ((eventually_gt_atTop 0).mono fun t ht =>
        ((DMOP.DR1_integrable_norm_rpow hp0 (R t).value).congr (he t ht)).aestronglyMeasurable)
      (Eventually.of_forall fun t => Eventually.of_forall fun x => ?_) (integrable_const 1)
      (Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_)
    · unfold f
      rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
      exact Real.rpow_le_one (abs_nonneg _) (abs_ramp hσ t _) hp0.le
    filter_upwards [eventually_gt_atTop |u x|] with t ht
    unfold f
    rw [DMOP.DF3_ramp_eq_zero_of_abs hσ ((abs_nonneg _).trans_lt ht) ht.le, mul_zero,
      norm_zero, Real.zero_rpow hp0.ne']
  rw [integral_zero] at hv
  have hv' := hv.rpow_const (p := p⁻¹) (Or.inr (by positivity))
  rw [Real.zero_rpow (by positivity : p⁻¹ ≠ 0)] at hv'
  have hl : Tendsto (fun t => ‖(R t).value‖) atTop (𝓝 0) := by
    refine hv'.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [← integral_congr_ae (he t ht), ← DMOP.DR1_norm_rpow_eq hp0,
      Real.rpow_rpow_inv (norm_nonneg _) hp0.ne']
  refine ⟨R, hR, hE, hg, hl, squeeze_zero_norm (fun t => sobolev_norm_le_add (R t)) ?_⟩
  simpa only [add_zero] using hl.add hg

private theorem compact_value (hp : 1 < p)
    (htr : ∀ (k : ℝ) (hk : 0 < k), ∃ z : SobolevSpace Ω p,
      (z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x)) ∧
      (fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |u x| < k}.indicator D)
    (hut : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p .dirichlet Ω hΩb hΩL w (fun x => trunc k hk (ut x)))
    (htail : ∀ (w : ↥(Problem.dirichlet.testSubmodule Ω p)),
      MemLp (w : SobolevSpace Ω p).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ∀ (k r : ℝ) (hr1 : 1 ≤ r) (wp wm : (Fin n → ℝ) → ℝ), 0 < k → (n : ℝ) < r →
      (∃ Gp, MemSobolev Ω r hr1 wp Gp) → (∃ Gm, MemSobolev Ω r hr1 wm Gm) →
      MemLp wp ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      MemLp wm ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ContinuousOn wp (Ω : Set (Fin n → ℝ)) → ContinuousOn wm (Ω : Set (Fin n → ℝ)) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), k < u x → (w : SobolevSpace Ω p).value x =
          wp x) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), u x < -k → (w : SobolevSpace Ω p).value x =
          wm x) →
      ∀ wt : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) wt →
      wt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (w : SobolevSpace Ω p).value →
      Integrable (fun x => dot (a x (D x)) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      μd.Integrable (fun x => wt (x : Fin n → ℝ)) ∧
      Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => wp x)
        (μp : Measure ↥(Problem.dirichlet.carrier Ω)) ∧
      Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => wm x)
        (μm : Measure ↥(Problem.dirichlet.carrier Ω)) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (D x)) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)) =
        (∫ᵛ x, wt (x : Fin n → ℝ) ∂<•μd) + ℒ w +
          (∫ x, wp (x : Fin n → ℝ) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω))) -
          ∫ x, wm (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω))) :
    (∀ f : ℝ → ℝ, (∃ K, LipschitzWith K f) → HasCompactSupport f →
      ∀ η : SobolevSpace Ω p, MemLp η.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ∀ v : ↥(Problem.dirichlet.testSubmodule Ω p),
        (v : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x => f (u x) * η.value x) →
      ∀ ηt : (Fin n → ℝ) → ℝ, IsQuasiRepOn p .dirichlet Ω hΩb hΩL η ηt →
        Integrable (fun x => dot (a x (D x)) (WithLp.ofLp ((v : SobolevSpace Ω p).grad x)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        μd.Integrable (fun x => f (ut (x : Fin n → ℝ)) * ηt (x : Fin n → ℝ)) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (a x (D x)) (WithLp.ofLp ((v : SobolevSpace Ω p).grad x)) =
          (∫ᵛ x, f (ut (x : Fin n → ℝ)) * ηt (x : Fin n → ℝ) ∂<•μd) + ℒ v) := by
  rintro f ⟨K, hK⟩ hc η hη w hw ηt hηt
  obtain ⟨B, hB⟩ := hc.isBounded.subset_ball (0 : ℝ)
  let k := max 1 B
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hs : tsupport f ⊆ Set.Ioo (-k) k := by
    intro t ht
    have h := Metric.mem_ball.mp (hB ht)
    rw [dist_zero_right, Real.norm_eq_abs] at h
    exact abs_lt.mp (h.trans_le (le_max_right _ _))
  obtain ⟨z, hz, -⟩ := htr k hk
  have hzt := hut k hk z hz
  obtain ⟨C, hC⟩ := hK.continuous.bounded_above_of_compact_support hc
  have hb : MemLp (w : SobolevSpace Ω p).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    refine memLp_top_of_bound (Lp.aestronglyMeasurable _)
      (C * lpNorm η.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))) ?_
    filter_upwards [hw, ae_le_lpNorm_exponent_top hη] with x hx hy
    rw [hx, norm_mul]
    exact mul_le_mul (hC _) hy (norm_nonneg _) ((norm_nonneg _).trans (hC 0))
  have hq := DMOP.DR1_qc_comp₂ hp (F := fun a b => a * b) continuous_mul
    (DMOP.DR1_qc_comp hK.continuous hzt.1) hηt.1
  simp only [DMOP.DF2_comp_trunc hk hs] at hq
  obtain ⟨hi, hd, -, -, he⟩ := htail w hb k (n + 1) (by simp) 0 0 hk (by simp)
    ⟨0, DMOP.DF2_memSobolev_zero Ω _⟩ ⟨0, DMOP.DF2_memSobolev_zero Ω _⟩ MemLp.zero MemLp.zero
    continuous_zero.continuousOn continuous_zero.continuousOn
    (by
      filter_upwards [hw] with x hx hux
      rw [hx, DMOP.DF2_eq_zero_of_notMem hs (fun h => (not_lt.mpr hux.le) h.2), zero_mul,
        Pi.zero_apply])
    (by
      filter_upwards [hw] with x hx hux
      rw [hx, DMOP.DF2_eq_zero_of_notMem hs (fun h => (not_lt.mpr hux.le) h.1), zero_mul,
        Pi.zero_apply])
    _ hq (by
      filter_upwards [hw, hzt.2.1.trans hz, hηt.2.1] with x hx hy h
      rw [hx, h, ← DMOP.DF2_comp_trunc hk hs (ut x), hy, DMOP.DF2_comp_trunc hk hs])
  exact ⟨hi, hd, by simpa only [Pi.zero_apply, integral_zero, add_zero, sub_zero] using he⟩

omit [Fact (1 ≤ p)] in
private theorem band_integrable
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hp : 2 < p) (hpn : p < n) {ν Λ : ℝ} {hν : 0 < ν} {hνΛ : ν < Λ}
    (ha : IsCaratheodory Ω a) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (hσ : σ = 1 ∨ σ = -1)
    (htr : ∀ (k : ℝ) (hk : 0 < k), ∃ z : SobolevSpace Ω p,
      (z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x)) ∧
      (fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |u x| < k}.indicator D)
    (R : ℝ → SobolevSpace Ω p) (hR : (∀ N : ℝ, 0 < N →
      ((R N).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => σ * DMOP.df3Ramp σ N (u x)) ∧
      MemLp (R N).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      (fun x => WithLp.ofLp ((R N).grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => N⁻¹ • {y | N < σ * u y ∧ σ * u y < 2 * N}.indicator D x)) :
    let B := fun N : ℝ => {y | N < σ * u y ∧ σ * u y < 2 * N}.indicator
      (fun y => dot (a y (D y)) (D y))
    ∀ N : ℝ, 0 < N → Integrable (B N) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  intro B t ht
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  have hp1 := one_lt_two.trans hp
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    (Real.HolderConjugate.conjExponent hp1).symm.ennrealOfReal
  obtain ⟨z, -, hz⟩ := htr (2 * t) (by positivity)
  have hgrow : ∀ᵐ x ∂m, ∀ y, len (a x y) ≤ Λ * (1 + len y ^ (p - 1)) :=
    hg.mono fun _ hx y => (hx y y y).1
  have hB := memLp_flux hp1 ha.1 ha.2 (memLp_const (μ := m) (1 : ℝ)) hgrow (Lp.memLp z.grad)
  let e := (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
  have hi := integrable_dot (e.comp_memLp' hB) (e.comp_memLp (R t).grad)
  refine (hi.const_mul t).congr ?_
  filter_upwards [hz, (hR t ht).2.2] with x hx hy
  change t * dot (a x (WithLp.ofLp (z.grad x))) (WithLp.ofLp ((R t).grad x)) = B t x
  rw [hy, DMOP.DF3_dot_smul, mul_inv_cancel_left₀ ht.ne']
  unfold B
  by_cases h : x ∈ {y | t < σ * u y ∧ σ * u y < 2 * t}
  · have h' : x ∈ {y | |u y| < 2 * t} := by
      change t < σ * u x ∧ σ * u x < 2 * t at h
      change |u x| < 2 * t
      rw [abs_lt]
      rcases hσ with rfl | rfl <;> constructor <;> linarith
    rw [Set.indicator_of_mem h, Set.indicator_of_mem h, hx, Set.indicator_of_mem h']
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    simp [dot]

private theorem smooth_partner {η : (Fin n → ℝ) → ℝ}
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (c : ℝ) :
    (∃ G, MemSobolev Ω ((n : ℝ) + 1) (by simp) (fun x => c * η x) G) ∧
    MemLp (fun x => c * η x) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
    ContinuousOn (fun x => c * η x) (Ω : Set (Fin n → ℝ)) := by
  let f := fun x => c * η x
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul hη
  have hcf : HasCompactSupport f := hc.mul_left
  refine ⟨⟨fun x => WithLp.ofLp (smoothGradient f x),
    (hf.continuous.memLp_of_hasCompactSupport (μ := volume) hcf).restrict _,
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp'
      (((continuous_smoothGradient hf).memLp_of_hasCompactSupport (μ := volume)
        (hasCompactSupport_smoothGradient hcf)).restrict _),
    hasWeakGradient_smooth_compactSupport hf hcf⟩,
    (hf.continuous.memLp_of_hasCompactSupport (μ := volume) hcf).restrict _,
    hf.continuous.continuousOn⟩

private theorem product_limit (hσ : σ = 1 ∨ σ = -1)
    {f : (Fin n → ℝ) → ℝ}
    (hi : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hu : AEMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    (∀ N : ℝ, Integrable (fun x => σ * DMOP.df3Ramp σ N (u x) * f x)
      (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
    Tendsto (fun N => ∫ x in (Ω : Set (Fin n → ℝ)), σ * DMOP.df3Ramp σ N (u x) * f x)
      atTop (𝓝 0) := by
  have hm (t : ℝ) := (aestronglyMeasurable_const (b := σ) |>.mul
    ((DMOP.DF3_continuous_ramp σ t).comp_aestronglyMeasurable hu.aestronglyMeasurable)).mul
      hi.aestronglyMeasurable
  have hb (t : ℝ) (x : Fin n → ℝ) : ‖σ * DMOP.df3Ramp σ t (u x) * f x‖ ≤ ‖f x‖ := by
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_ramp hσ _ _)
  refine ⟨fun t => hi.norm.mono' (hm t) (Eventually.of_forall (hb t)), ?_⟩
  have h := tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℝ))
    (F := fun t x => σ * DMOP.df3Ramp σ t (u x) * f x)
    (fun x => ‖f x‖) (Eventually.of_forall hm)
    (Eventually.of_forall fun t => Eventually.of_forall (hb t)) hi.norm (f := fun _ => 0)
        (Eventually.of_forall fun x => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop |u x|] with t ht
      rw [DMOP.DF3_ramp_eq_zero_of_abs hσ ((abs_nonneg _).trans_lt ht) ht.le, mul_zero, zero_mul])
  rwa [integral_zero] at h

private theorem diffuse_ramp (hσ : σ = 1 ∨ σ = -1)
    {η : (Fin n → ℝ) → ℝ} {C : ℝ} (hC : ∀ x, ‖η x‖ ≤ C)
    (hi : ∀ t : ℝ, 0 < t → μd.Integrable
      (fun x => σ * DMOP.df3Ramp σ t (ut (x : Fin n → ℝ)) * η x)) :
    Tendsto (fun t => ∫ᵛ x, σ * DMOP.df3Ramp σ t (ut (x : Fin n → ℝ)) * η x ∂<•μd)
      atTop (𝓝 0) := by
  have : IsFiniteMeasure μd.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have h := VectorMeasure.tendsto_integral_filter_of_norm_le_const
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip)
    (μ := μd) (f := fun _ => 0) (l := (atTop : Filter ℝ))
    ((eventually_gt_atTop 0).mono fun t ht => (hi t ht).aestronglyMeasurable)
    ⟨C, Eventually.of_forall fun t => Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (abs_ramp hσ t _)).trans (hC _)⟩
    (Eventually.of_forall fun x => tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop |ut x|] with t ht
      rw [DMOP.DF3_ramp_eq_zero_of_abs hσ ((abs_nonneg _).trans_lt ht) ht.le, mul_zero, zero_mul]))
  rwa [VectorMeasure.integral_zero] at h

private theorem smooth_test (hp : 1 < p)
    (htr : ∀ (k : ℝ) (hk : 0 < k), ∃ z : SobolevSpace Ω p,
      (z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x)) ∧
      (fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |u x| < k}.indicator D)
    (hut : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p .dirichlet Ω hΩb hΩL w (fun x => trunc k hk (ut x)))
    (hσ : σ = 1 ∨ σ = -1)
    (htail : ∀ (w : ↥(Problem.dirichlet.testSubmodule Ω p)),
      MemLp (w : SobolevSpace Ω p).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ∀ (k r : ℝ) (hr1 : 1 ≤ r) (wp wm : (Fin n → ℝ) → ℝ), 0 < k → (n : ℝ) < r →
      (∃ Gp, MemSobolev Ω r hr1 wp Gp) → (∃ Gm, MemSobolev Ω r hr1 wm Gm) →
      MemLp wp ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      MemLp wm ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ContinuousOn wp (Ω : Set (Fin n → ℝ)) → ContinuousOn wm (Ω : Set (Fin n → ℝ)) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), k < u x → (w : SobolevSpace Ω p).value x =
          wp x) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), u x < -k → (w : SobolevSpace Ω p).value x =
          wm x) →
      ∀ wt : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) wt →
      wt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (w : SobolevSpace Ω p).value →
      Integrable (fun x => dot (a x (D x)) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      μd.Integrable (fun x => wt (x : Fin n → ℝ)) ∧
      Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => wp x)
        (μp : Measure ↥(Problem.dirichlet.carrier Ω)) ∧
      Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => wm x)
        (μm : Measure ↥(Problem.dirichlet.carrier Ω)) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (D x)) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)) =
        (∫ᵛ x, wt (x : Fin n → ℝ) ∂<•μd) + ℒ w +
          (∫ x, wp (x : Fin n → ℝ) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω))) -
          ∫ x, wm (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω)))
    (R : ℝ → SobolevSpace Ω p) (hR : (∀ N : ℝ, 0 < N →
      ((R N).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => σ * DMOP.df3Ramp σ N (u x)) ∧
      MemLp (R N).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      (fun x => WithLp.ofLp ((R N).grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => N⁻¹ • {y | N < σ * u y ∧ σ * u y < 2 * N}.indicator D x))
    (hlim : Tendsto R atTop (𝓝 0))
    (hu : AEMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hA : Integrable (fun x => a x (D x)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (η : (Fin n → ℝ) → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hs : tsupport η ⊆ (Ω : Set (Fin n → ℝ))) :
    let B := fun N : ℝ => {y | N < σ * u y ∧ σ * u y < 2 * N}.indicator
      (fun y => dot (a y (D y)) (D y))
    (∀ N : ℝ, 0 < N → Integrable (B N) (volume.restrict (Ω : Set (Fin n → ℝ)))) →
    let H := fun N s => σ * DMOP.df3Ramp σ N s
    let b := if σ = 1 then μp else μm
    let F := fun x => dot (a x (D x)) (WithLp.ofLp (smoothGradient η x))
    ∃ W : ℝ → ↥(Problem.dirichlet.testSubmodule Ω p),
      (∀ N : ℝ, 0 < N →
        ((W N : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          fun x => H N (u x) * η x) ∧
        Integrable (fun x => η x * B N x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        μd.Integrable (fun x => H N (ut (x : Fin n → ℝ)) * η x) ∧
        Integrable (fun x => H N (u x) * F x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        N⁻¹ * (∫ x in (Ω : Set (Fin n → ℝ)), η x * B N x) =
          (∫ x, η (x : Fin n → ℝ) ∂(b : Measure ↥(Problem.dirichlet.carrier Ω))) +
          (∫ᵛ x, H N (ut (x : Fin n → ℝ)) * η x ∂<•μd) + ℒ (W N) -
          ∫ x in (Ω : Set (Fin n → ℝ)), H N (u x) * F x) ∧
      Tendsto W atTop (𝓝 0) ∧ Tendsto (fun N => ℒ (W N)) atTop (𝓝 0) ∧
      Tendsto (fun N => ∫ᵛ x, H N (ut (x : Fin n → ℝ)) * η x ∂<•μd) atTop (𝓝 0) ∧
      Tendsto (fun N => ∫ x in (Ω : Set (Fin n → ℝ)), H N (u x) * F x) atTop (𝓝 0) := by
  intro B hB H b F
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  have hη' : MemLp η ⊤ m := (hη.continuous.memLp_of_hasCompactSupport (μ := volume) hc).restrict _
  have hG : MemLp (fun x => WithLp.ofLp (smoothGradient η x)) ⊤ m :=
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp'
      (((continuous_smoothGradient hη).memLp_of_hasCompactSupport (μ := volume)
        (hasCompactSupport_smoothGradient hc)).restrict _)
  have hiF : Integrable F m := integrable_dot (memLp_one_iff_integrable.mpr hA) hG
  obtain ⟨hi, hlimF⟩ := product_limit hσ hiF hu
  obtain ⟨M, hM, -⟩ := exists_mul_w1infty (r := p) hη' hG
    (hasWeakGradient_smooth_compactSupport hη hc)
  let W : ℝ → ↥(Problem.dirichlet.testSubmodule Ω p) := fun t =>
    ⟨M (R t), mem_zeroTraceSubspace_of_isCompact _ hc hs
      ((hM (R t)).1.mono fun x hx hx' => by
        simp only [hx, image_eq_zero_of_notMem_tsupport hx', zero_mul])⟩
  have hw : Tendsto W atTop (𝓝 0) := by
    rw [tendsto_subtype_rng]
    have h := (M.continuous.tendsto _).comp hlim
    rw [map_zero] at h
    exact h
  have hl : Tendsto (fun t => ℒ (W t)) atTop (𝓝 0) := by
    have h := (ℒ.continuous.tendsto _).comp hw
    rw [map_zero] at h
    exact h
  have hmain (t : ℝ) (ht : 0 < t) :
        ((W t : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          fun x => H t (u x) * η x) ∧
        Integrable (fun x => η x * B t x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        μd.Integrable (fun x => H t (ut (x : Fin n → ℝ)) * η x) ∧
        Integrable (fun x => H t (u x) * F x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        t⁻¹ * (∫ x in (Ω : Set (Fin n → ℝ)), η x * B t x) =
          (∫ x, η (x : Fin n → ℝ) ∂(b : Measure ↥(Problem.dirichlet.carrier Ω))) +
          (∫ᵛ x, H t (ut (x : Fin n → ℝ)) * η x ∂<•μd) + ℒ (W t) -
          ∫ x in (Ω : Set (Fin n → ℝ)), H t (u x) * F x := by
    have hv : (M (R t)).value =ᵐ[m] (fun x => H t (u x) * η x) := by
      filter_upwards [(hM (R t)).1, (hR t ht).1] with x hx hy
      rw [hx, hy, mul_comm]
    have hwb : MemLp (M (R t)).value ⊤ m :=
      MemLp.ae_eq (hM (R t)).1.symm (hη'.mul (hR t ht).2.1)
    obtain ⟨z, hz, -⟩ := htr (2 * t) (by positivity)
    have hzt := hut _ _ z hz
    obtain ⟨K, hK⟩ := ramp_lip σ ht
    have hq := DMOP.DR1_qc_comp₂ hp (F := fun a b => a * b) continuous_mul
      (DMOP.DR1_qc_comp hK.continuous hzt.1)
      (DMOP.DR1_qc_of_continuousOn hp hη.continuous.continuousOn)
    simp only [trunc, DMOP.DF3_ramp_trunc hσ ht] at hq
    obtain ⟨hs₁, hb₁, hc₁⟩ := smooth_partner (Ω := Ω) hη hc (σ * ((1 + σ) / 2))
    obtain ⟨hs₂, hb₂, hc₂⟩ := smooth_partner (Ω := Ω) hη hc (σ * ((1 - σ) / 2))
    obtain ⟨-, hd, -, -, he⟩ := htail (W t) hwb (2 * t) (n + 1) (by simp) _ _
      (by positivity) (by simp) hs₁ hs₂ hb₁ hb₂ hc₁ hc₂
      (by filter_upwards [hv] with x hx h; rw [hx]; unfold H; rw [DMOP.DF3_ramp_of_gt hσ ht h])
      (by filter_upwards [hv] with x hx h; rw [hx]; unfold H; rw [DMOP.DF3_ramp_of_lt hσ ht h])
      _ hq (by
        filter_upwards [hv, hzt.2.1.trans hz] with x hx hy
        rw [hx]
        unfold H
        unfold trunc at hy
        rw [← DMOP.DF3_ramp_trunc hσ ht (ut x), hy, DMOP.DF3_ramp_trunc hσ ht])
    have hiB : Integrable (fun x => η x * B t x) m :=
      memLp_one_iff_integrable.mp (hη'.mul (memLp_one_iff_integrable.mpr (hB t ht)))
    refine ⟨hv, hiB, hd, hi t, ?_⟩
    have hg : (fun x => dot (a x (D x)) (WithLp.ofLp ((W t : SobolevSpace Ω p).grad x))) =ᵐ[m]
        (fun x => t⁻¹ * (η x * B t x) + H t (u x) * F x) := by
      filter_upwards [(hM (R t)).2, (hR t ht).1, (hR t ht).2.2] with x hx hy h
      change dot _ (WithLp.ofLp ((M (R t)).grad x)) = _
      rw [hx, DMOP.DF3_dot_add_smul, hy, h, DMOP.DF3_dot_smul]
      unfold H F B
      by_cases hh : x ∈ {y | t < σ * u y ∧ σ * u y < 2 * t}
      · rw [Set.indicator_of_mem hh, Set.indicator_of_mem hh]
        ring
      · rw [Set.indicator_of_notMem hh, Set.indicator_of_notMem hh]
        simp [dot]
    rw [integral_congr_ae hg, integral_add (hiB.const_mul t⁻¹) (hi t), integral_const_mul] at he
    simp only [integral_const_mul] at he
    unfold b H
    rcases hσ with rfl | rfl <;> norm_num at he ⊢ <;> linarith only [he]
  refine ⟨W, hmain, hw, hl, ?_, hlimF⟩
  obtain ⟨C, hC⟩ := hη.continuous.bounded_above_of_compact_support hc
  exact diffuse_ramp hσ hC (fun t ht => (hmain t ht).2.2.1)

private theorem energy_ramps (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hp : 1 < p) (hσ : σ = 1 ∨ σ = -1) (w : SobolevSpace Ω p) :
    ∃ R : ℝ → SobolevSpace Ω p, (∀ N : ℝ, 0 < N →
      ((R N).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => σ * DMOP.df3Ramp σ N (w.value x)) ∧
      MemLp (R N).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      (fun x => WithLp.ofLp ((R N).grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => N⁻¹ • {y | N < σ * w.value y ∧ σ * w.value y < 2 * N}.indicator (fun y =>
            WithLp.ofLp (w.grad y)) x) ∧
      Tendsto R atTop (𝓝 0) := by
  let C := ‖w.grad‖ ^ p + 1
  have hC : 0 < C := by unfold C; positivity
  have hp0 : 0 < p := by linarith
  have hbound : ∀ (k : ℝ) (hk : 0 < k), ∃ z : SobolevSpace Ω p,
      (z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (w.value x)) ∧
      ((fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |w.value x| < k}.indicator (fun x => WithLp.ofLp (w.grad x))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), ‖z.grad x‖ ^ p ≤ C * (1 + k) := by
    intro k hk
    obtain ⟨z, ⟨hz, hg⟩, -⟩ := exists_truncation k hk w
    refine ⟨z, hz, ?_, ?_⟩
    · filter_upwards [hg] with x hx
      rw [hx]
      simp only [Set.indicator, Set.mem_ofPred_eq, apply_ite WithLp.ofLp, WithLp.ofLp_zero]
    · refine (integral_mono_ae (DMOP.DR1_integrable_norm_rpow hp0 z.grad)
        (DMOP.DR1_integrable_norm_rpow hp0 w.grad) ?_).trans ?_
      · filter_upwards [hg] with x hx
        rw [hx]
        split
        · exact le_rfl
        rw [norm_zero, Real.zero_rpow hp0.ne']
        positivity
      rw [← DMOP.DR1_norm_rpow_eq hp0]
      exact (le_add_of_nonneg_right zero_le_one).trans
        (le_mul_of_one_le_right hC.le (by linarith))
  obtain ⟨R, hR, -, -, -, ht⟩ := ramp_small hΩb hp hσ hC hbound
  exact ⟨R, hR, ht⟩

/-- prop:lift#step5. Compact-value tests, the signed ramp identity,
the exact gradient norm and its uniform estimate, and convergence against all smooth
compact tests. The last two clauses give the same ramp calculus for the energy classes
used in the boundary and mass identities. -/
theorem step5
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hp : 2 < p) (hpn : p < n) {ν Λ : ℝ} {hν : 0 < ν} {hνΛ : ν < Λ}
    (ha : IsCaratheodory Ω a) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (hu : AEMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hA : Integrable (fun x => a x (D x)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ (k : ℝ) (hk : 0 < k), ∃ z : SobolevSpace Ω p,
      (z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x)) ∧
      ((fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |u x| < k}.indicator D) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), ‖z.grad x‖ ^ p ≤ C * (1 + k))
    (hut : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p .dirichlet Ω hΩb hΩL w (fun x => trunc k hk (ut x)))
    (htail : ∀ (w : ↥(Problem.dirichlet.testSubmodule Ω p)),
      MemLp (w : SobolevSpace Ω p).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ∀ (k r : ℝ) (hr1 : 1 ≤ r) (wp wm : (Fin n → ℝ) → ℝ), 0 < k → (n : ℝ) < r →
      (∃ Gp, MemSobolev Ω r hr1 wp Gp) → (∃ Gm, MemSobolev Ω r hr1 wm Gm) →
      MemLp wp ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      MemLp wm ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ContinuousOn wp (Ω : Set (Fin n → ℝ)) → ContinuousOn wm (Ω : Set (Fin n → ℝ)) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), k < u x → (w : SobolevSpace Ω p).value x =
          wp x) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), u x < -k → (w : SobolevSpace Ω p).value x =
          wm x) →
      ∀ wt : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) wt →
      wt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (w : SobolevSpace Ω p).value →
      Integrable (fun x => dot (a x (D x)) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      μd.Integrable (fun x => wt (x : Fin n → ℝ)) ∧
      Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => wp x)
        (μp : Measure ↥(Problem.dirichlet.carrier Ω)) ∧
      Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => wm x)
        (μm : Measure ↥(Problem.dirichlet.carrier Ω)) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (D x)) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)) =
        (∫ᵛ x, wt (x : Fin n → ℝ) ∂<•μd) + ℒ w +
          (∫ x, wp (x : Fin n → ℝ) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω))) -
          ∫ x, wm (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω))) :
    (∀ f : ℝ → ℝ, (∃ K, LipschitzWith K f) → HasCompactSupport f →
      ∀ η : SobolevSpace Ω p, MemLp η.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ∀ v : ↥(Problem.dirichlet.testSubmodule Ω p),
        (v : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x => f (u x) * η.value x) →
      ∀ ηt : (Fin n → ℝ) → ℝ, IsQuasiRepOn p .dirichlet Ω hΩb hΩL η ηt →
        Integrable (fun x => dot (a x (D x)) (WithLp.ofLp ((v : SobolevSpace Ω p).grad x)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        μd.Integrable (fun x => f (ut (x : Fin n → ℝ)) * ηt (x : Fin n → ℝ)) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (a x (D x)) (WithLp.ofLp ((v : SobolevSpace Ω p).grad x)) =
          (∫ᵛ x, f (ut (x : Fin n → ℝ)) * ηt (x : Fin n → ℝ) ∂<•μd) + ℒ v) ∧
    ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
    let B := fun N : ℝ => {y | N < σ * u y ∧ σ * u y < 2 * N}.indicator
      (fun y => dot (a y (D y)) (D y))
    (∀ N : ℝ, 0 < N → Integrable (B N) (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
    (∀ η : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ (Ω : Set (Fin n → ℝ)) →
    let H := fun N s => σ * DMOP.df3Ramp σ N s
    let b := if σ = 1 then μp else μm
    let F := fun x => dot (a x (D x)) (WithLp.ofLp (smoothGradient η x))
    ∃ W : ℝ → ↥(Problem.dirichlet.testSubmodule Ω p),
      (∀ N : ℝ, 0 < N →
        ((W N : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          fun x => H N (u x) * η x) ∧
        Integrable (fun x => η x * B N x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        μd.Integrable (fun x => H N (ut (x : Fin n → ℝ)) * η x) ∧
        Integrable (fun x => H N (u x) * F x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        N⁻¹ * (∫ x in (Ω : Set (Fin n → ℝ)), η x * B N x) =
          (∫ x, η (x : Fin n → ℝ) ∂(b : Measure ↥(Problem.dirichlet.carrier Ω))) +
          (∫ᵛ x, H N (ut (x : Fin n → ℝ)) * η x ∂<•μd) + ℒ (W N) -
          ∫ x in (Ω : Set (Fin n → ℝ)), H N (u x) * F x) ∧
      Tendsto W atTop (𝓝 0) ∧ Tendsto (fun N => ℒ (W N)) atTop (𝓝 0) ∧
      Tendsto (fun N => ∫ᵛ x, H N (ut (x : Fin n → ℝ)) * η x ∂<•μd) atTop (𝓝 0) ∧
      Tendsto (fun N => ∫ x in (Ω : Set (Fin n → ℝ)), H N (u x) * F x) atTop (𝓝 0)) ∧
    (∃ R : ℝ → SobolevSpace Ω p, (∀ N : ℝ, 0 < N →
      ((R N).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => σ * DMOP.df3Ramp σ N (u x)) ∧
      MemLp (R N).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      (fun x => WithLp.ofLp ((R N).grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => N⁻¹ • {y | N < σ * u y ∧ σ * u y < 2 * N}.indicator D x) ∧
    (∀ N : ℝ, 0 < N →
      Integrable ({y | N < σ * u y ∧ σ * u y < 2 * N}.indicator (fun x => len (D x) ^ p))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ‖(R N).grad‖ = N⁻¹ * (∫ x in (Ω : Set (Fin n → ℝ)),
        {y | N < σ * u y ∧ σ * u y < 2 * N}.indicator (fun y => len (D y) ^ p) x) ^ (1 / p) ∧
      ‖(R N).grad‖ ≤ C ^ (1 / p) * (1 + 2 * N) ^ (1 / p) / N) ∧
    Tendsto (fun N => ‖(R N).grad‖) atTop (𝓝 0) ∧
    Tendsto (fun N => ‖(R N).value‖) atTop (𝓝 0) ∧ Tendsto R atTop (𝓝 0)) ∧
    (∀ η : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ (Ω : Set (Fin n → ℝ)) →
      Tendsto (fun N => N⁻¹ * ∫ x in (Ω : Set (Fin n → ℝ)), η x * B N x) atTop
        (𝓝 (∫ x, η (x : Fin n → ℝ)
          ∂((if σ = 1 then μp else μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) : Measure
              ↥(Problem.dirichlet.carrier Ω))))) ∧
    (∀ N : ℝ, 0 < N → ∃ K : NNReal, LipschitzWith K (fun t => σ * DMOP.df3Ramp σ N t)) ∧
    (∀ w : SobolevSpace Ω p, ∃ R : ℝ → SobolevSpace Ω p, (∀ N : ℝ, 0 < N →
      ((R N).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => σ * DMOP.df3Ramp σ N (w.value x)) ∧
      MemLp (R N).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      (fun x => WithLp.ofLp ((R N).grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => N⁻¹ • {y | N < σ * w.value y ∧ σ * w.value y < 2 * N}.indicator (fun y =>
            WithLp.ofLp (w.grad y)) x) ∧
      Tendsto R atTop (𝓝 0)) := by
  have hp1 := one_lt_two.trans hp
  have htr : ∀ (k : ℝ) (hk : 0 < k), ∃ z : SobolevSpace Ω p,
      (z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x)) ∧
      (fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |u x| < k}.indicator D := by
    intro k hk
    obtain ⟨z, hz, hg, -⟩ := hbound k hk
    exact ⟨z, hz, hg⟩
  refine ⟨compact_value hp1 htr hut htail, ?_⟩
  intro σ hσ B
  obtain ⟨R, hR, hE, hD, hV, ht⟩ := ramp_small hΩb hp1 hσ hC hbound
  have hB := band_integrable hΩb hp hpn ha hg hσ htr R hR
  have hh := fun η hη hc hs => smooth_test hp1 htr hut hσ htail R hR ht hu hA η hη hc hs hB
  refine ⟨hB, hh, ⟨R, hR, hE, hD, hV, ht⟩, ?_, fun _ h => ramp_lip σ h,
    energy_ramps hΩb hp1 hσ⟩
  intro η hη hc hs
  obtain ⟨W, hw, -, hl, hd, hf⟩ := hh η hη hc hs
  let b := if σ = 1 then μp else μm
  have h := (((tendsto_const_nhds (x := ∫ x, η (x : Fin n → ℝ)
      ∂(b : Measure ↥(Problem.dirichlet.carrier Ω)))).add hd).add hl).sub hf
  rw [add_zero, add_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (hw t ht).2.2.2.2.symm

end PLaplace.Paper.prop_lift

end
