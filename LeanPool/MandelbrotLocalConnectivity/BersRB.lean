/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.MeasureTheory.Function.L2Space
public import LeanPool.MandelbrotLocalConnectivity.BersRA
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.QC.Defs.Analytic

/-! # The analytic definition of quasiconformality for holomorphic motions

The definitions `dz`, `dzbar`, `MemW12loc`, `BeltramiCoeff`, `IsQCAnalytic` are those of the
project of Li and Luo (`ported/NoWanderingDomains`).

* `det_eq`: the Jacobian determinant is `|∂f|² - |∂Barf|²`;
* `memW1_two`: a metrically quasiconformal map lies in `W^{1,2}_loc`;
* `sq_norm_le_det`: `|Dψ|² ≤ H |det Dψ|` for a metrically quasiconformal map `ψ` with the constant
  `H`;
* `isQCAnalytic`: **Bers-Royden**: each map `m s`, `|s| < 1`, of a holomorphic motion of the plane
  is quasiconformal in the analytic sense, with a Beltrami coefficient of norm at most `|s|`,
  hence with
  maximal dilatation at most `(1 + |s|) / (1 - |s|)`;
* `motion_det`: `|D(m s)|² ≤ (1 + |s|) / (1 - |s|) · det D(m s)` almost everywhere. -/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal ComplexConjugate
open NoWanderingDomains (dz dzbar HasWeakDirDeriv MemWklocP MemLpLocOn MemW12loc
  BeltramiCoeff IsQCAnalytic OrientationPreservingHomeo)

namespace MLC.BersR
open MLC.Near (Schottky)
open MLC.Slod MLC.Gehr

/-! ## 1. Linear algebra -/

lemma det_wir (a b : ℂ) : (wir a b).det = ‖a‖ ^ 2 - ‖b‖ ^ 2 :=
  by
  have h :
    (wir a b).det = (LinearMap.toMatrix basisOneI basisOneI (wir a b : ℂ →ₗ[ℝ] ℂ)).det :=
    (LinearMap.det_toMatrix basisOneI _).symm
  rw [h, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, coe_basisOneI, coe_basisOneI_repr,
    ContinuousLinearMap.coe_coe, wir_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_one, conj_I]
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp; ring

lemma wir_dz (f : ℂ → ℂ) (z : ℂ) : wir (dz f z) (dzbar f z) = fderiv ℝ f z := by
  ext v
  rw [wir_of (fderiv ℝ f z) v, wir_apply, dz, dzbar, div_I]; ring

/-- the Jacobian determinant is `|∂f|² - |∂Barf|²` -/
theorem det_eq (f : ℂ → ℂ) (z : ℂ) : (fderiv ℝ f z).det = ‖dz f z‖ ^ 2 - ‖dzbar f z‖ ^ 2 :=
  by rw [← det_wir, wir_dz]

lemma dz_of {f : ℂ → ℂ} {a b z : ℂ} (h : HasFDerivAt f (wir a b) z) :
    dz f z = a ∧ dzbar f z = b :=
  by
  rw [dz, dzbar, h.fderiv]
  simp only [wir_apply, map_one, conj_I]
  constructor
  · linear_combination (-(1 / 2 : ℂ) * (a - b)) * I_mul_I
  · linear_combination ((1 / 2 : ℂ) * (a - b)) * I_mul_I

lemma norm_wir_le (a b : ℂ) : ‖wir a b‖ ≤ ‖a‖ + ‖b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [wir_apply]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, RCLike.norm_conj]; ring

/-- the directions of maximal and minimal stretching -/
lemma exists_dirs (a b : ℂ) :
    ∃ v w : ℂ, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ‖wir a b v‖ = ‖a‖ + ‖b‖ ∧ ‖wir a b w‖ = |‖a‖ - ‖b‖| :=
  by
  have key : ∀ ω : ℂ, ‖ω‖ = 1 → ∃ v : ℂ, ‖v‖ = 1 ∧ ‖wir a b v‖ = ‖a + b * ω‖ := fun ω hω =>
    by
    obtain ⟨e, he, h1⟩ := exists_dir hω
    have he' : (‖e‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 he)
    refine
      ⟨e / ‖e‖, by rw [norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 he)],
        ?_⟩
    have h2 : wir a b (e / ‖e‖) = (a + b * ω) * (e / ‖e‖) := by
      rw [wir_apply, map_div₀, conj_ofReal, ← h1]; field_simp
    rw [h2, norm_mul, norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 he),
      mul_one]
  have hω : ∃ ω : ℂ, ‖ω‖ = 1 ∧ ‖a + b * ω‖ = ‖a‖ + ‖b‖ ∧ ‖a + b * -ω‖ = |‖a‖ - ‖b‖| :=
    by
    rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨1, norm_one, by simp, by simp⟩
    rcases eq_or_ne b 0 with rfl | hb
    · exact ⟨1, norm_one, by simp, by simp⟩
    have ha' : (‖a‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 ha)
    have h1 : ‖a / ‖a‖‖ = 1 := by
      rw [norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 ha)]
    refine
      ⟨a / ‖a‖ * (‖b‖ / b), by
        rw [norm_mul, h1, norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hb),
          one_mul],
        ?_, ?_⟩
    · have : a + b * (a / ‖a‖ * (‖b‖ / b)) = ((‖a‖ + ‖b‖ : ℝ) : ℂ) * (a / ‖a‖) := by
        push_cast; field_simp
      rw [this, norm_mul, h1, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
    · have : a + b * -(a / ‖a‖ * (‖b‖ / b)) = ((‖a‖ - ‖b‖ : ℝ) : ℂ) * (a / ‖a‖) := by
        push_cast; field_simp; ring
      rw [this, norm_mul, h1, mul_one, norm_real, Real.norm_eq_abs]
  obtain ⟨ω, h1, h2, h3⟩ := hω
  obtain ⟨v, v1, v2⟩ := key ω h1
  obtain ⟨w, w1, w2⟩ := key (-ω) (by rwa [norm_neg])
  exact ⟨v, w, v1, w1, v2.trans h2, w2.trans h3⟩

/-! ## 2. Metrically quasiconformal maps -/

variable {N : Set ℂ} {ψ : ℂ → ℂ} {H : ℝ}

/-- **the determinant form of the dilatation**, wherever `ψ` is differentiable -/
theorem sq_norm_le_det (h : MQc N ψ H) {z : ℂ} (hz : z ∈ N) (hd : DifferentiableAt ℝ ψ z) :
    ‖fderiv ℝ ψ z‖ ^ 2 ≤ H * |(fderiv ℝ ψ z).det| :=
  by
  obtain ⟨v, w, hv, hw, h1, h2⟩ := exists_dirs (dz ψ z) (dzbar ψ z)
  have h3 := h.dilatation hz hd (hv.trans hw.symm)
  have h4 := norm_wir_le (dz ψ z) (dzbar ψ z)
  rw [wir_dz] at h1 h2 h4
  rw [h1, h2] at h3
  rw [det_eq, sq_sub_sq, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ‖dz ψ z‖ + ‖dzbar ψ z‖)]
  calc
    ‖fderiv ℝ ψ z‖ ^ 2 ≤ (‖dz ψ z‖ + ‖dzbar ψ z‖) * (‖dz ψ z‖ + ‖dzbar ψ z‖) := by rw [sq]; gcongr
    _ ≤ (‖dz ψ z‖ + ‖dzbar ψ z‖) * (H * |‖dz ψ z‖ - ‖dzbar ψ z‖|) := by gcongr
    _ = _ := by ring

lemma weakDir (h : MQc N ψ H) (v : ℂ) : HasWeakDirDeriv v (fun z => fderiv ℝ ψ z v) ψ N :=
  fun φ hφ hφc hφs => by
  have h1 := h.integral_fderiv hφ hφc hφs v
  have hp := pr_ae h (hφ.of_le (by simp)) hφs
  have hφ' : Continuous φ := hφ.continuous
  have h3 : Integrable fun z => φ z • fderiv ℝ ψ z v :=
    by
    have h4 : IntegrableOn (fun z => φ z • fderiv ℝ ψ z v) (tsupport φ) :=
      ((h.locInt v).integrableOn_compact_subset hφs hφc).continuousOn_smul hφ'.continuousOn
        hφc
    refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).1 h4
    by_contra hz2
    exact hz (by simp [image_eq_zero_of_notMem_tsupport hz2])
  have h2 : ∀ᵐ z : ℂ, fderiv ℝ (pr φ ψ) z v = fderiv ℝ φ z v • ψ z + φ z • fderiv ℝ ψ z v :=
    hp.mono fun z hz => hz.2 v
  have h4 : Integrable fun z => fderiv ℝ φ z v • ψ z :=
    by
    refine ((h1.1.congr h2).sub h3).congr (Eventually.of_forall fun z => ?_)
    simp
  rw [eq_neg_iff_add_eq_zero, ← integral_add h4 h3, ← integral_congr_ae h2, h1.2]

lemma memLp_dir (h : MQc N ψ H) (v : ℂ) : MemLpLocOn (fun z => fderiv ℝ ψ z v) 2 N :=
  fun K hK hKc =>
  by
  have hm : ∀ μ : Measure ℂ, AEStronglyMeasurable (fun z => fderiv ℝ ψ z v) μ := fun μ =>
    (measurable_fderiv_apply_const ℝ ψ v).aestronglyMeasurable
  have hloc : LocallyIntegrableOn (fun z => ‖fderiv ℝ ψ z‖ ^ 2) N := fun z hz =>
    by
    obtain ⟨R, hR, hB⟩ := nhds_basis_closedBall.mem_iff.1 (h.isOpen.mem_nhds hz)
    exact ⟨ball z R, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hR), h.sq_int hB⟩
  rw [memLp_two_iff_integrable_sq_norm (hm _)]
  refine
    ((hloc.integrableOn_compact_subset hK hKc).mul_const (‖v‖ ^ 2)).mono'
      ((hm _).norm.pow 2) (Eventually.of_forall fun z => ?_)
  rw [norm_pow, norm_norm, ← mul_pow]
  gcongr; exact (fderiv ℝ ψ z).le_opNorm v

/-- **a metrically quasiconformal map lies in `W^{1,2}_loc`** -/
theorem memW1_two (h : MQc N ψ H) : MemWklocP ψ 1 2 N :=
  by
  refine
    ⟨fun K hK hKc => ?_, _, _, ⟨weakDir h 1, weakDir h I⟩, memLp_dir h 1, memLp_dir h I⟩
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (h.cont.mono hK)
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
  exact
    MemLp.of_bound ((h.cont.mono hK).aestronglyMeasurable hKc.measurableSet) C
      ((ae_restrict_iff' hKc.measurableSet).2 (Eventually.of_forall hC))

/-! ## 3. Holomorphic motions -/

variable {m : ℂ → ℂ → ℂ}

lemma isHomeomorph (hS : Schottky) (h : IsMot univ m)
    (hsurj : ∀ s ∈ ball (0 : ℂ) 1, Function.Surjective (m s)) {s : ℂ}
    (hs : s ∈ ball (0 : ℂ) 1) : IsHomeomorph (m s) :=
  by
  choose! n hn using hsurj
  exact
    isHomeomorph_iff_exists_inverse.2
      ⟨slice (h.continuousOn hS) hs, n s, fun z => h.inj s hs trivial trivial (hn s hs _),
        hn s hs, slice (h.continuousOn_inv hS hn) hs⟩

/--
**Bers-Royden, in the analytic definition of quasiconformality.** Each map `m s` of a holomorphic
motion of the plane is quasiconformal with a Beltrami coefficient of norm at most `|s|`.
-/
theorem isQCAnalytic (hS : Schottky) (h : IsMot univ m)
    (hsurj : ∀ s ∈ ball (0 : ℂ) 1, Function.Surjective (m s)) {s : ℂ}
    (hs : s ∈ ball (0 : ℂ) 1) :
    ∃ b : BeltramiCoeff, b.normInf ≤ ‖s‖ ∧ IsQCAnalytic (m s) b :=
  by
  have hs1 := mem_ball_zero_iff.1 hs
  obtain ⟨H, hH⟩ := mqc hS h hs
  have hBR := bers_royden hS h hsurj
  have hm : ∀ v : ℂ, Measurable fun z => fderiv ℝ (m s) z v := fun v =>
    measurable_fderiv_apply_const ℝ (m s) v
  have hbd :
    eLpNormEssSup (fun z => dzbar (m s) z / dz (m s) z) volume ≤ ENNReal.ofReal ‖s‖ :=
    by
    refine eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [hBR] with z ⟨α, β, _, _, _, _, k⟩
    obtain ⟨k1, k2, k3⟩ := k s hs
    rw [(dz_of k3).1, (dz_of k3).2, norm_div, div_le_iff₀ (norm_pos_iff.2 k1)]; exact k2
  refine
    ⟨⟨fun z => dzbar (m s) z / dz (m s) z, ?_,
        hbd.trans_lt (by
          rw [← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hs1)⟩,
      ?_, ⟨isHomeomorph hS h hsurj hs, ?_⟩, memW1_two hH, ?_⟩
  · exact
      (((hm 1).add ((hm I).const_mul I)).const_mul _).div
        (((hm 1).sub ((hm I).const_mul I)).const_mul _)
  · exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) hbd
  · filter_upwards [hBR] with z ⟨α, β, _, _, _, _, k⟩
    obtain ⟨k1, k2, k3⟩ := k s hs
    rw [k3.fderiv, det_wir, sub_pos]
    have := norm_pos_iff.2 k1
    exact
      pow_lt_pow_left₀ (k2.trans_lt (mul_lt_of_lt_one_left this hs1)) (norm_nonneg _)
        two_ne_zero
  · filter_upwards [hBR] with z ⟨α, β, _, _, _, _, k⟩
    obtain ⟨k1, k2, k3⟩ := k s hs
    rw [(dz_of k3).1, (dz_of k3).2, div_mul_cancel₀ _ k1]

end MLC.BersR
