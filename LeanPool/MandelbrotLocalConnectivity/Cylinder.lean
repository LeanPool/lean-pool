/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.FunProp
meta import Mathlib.Tactic.GCongr
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.LinearCombination
meta import Mathlib.Tactic.Positivity
meta import Mathlib.Tactic.Push
meta import Mathlib.Tactic.Ring

/-! # Lemma 3.6 of the satellite paper [Jas26b]: the area estimate behind inequality (1.1)

A holomorphic map that embeds a cylinder of circumference `b` and height `π` in the torus
`ℂ / (2πi ℤ + Λ ℤ)` winds by some `ν` with `|ν|² ≤ 2 (Re Λ) b`. Fully proved, no hypotheses beyond
those of the lemma. -/

@[expose] public section

open Set MeasureTheory Complex Module
open scoped ENNReal Real

namespace MLC.Cyl

/-- The strip `0 < Im s < π`. -/
def strip : Set ℂ := {s | 0 < s.im ∧ s.im < π}

lemma isOpen_strip : IsOpen strip :=
  isOpen_Ioo.preimage continuous_im

/-- The open rectangle `0 < Re s < b`, `0 < Im s < π`. -/
noncomputable def rect (b : ℝ) : Set ℂ := Ioo 0 b ×ℂ Ioo 0 π

lemma rect_subset {b : ℝ} : rect b ⊆ strip := fun _ hs => hs.2

lemma isOpen_rect {b : ℝ} : IsOpen (rect b) := isOpen_Ioo.reProdIm isOpen_Ioo

lemma abs_det_smulRight (a : ℂ) :
    |((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).det| = ‖a‖ ^ 2 := by
  have : ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).det = ‖a‖ ^ 2 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, coe_basisOneI, Complex.sq_norm, Complex.normSq_apply]
  rw [this, abs_of_nonneg (by positivity)]

/-- Area of an injective holomorphic image. -/
lemma volume_image {ℓ : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hd : DifferentiableOn ℂ ℓ D)
    (hinj : InjOn ℓ D) : volume (ℓ '' D) = ∫⁻ s in D, ENNReal.ofReal (‖deriv ℓ s‖ ^ 2) := by
  have h := lintegral_abs_det_fderiv_eq_addHaar_image volume hD.measurableSet
    (f := ℓ) (f' := fun s => (ContinuousLinearMap.toSpanSingleton ℂ (deriv ℓ s)).restrictScalars ℝ)
    (fun s hs => (((hd.differentiableAt (hD.mem_nhds hs)).hasDerivAt.hasFDerivAt).restrictScalars
      ℝ).hasFDerivWithinAt) hinj
  rw [← h]
  exact lintegral_congr fun s => by rw [abs_det_smulRight]

/-- The lattice basis `2πi, Λ`. -/
lemma linInd {Λ : ℂ} (hΛ : 0 < Λ.re) : LinearIndependent ℝ ![(2 * π * I : ℂ), Λ] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have hre : t * Λ.re = 0 := by simpa using congrArg Complex.re h
  have ht : t = 0 := (mul_eq_zero.mp hre).resolve_right hΛ.ne'
  subst ht
  have him : s * (2 * π) = 0 := by simpa using congrArg Complex.im h
  exact ⟨(mul_eq_zero.mp him).resolve_right (mul_ne_zero two_ne_zero Real.pi_ne_zero), rfl⟩

/-- The real basis of the complex plane from the period vectors of the cylinder. -/
noncomputable def latBasis {Λ : ℂ} (hΛ : 0 < Λ.re) : Basis (Fin 2) ℝ ℂ :=
  basisOfLinearIndependentOfCardEqFinrank (linInd hΛ) (by simp [Complex.finrank_real_complex])

lemma coe_latBasis {Λ : ℂ} (hΛ : 0 < Λ.re) : ⇑(latBasis hΛ) = ![(2 * π * I : ℂ), Λ] := by
  simp [latBasis]

lemma volume_unit : volume (ZSpan.fundamentalDomain basisOneI) = 1 := by
  have : ZSpan.fundamentalDomain basisOneI = Ico (0 : ℝ) 1 ×ℂ Ico (0 : ℝ) 1 := by
    ext z
    simp [ZSpan.mem_fundamentalDomain, Fin.forall_fin_two, mem_reProdIm]
  rw [this]
  have h := volume_preserving_equiv_real_prod.symm.measure_preimage_equiv
    (Ico (0 : ℝ) 1 ×ℂ Ico (0 : ℝ) 1)
  rw [← h]
  have h2 : measurableEquivRealProd.symm ⁻¹' (Ico (0 : ℝ) 1 ×ℂ Ico (0 : ℝ) 1)
      = Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := by
    ext ⟨x, y⟩; simp [mem_reProdIm]
  rw [h2, Measure.volume_eq_prod, Measure.prod_prod]
  simp

lemma volume_torus {Λ : ℂ} (hΛ : 0 < Λ.re) :
    volume (ZSpan.fundamentalDomain (latBasis hΛ)) = ENNReal.ofReal (2 * π * Λ.re) := by
  rw [ZSpan.measure_fundamentalDomain _ volume basisOneI, volume_unit, mul_one]
  congr 1
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply, coe_latBasis, coe_basisOneI_repr, Nat.succ_eq_add_one,
    Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero, mul_re, re_ofNat, ofReal_re, im_ofNat,
    ofReal_im, mul_zero, sub_zero, I_re, mul_im, zero_mul, add_zero, I_im, mul_one, sub_self,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_sub, abs_neg, abs_mul, Nat.abs_ofNat,
    Real.abs_pi]
  rw [abs_of_pos hΛ]
  ring

/-- Upper bound: the image of the rectangle embeds in the torus. -/
lemma volume_image_le {b : ℝ} (hb : 0 < b) {Λ : ℂ} (hΛ : 0 < Λ.re) {ℓ : ℂ → ℂ}
    (hd : DifferentiableOn ℂ ℓ strip)
    (hinj : ∀ s ∈ strip, ∀ s' ∈ strip, ∀ m n : ℤ, ℓ s - ℓ s' = m * (2 * π * I) + n * Λ →
      ∃ k : ℤ, s - s' = k * b) :
    volume (ℓ '' rect b) ≤ ENNReal.ofReal (2 * π * Λ.re) := by
  have hcollapse : ∀ s ∈ rect b, ∀ s' ∈ rect b, ∀ m n : ℤ,
      ℓ s - ℓ s' = m * (2 * π * I) + n * Λ → s = s' := by
    intro s hs s' hs' m n h
    obtain ⟨k, hk⟩ := hinj s (rect_subset hs) s' (rect_subset hs') m n h
    have hre := congrArg Complex.re hk
    simp at hre
    have h1 := hs.1; have h2 := hs'.1
    simp only [mem_preimage, mem_Ioo] at h1 h2
    have hk0 : k = 0 := by
      have a1 : (k : ℝ) < 1 := by by_contra hc; push Not at hc; nlinarith
      have a2 : (-1 : ℝ) < k := by by_contra hc; push Not at hc; nlinarith
      have a3 : k < 1 := by exact_mod_cast a1
      have a4 : -1 < k := by exact_mod_cast a2
      omega
    subst hk0
    simpa [sub_eq_zero] using hk
  have hinj' : InjOn ℓ (rect b) := fun s hs s' hs' h => hcollapse s hs s' hs' 0 0 (by simp [h])
  rw [← volume_torus hΛ]
  by_contra hlt
  push Not at hlt
  have hmeas : MeasurableSet (ℓ '' rect b) :=
    isOpen_rect.measurableSet.image_of_continuousOn_injOn
      (hd.mono rect_subset).continuousOn hinj'
  have : Countable (Submodule.span ℤ (Set.range (latBasis hΛ))).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range (latBasis hΛ))))
  obtain ⟨x, y, hxy, hnd⟩ := exists_pair_mem_lattice_not_disjoint_vadd
    (ZSpan.isAddFundamentalDomain' (latBasis hΛ) volume) hmeas.nullMeasurableSet hlt
  rw [Set.not_disjoint_iff] at hnd
  obtain ⟨z, ⟨_, ⟨s, hs, rfl⟩, h1⟩, ⟨_, ⟨s', hs', rfl⟩, h2⟩⟩ := hnd
  have hmem : ∃ u ∈ Submodule.span ℤ (Set.range (latBasis hΛ)), u = (y : ℂ) - x :=
    ⟨_, (y - x).property, rfl⟩
  obtain ⟨u, hmem, hu⟩ := hmem
  rw [coe_latBasis, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty,
    singleton_union, Submodule.mem_span_pair] at hmem
  obtain ⟨m, n, hmn⟩ := hmem
  have h12 : (x : ℂ) + ℓ s = y + ℓ s' := h1.trans h2.symm
  have hdiff : ℓ s - ℓ s' = m * (2 * π * I) + n * Λ := by
    simp only [zsmul_eq_mul] at hmn
    rw [hmn, hu]; linear_combination h12
  have hss := hcollapse s hs s' hs' m n hdiff
  subst hss
  exact hxy (Subtype.ext (add_right_cancel h12))

/-- Lower bound: on each horizontal segment the image has displacement `ν`. -/
lemma le_area {b : ℝ} (hb : 0 < b) {ν : ℂ} {ℓ : ℂ → ℂ} (hd : DifferentiableOn ℂ ℓ strip)
    (hν : ∀ s ∈ strip, ℓ (s + b) = ℓ s + ν) :
    ENNReal.ofReal (π * (‖ν‖ ^ 2 / b)) ≤ ∫⁻ s in rect b, ENNReal.ofReal (‖deriv ℓ s‖ ^ 2) := by
  have hdc : ContinuousOn (deriv ℓ) strip := (hd.deriv isOpen_strip).continuousOn
  have hline : ∀ y ∈ Ioo (0 : ℝ) π, ‖ν‖ ^ 2 / b ≤ ∫ x in (0 : ℝ)..b, ‖deriv ℓ (x + y * I)‖ ^ 2 := by
    intro y hy
    have hmem : ∀ x : ℝ, (x + y * I : ℂ) ∈ strip := fun x => by simpa [strip] using hy
    have hc : Continuous fun x : ℝ => deriv ℓ (x + y * I) :=
      hdc.comp_continuous (by fun_prop) hmem
    have hder : ∀ x : ℝ, HasDerivAt (fun x : ℝ => ℓ (x + y * I)) (deriv ℓ (x + y * I)) x := by
      intro x
      have h1 := (hd.differentiableAt (isOpen_strip.mem_nhds (hmem x))).hasDerivAt
      have h2 : HasDerivAt (fun x : ℂ => x + y * I) 1 (x : ℂ) := (hasDerivAt_id _).add_const _
      simpa using (HasDerivAt.comp (x : ℂ) h1 h2).comp_ofReal
    have hint : ∫ x in (0 : ℝ)..b, deriv ℓ (x + y * I) = ν := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)
        (hc.intervalIntegrable _ _)]
      have := hν (y * I) (by simpa using hmem 0)
      rw [add_comm] at this
      simp [this]
    have hnorm : ‖ν‖ ≤ ∫ x in (0 : ℝ)..b, ‖deriv ℓ (x + y * I)‖ := by
      rw [← hint]; exact intervalIntegral.norm_integral_le_integral_norm hb.le
    set c := ‖ν‖ / b
    have hc0 : 0 ≤ c := by positivity
    have hmono : ∫ x in (0 : ℝ)..b, (2 * c * ‖deriv ℓ (x + y * I)‖ - c ^ 2)
        ≤ ∫ x in (0 : ℝ)..b, ‖deriv ℓ (x + y * I)‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on hb.le ?_ ?_ fun x _ => ?_
      · exact ((continuous_const.mul hc.norm).sub continuous_const).intervalIntegrable _ _
      · exact (hc.norm.pow 2).intervalIntegrable _ _
      · nlinarith [sq_nonneg (‖deriv ℓ (x + y * I)‖ - c)]
    have hsplit : ∫ x in (0 : ℝ)..b, (2 * c * ‖deriv ℓ (x + y * I)‖ - c ^ 2)
        = 2 * c * (∫ x in (0 : ℝ)..b, ‖deriv ℓ (x + y * I)‖) - (b - 0) * c ^ 2 := by
      have hi : IntervalIntegrable (fun x : ℝ => 2 * c * ‖deriv ℓ (x + y * I)‖) volume 0 b :=
        (continuous_const.mul hc.norm).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    rw [hsplit] at hmono
    refine le_trans ?_ hmono
    have h3 : 2 * c * ‖ν‖ ≤ 2 * c * ∫ x in (0 : ℝ)..b, ‖deriv ℓ (x + y * I)‖ := by gcongr
    have h4 : ‖ν‖ ^ 2 / b = 2 * c * ‖ν‖ - (b - 0) * c ^ 2 := by simp only [c]; field_simp; ring
    rw [h4]; linarith
  -- Fubini
  have hpre : measurableEquivRealProd.symm ⁻¹' rect b = Ioo (0 : ℝ) b ×ˢ Ioo (0 : ℝ) π := by
    ext ⟨x, y⟩; simp [rect, mem_reProdIm]
  have hmeasD : Measurable fun s => ENNReal.ofReal (‖deriv ℓ s‖ ^ 2) :=
    ((measurable_deriv ℓ).norm.pow_const 2).ennreal_ofReal
  rw [← volume_preserving_equiv_real_prod.symm.setLIntegral_comp_preimage_emb
    measurableEquivRealProd.symm.measurableEmbedding, hpre, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod_symm _ (by fun_prop)]
  calc ENNReal.ofReal (π * (‖ν‖ ^ 2 / b))
      = ∫⁻ _ in Ioo (0 : ℝ) π, ENNReal.ofReal (‖ν‖ ^ 2 / b) := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm,
          ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
      refine setLIntegral_mono' measurableSet_Ioo fun y hy => ?_
      have hmem : ∀ x : ℝ, (x + y * I : ℂ) ∈ strip := fun x => by simpa [strip] using hy
      have hc : Continuous fun x : ℝ => ‖deriv ℓ (x + y * I)‖ ^ 2 :=
        (hdc.comp_continuous (by fun_prop) hmem).norm.pow 2
      refine (ENNReal.ofReal_le_ofReal (hline y hy)).trans ?_
      rw [intervalIntegral.integral_of_le hb.le, ofReal_integral_eq_lintegral_ofReal
        (hc.integrableOn_Ioc) (Filter.Eventually.of_forall fun x => by positivity),
        ← restrict_Ioo_eq_restrict_Ioc]
      refine le_of_eq (lintegral_congr fun x => ?_)
      simp [measurableEquivRealProd_symm_apply, mk_eq_add_mul_I]

/-- The cylinder estimate in logarithmic coordinates. -/
theorem cylinder_bound {b : ℝ} (hb : 0 < b) {Λ ν : ℂ} (hΛ : 0 < Λ.re) {ℓ : ℂ → ℂ}
    (hd : DifferentiableOn ℂ ℓ strip) (hν : ∀ s ∈ strip, ℓ (s + b) = ℓ s + ν)
    (hinj : ∀ s ∈ strip, ∀ s' ∈ strip, ∀ m n : ℤ, ℓ s - ℓ s' = m * (2 * π * I) + n * Λ →
      ∃ k : ℤ, s - s' = k * b) : ‖ν‖ ^ 2 ≤ 2 * Λ.re * b := by
  have hinj' : InjOn ℓ (rect b) := by
    intro s hs s' hs' h
    obtain ⟨k, hk⟩ := hinj s (rect_subset hs) s' (rect_subset hs') 0 0 (by simp [h])
    have hre := congrArg Complex.re hk
    simp at hre
    have h1 := hs.1; have h2 := hs'.1
    simp only [mem_preimage, mem_Ioo] at h1 h2
    have a1 : (k : ℝ) < 1 := by by_contra hc; push Not at hc; nlinarith
    have a2 : (-1 : ℝ) < k := by by_contra hc; push Not at hc; nlinarith
    have a3 : k < 1 := by exact_mod_cast a1
    have a4 : -1 < k := by exact_mod_cast a2
    obtain rfl : k = 0 := by omega
    simpa [sub_eq_zero] using hk
  have h := (le_area hb hd hν).trans
    ((volume_image isOpen_rect (hd.mono rect_subset) hinj').symm.le.trans
      (volume_image_le hb hΛ hd hinj))
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have h2 : ‖ν‖ ^ 2 / b ≤ 2 * Λ.re := by
    have := Real.pi_pos
    by_contra hc; push Not at hc; nlinarith
  rwa [div_le_iff₀ hb] at h2

/-- **Lemma 3.6.** Any branch `ℓ` of `log E(eˢ)` on the strip has `ℓ(s + log β) - ℓ(s)` equal to a
constant `ν`, a value of `log(λʳ)`, with `|ν|² ≤ 2 log|λ| log β`. -/
theorem lemma_3_6 {β : ℝ} (hβ : 1 < β) {lam : ℂ} (hlam : 1 < ‖lam‖) (r : ℕ) {E : ℂ → ℂ}
    (hE0 : ∀ w : ℂ, 0 < w.im → E w ≠ 0)
    (hEβ : ∀ w : ℂ, 0 < w.im → E (β * w) = lam ^ r * E w)
    (hEinj : ∀ w w' : ℂ, 0 < w.im → 0 < w'.im → ∀ j : ℤ, E w / E w' = lam ^ j →
      ∃ k : ℤ, w / w' = (β : ℂ) ^ k)
    {ℓ : ℂ → ℂ} (hd : DifferentiableOn ℂ ℓ strip) (hℓ : ∀ s ∈ strip, exp (ℓ s) = E (exp s)) :
    ∃ ν : ℂ, (∀ s ∈ strip, ℓ (s + Real.log β) = ℓ s + ν) ∧ exp ν = lam ^ r ∧
      ‖ν‖ ^ 2 ≤ 2 * Real.log ‖lam‖ * Real.log β := by
  have hb : 0 < Real.log β := Real.log_pos hβ
  have hβ0 : (0 : ℝ) < β := by linarith
  have hlam0 : lam ≠ 0 := fun h => by simp [h] at hlam; linarith
  have him : ∀ s ∈ strip, 0 < (exp s).im := fun s hs => by
    rw [exp_im]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2)
  have hexpb : exp (Real.log β : ℂ) = β := by rw [← ofReal_exp, Real.exp_log hβ0]
  have hshift : ∀ s ∈ strip, s + (Real.log β : ℂ) ∈ strip := fun s hs => by
    simpa [strip] using hs
  have hval : ∀ s ∈ strip, exp (ℓ (s + Real.log β) - ℓ s) = lam ^ r := by
    intro s hs
    rw [exp_sub, hℓ _ (hshift s hs), hℓ s hs, exp_add, hexpb, mul_comm (exp s), hEβ _ (him s hs),
      mul_div_assoc, div_self (hE0 _ (him s hs)), mul_one]
  -- the increment is constant, since its derivative vanishes
  have hconv : Convex ℝ strip := by
    have : strip = Complex.im ⁻¹' Ioo 0 π := rfl
    rw [this]; exact (convex_Ioo 0 π).linear_preimage Complex.imLm
  have hdiff : DifferentiableOn ℂ (fun s => ℓ (s + Real.log β) - ℓ s) strip :=
    (hd.comp (by fun_prop) hshift).sub hd
  have hs0 : ((π / 2 : ℝ) * I : ℂ) ∈ strip := by
    have := Real.pi_pos; constructor <;> simp <;> linarith
  have hconst : ∀ s ∈ strip, ℓ (s + Real.log β) - ℓ s
      = ℓ ((π / 2 : ℝ) * I + Real.log β) - ℓ ((π / 2 : ℝ) * I) := by
    intro s hs
    refine hconv.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) hdiff (fun x hx => ?_) hs hs0
    have hxd := (hdiff.differentiableAt (isOpen_strip.mem_nhds hx)).hasDerivAt
    have h1 := hxd.cexp
    have h2 : HasDerivAt (fun s => exp (ℓ (s + Real.log β) - ℓ s)) 0 x :=
      (hasDerivAt_const x (lam ^ r)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_strip.mem_nhds hx) hval)
    have h3 := h1.unique h2
    have h4 : deriv (fun s => ℓ (s + Real.log β) - ℓ s) x = 0 :=
      (mul_eq_zero.1 h3).resolve_left (exp_ne_zero _)
    rw [fderivWithin_of_isOpen isOpen_strip hx]
    ext; simp [h4]
  refine ⟨_, fun s hs => by rw [← hconst s hs]; ring, hval _ hs0, ?_⟩
  have hΛ : (log lam).re = Real.log ‖lam‖ := log_re lam
  rw [← hΛ]
  refine cylinder_bound hb (by rw [hΛ]; exact Real.log_pos hlam) hd
    (fun s hs => by rw [← hconst s hs]; ring) fun s hs s' hs' m n h => ?_
  obtain ⟨k, hk⟩ := hEinj _ _ (him s hs) (him s' hs') n (by
    rw [← hℓ s hs, ← hℓ s' hs', ← exp_sub, h, exp_add, exp_intCast_mul, exp_intCast_mul,
        exp_two_pi_mul_I,
      one_zpow, one_mul, exp_log hlam0])
  rw [← exp_sub, ← hexpb, ← exp_intCast_mul, exp_eq_exp_iff_exists_int] at hk
  obtain ⟨j, hj⟩ := hk
  refine ⟨k, ?_⟩
  -- the imaginary parts differ by less than `π`, so there is no extra `2πi`
  have h5 := congrArg Complex.im hj
  simp at h5
  have hj0 : j = 0 := by
    have hp := Real.pi_pos
    have h6 := hs.1; have h7 := hs.2; have h8 := hs'.1; have h9 := hs'.2
    have a1 : (j : ℝ) < 1 := by by_contra hc; push Not at hc; nlinarith
    have a2 : (-1 : ℝ) < j := by by_contra hc; push Not at hc; nlinarith
    have a3 : j < 1 := by exact_mod_cast a1
    have a4 : -1 < j := by exact_mod_cast a2
    omega
  rw [hj, hj0]; simp

/-- The last step of Proposition 3.7: `|ν|² ≤ 2 log|λ| log D` and `p log|λ| = Re ν` give
`|ν| ≤ 2 (log D) / p`. -/
theorem nu_bound {ν : ℂ} {p x D : ℝ} (hp : 0 < p) (hD : 0 ≤ D) (h : ‖ν‖ ^ 2 ≤ 2 * x * D)
    (hx : p * x = ν.re) : ‖ν‖ ≤ 2 * D / p := by
  have h1 : p * x ≤ ‖ν‖ := hx ▸ (le_abs_self _).trans (abs_re_le_norm ν)
  rw [le_div_iff₀ hp]
  rcases (norm_nonneg ν).eq_or_lt with h0 | h0
  · rw [← h0]; simp [hD]
  · have h2 : ‖ν‖ * (‖ν‖ * p) ≤ ‖ν‖ * (2 * D) := by nlinarith
    exact le_of_mul_le_mul_left h2 h0

end MLC.Cyl
