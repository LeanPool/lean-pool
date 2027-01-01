/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Davies

/-! # Kernel versions of Davies–Gaffney and strong continuity -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

open Real

variable {E A : Set X} {R : ℝ}

omit [CompleteSpace X] in
include K m in
theorem intrinsic_dg (hf : Measurable f) (i : MeasurableSet A)
    (j : ∀ᵐ z ∂μ, z ∉ E → f z = 0)
    (r : 0 ≤ R) (sep : ∀ x ∈ A, ∀ z ∈ E, R ≤ dist x z) (ht : 0 < t) :
    (∫⁻ x in A, ENNReal.ofReal ((∫ z, p t x z * |f z| ∂μ)^2) ∂μ) ≤
      ENNReal.ofReal (exp (-R^2 / (2*t))) * ∫⁻ x, ENNReal.ofReal ((f x)^2) ∂μ := by
  by_cases k : (∫⁻ x, ENNReal.ofReal ((f x)^2) ∂μ) = ⊤
  · rw [k,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (exp_pos _)).ne']
    exact le_top
  have I : Integrable (fun x => (f x)^2) μ :=
    ⟨(hf.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mpr
        (lt_top_iff_ne_top.mpr k)⟩
  have q : MemLp (fun z => |f z|) 2 μ :=
    ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr I).abs
  let v := q.toLp _
  have g : ∀ᵐ x ∂μ, x ∉ E → v x = 0 := by
    filter_upwards [q.coeFn_toLp,j] with x hx he hi
    exact hx.trans (by simp [he hi])
  have u : ⇑(h.heat t v) =ᵐ[μ] fun x => ∫ z, p t x z * |f z| ∂μ :=
    (K.heat_version ht v).trans (Eventually.of_forall fun x => (K.pair_eq ht x q.coeFn_toLp).symm)
  have w : (∫⁻ x in A, ENNReal.ofReal ((∫ z, p t x z * |f z| ∂μ)^2) ∂μ) =
      ∫⁻ x in A, ENNReal.ofReal ((h.heat t v x)^2) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae u] with x he
    rw [he]
  rw [w,← ofReal_integral_eq_lintegral_ofReal I (Eventually.of_forall fun _ => sq_nonneg _),
    ← ENNReal.ofReal_mul (exp_pos _).le,← ofReal_integral_eq_lintegral_ofReal
      (sq_L2 (h.heat t v) EventuallyEq.rfl).1.integrableOn
      (Eventually.of_forall fun _ => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have H := h.davies_L2 d m g i r sep ht
  rw [← (sq_L2 v q.coeFn_toLp).2] at H
  simpa only [sq_abs] using H

namespace Kernel

omit [CompleteSpace X] [μ.IsOpenPosMeasure] [LocallyCompactSpace X]
    [SecondCountableTopology X] [μ.Regular] [SigmaFinite μ] in
include K in
theorem heat_indicator (a : MeasurableSet E) (b : μ E < ⊤) (ht : 0 < t) :
    ⇑(h.heat t (indicatorConstLp 2 a b.ne (1:ℝ))) =ᵐ[μ] fun x => ∫ z in E, p t z x ∂μ := by
  let v := indicatorConstLp 2 a b.ne (1:ℝ)
  have e : ⇑v =ᵐ[μ] E.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  apply (K.heat_version ht v).trans
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [← K.pair_eq ht x e,← integral_indicator a]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ E <;> simp [hz,K.symm t ht x z]

omit [CompleteSpace X] [μ.IsOpenPosMeasure] [LocallyCompactSpace X]
    [SecondCountableTopology X] [μ.Regular] [SigmaFinite μ] in
include K in
theorem inner_tendsto (a : MeasurableSet E) (b : μ E < ⊤) :
    Tendsto (fun s => ∫ x in E, ∫ z in E, p s z x ∂μ ∂μ) (𝓝[>] 0) (𝓝 (μ E).toReal) := by
  let v := indicatorConstLp 2 a b.ne (1:ℝ)
  have e : ⇑v =ᵐ[μ] E.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  have i : inner ℝ v v = (μ E).toReal := by
    rw [real_inner_self_eq_norm_sq,← (sq_L2 v e).2,← show (∫ x, E.indicator (1:X → ℝ) x ∂μ) =
      (μ E).toReal from integral_indicator_one a]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ E <;> simp [hx]
  have t := (tendsto_const_nhds (x := v)).inner (𝕜 := ℝ) ((h.heat_continuous v).tendsto 0)
  rw [h.heat_zero,i] at t
  apply (t.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [L2.inner_def,← integral_indicator a]
  apply integral_congr_ae
  filter_upwards [K.heat_indicator h a b hs,e] with x hx he
  change h.heat s v x * v x = _
  change h.heat s v x = _ at hx
  rw [hx,he]
  by_cases hy : x ∈ E <;> simp [hy]

end Kernel
end
end LiYau.FormData.IsDirichlet
