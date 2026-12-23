/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.DomainEmbedding.Endpoint
public import LeanPool.SolaUnique.Library.Sobolev.DomainEmbedding.MeanPoincare
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import LeanPool.SolaUnique.Frozen.Sobolev.OneSobolev
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Critical Sobolev inequalities with the mean and at zero median

On a connected bounded Lipschitz domain `Ω ⊆ ℝⁿ`, `n ≥ 2`, `1 ≤ s < n`, `s* = ns/(n-s)`:
* `sobolev_sub_mean`: `‖u - (u)_Ω‖_{L^{s*}(Ω)} ≤ C ‖Du‖_{Lˢ(Ω)}`;
* `sobolev_zero_median`: if `|{u > 0}| ≤ |Ω|/2` and `|{u < 0}| ≤ |Ω|/2`, then
  `‖u‖_{L^{s*}(Ω)} ≤ C ‖Du‖_{Lˢ(Ω)}`.

For the first, `v = u - (u)_Ω · 1` (with `1 = oneSobolev Ω hb s`) has the gradient of `u` and zero
mean; the endpoint Sobolev embedding bounds `‖v‖_{L^{s*}}` by the `W^{1,s}` norm of `v`, which is
at most
`2 (‖v‖_{Lˢ} + ‖Dv‖_{Lˢ})` (`DC4_norm_le`), and the mean-zero Poincaré inequality bounds `‖v‖_{Lˢ}`.
For the second, on the half of `Ω` where `u` lies on the other side of `0` from `(u)_Ω`,
`|u - (u)_Ω| ≥ |(u)_Ω|` (`DC4_indicator_le`, `DC4_half_le_compl`), so
`|(u)_Ω| (|Ω|/2)^{1/s*} ≤ ‖u - (u)_Ω‖_{L^{s*}}`, and the triangle inequality concludes.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

section DC4Helpers

/-- The `W^{1,s}` norm is at most twice the sum of the value and gradient norms. -/
theorem DC4_norm_le {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ} [Fact (1 ≤ s)]
    (w : SobolevSpace Ω s) : ‖w‖ ≤ 2 * (‖w.value‖ + ‖w.grad‖) := by
  have hs : 1 ≤ s := Fact.out
  have hK := (WithLp.prod_lipschitzWith_toLp (ENNReal.ofReal s) _ _).dist_le_mul
    (WithLp.ofLp (w : WithLp (ENNReal.ofReal s)
      (Lp ℝ (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal s)
          (volume.restrict (Ω : Set (Fin n → ℝ)))))) 0
  rw [WithLp.toLp_ofLp, WithLp.toLp_zero, dist_zero_right, dist_zero_right, Prod.norm_def]
    at hK
  have h2 : (((2 : NNReal) ^ (1 / ENNReal.ofReal s).toReal : NNReal) : ℝ) ≤ 2 := by
    rw [NNReal.coe_rpow, NNReal.coe_ofNat, one_div, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by linarith)]
    exact Real.rpow_le_self_of_one_le (by norm_num) (inv_le_one_of_one_le₀ hs)
  calc ‖w‖ ≤ _ * max ‖w.value‖ ‖w.grad‖ := hK
    _ ≤ 2 * (‖w.value‖ + ‖w.grad‖) := by
      gcongr
      exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)

/-- If `|c| ≤ |f - c|` on a measurable set `A`, then `‖c‖ μ(A)^{1/q} ≤ ‖f - c‖_{L^q(μ)}`. -/
theorem DC4_indicator_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {q : ENNReal}
    (hq0 : q ≠ 0) (hqt : q ≠ ⊤) {f : α → ℝ} {c : ℝ} {A : Set α} (hA : MeasurableSet A)
    (hfc : ∀ x ∈ A, |c| ≤ |f x - c|) :
    ‖c‖ₑ * μ A ^ (1 / q.toReal) ≤ eLpNorm (fun x => f x - c) q μ := by
  rw [← eLpNorm_indicator_const hA.nullMeasurableSet hq0 hqt]
  refine eLpNorm_mono (aestronglyMeasurable_const.indicator hA) fun x => ?_
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, Real.norm_eq_abs]
    exact hfc x hx
  · rw [Set.indicator_of_notMem hx, norm_zero]
    exact norm_nonneg _

/-- If a measurable set has at most half the (finite) total mass, its complement has at least
half of it. -/
theorem DC4_half_le_compl {α : Type*} [MeasurableSpace α] {μ : Measure α} {B : Set α}
    (hB : MeasurableSet B) (hfin : μ Set.univ ≠ ⊤) (h : μ B ≤ μ Set.univ / 2) :
    μ Set.univ / 2 ≤ μ Bᶜ := by
  have hhalf : μ Set.univ / 2 ≠ ⊤ := ENNReal.div_ne_top hfin two_ne_zero
  refine (ENNReal.add_le_add_iff_left hhalf).1 ?_
  calc μ Set.univ / 2 + μ Set.univ / 2 = μ B + μ Bᶜ := by
        rw [ENNReal.add_halves, measure_add_measure_compl hB]
    _ ≤ μ Set.univ / 2 + μ Bᶜ := by gcongr

end DC4Helpers

/-- Sobolev–Poincaré with the mean on a connected bounded Lipschitz domain:
`‖u - (u)_Ω‖_{L^{s*}(Ω)} ≤ C(Ω, s) ‖Du‖_{Lˢ(Ω)}`. -/
theorem sobolev_sub_mean {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)]
    (hsn : s < (n : ℝ)) (hc : IsConnected (Ω : Set (Fin n → ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SobolevSpace Ω s,
      eLpNorm (fun x => u.value x - (volume.real (Ω : Set (Fin n → ℝ)))⁻¹ *
          ∫ y in (Ω : Set (Fin n → ℝ)), u.value y)
          (ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s))) (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
        ENNReal.ofReal C * eLpNorm (⇑u.grad) (ENNReal.ofReal s)
          (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  have hs1 : 1 ≤ s := Fact.out
  have h1s : (1 : ENNReal) ≤ ENNReal.ofReal s := by simpa using ENNReal.ofReal_le_ofReal hs1
  have hns : 0 < (n : ℝ) - s := by linarith
  have hsq : s ≤ (n : ℝ) * s / ((n : ℝ) - s) := by
    rw [le_div_iff₀ hns]
    nlinarith
  have : Fact (1 ≤ ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s))) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal (hs1.trans hsq)⟩
  obtain ⟨I, hI⟩ := exists_endpoint_embedding hn Ω hb hΩ s hsn
  obtain ⟨C₂, hC₂, hP⟩ := poincare_zero_mean_domain hn Ω hb hΩ s hsn hc
  have hfin : volume (Ω : Set (Fin n → ℝ)) < ⊤ := hb.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hfin.ne
  have hpos : 0 < volume.real (Ω : Set (Fin n → ℝ)) :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hc.nonempty).ne' hfin.ne
  refine ⟨(‖I‖ + 1) * (2 * (C₂ + 1)), by positivity, fun u => ?_⟩
  set m := (volume.real (Ω : Set (Fin n → ℝ)))⁻¹ *
    ∫ y in (Ω : Set (Fin n → ℝ)), u.value y with hm
  set v : SobolevSpace Ω s := u - m • oneSobolev Ω hb s with hv
  have hvv : v.value = u.value - m • (oneSobolev Ω hb s).value := rfl
  have hvg : v.grad = u.grad := by
    change u.grad - m • (oneSobolev Ω hb s).grad = u.grad
    rw [show (oneSobolev Ω hb s).grad = 0 from rfl, smul_zero, sub_zero]
  have hov : ⇑(oneSobolev Ω hb s).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun _ => (1 : ℝ) :=
    (memLp_const (1 : ℝ)).coeFn_toLp
  have hvae : ⇑v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => u.value x - m := by
    filter_upwards [Lp.coeFn_sub u.value (m • (oneSobolev Ω hb s).value),
      Lp.coeFn_smul m (oneSobolev Ω hb s).value, hov] with x h1 h2 h3
    rw [hvv, h1, Pi.sub_apply, h2, Pi.smul_apply, h3, smul_eq_mul, mul_one]
  have hui : Integrable (⇑u.value) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (Lp.memLp _).integrable h1s
  have hv0 : ∫ x in (Ω : Set (Fin n → ℝ)), v.value x = 0 := by
    rw [integral_congr_ae hvae, integral_sub hui (integrable_const m), setIntegral_const,
      smul_eq_mul, hm, mul_inv_cancel_left₀ hpos.ne', sub_self]
  -- the `Lˢ` part of `v`
  have hvL : ‖v.value‖ ≤ C₂ * ‖u.grad‖ := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (Lp.eLpNorm_ne_top _)) (hP v hv0)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₂.le, ← Lp.norm_def, ← Lp.norm_def,
      hvg] at h
  have hvW : ‖v‖ ≤ 2 * (C₂ + 1) * ‖u.grad‖ := by
    refine (DC4_norm_le v).trans ?_
    rw [hvg]
    nlinarith [norm_nonneg u.grad]
  have hIv : ‖I v‖ ≤ (‖I‖ + 1) * (2 * (C₂ + 1)) * ‖u.grad‖ := by
    calc ‖I v‖ ≤ ‖I‖ * ‖v‖ := I.le_opNorm v
      _ ≤ (‖I‖ + 1) * (2 * (C₂ + 1) * ‖u.grad‖) := by
          gcongr
          linarith
      _ = (‖I‖ + 1) * (2 * (C₂ + 1)) * ‖u.grad‖ := by ring
  calc eLpNorm (fun x => u.value x - m) (ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s)))
        (volume.restrict (Ω : Set (Fin n → ℝ)))
      = eLpNorm (⇑(I v)) (ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) := eLpNorm_congr_ae ((hI v).trans hvae).symm
    _ = ENNReal.ofReal ‖I v‖ := by rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    _ ≤ ENNReal.ofReal ((‖I‖ + 1) * (2 * (C₂ + 1)) * ‖u.grad‖) := ENNReal.ofReal_le_ofReal hIv
    _ = ENNReal.ofReal ((‖I‖ + 1) * (2 * (C₂ + 1))) * eLpNorm (⇑u.grad) (ENNReal.ofReal s)
          (volume.restrict (Ω : Set (Fin n → ℝ))) := by
        rw [ENNReal.ofReal_mul (by positivity), Lp.norm_def,
          ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]

/-- Critical Sobolev at zero median on a connected bounded Lipschitz domain: if
`|{u > 0}| ≤ |Ω|/2` and `|{u < 0}| ≤ |Ω|/2`, then `‖u‖_{L^{s*}(Ω)} ≤ C(Ω, s) ‖Du‖_{Lˢ(Ω)}`. -/
theorem sobolev_zero_median {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)]
    (hsn : s < (n : ℝ)) (hc : IsConnected (Ω : Set (Fin n → ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SobolevSpace Ω s,
      volume.restrict (Ω : Set (Fin n → ℝ)) {x | 0 < u.value x} ≤
          volume (Ω : Set (Fin n → ℝ)) / 2 →
      volume.restrict (Ω : Set (Fin n → ℝ)) {x | u.value x < 0} ≤
          volume (Ω : Set (Fin n → ℝ)) / 2 →
      eLpNorm (⇑u.value) (ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
        ENNReal.ofReal C * eLpNorm (⇑u.grad) (ENNReal.ofReal s)
          (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  obtain ⟨C, hC, hS⟩ := sobolev_sub_mean hn Ω hb hΩ s hsn hc
  refine ⟨3 * C, by positivity, fun u hupos huneg => ?_⟩
  have hs1 : 1 ≤ s := Fact.out
  have hns : 0 < (n : ℝ) - s := by linarith
  have hsq : s ≤ (n : ℝ) * s / ((n : ℝ) - s) := by
    rw [le_div_iff₀ hns]
    nlinarith
  set q := ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s)) with hq
  have hq1 : 1 ≤ q := by
    rw [hq, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hs1.trans hsq)
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hqt : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hr0 : 0 ≤ 1 / q.toReal := by positivity
  have hr1 : 1 / q.toReal ≤ 1 := by
    rw [hq, ENNReal.toReal_ofReal (by linarith)]
    exact (div_le_one (by linarith)).2 (by linarith)
  have hfin : volume (Ω : Set (Fin n → ℝ)) ≠ ⊤ := hb.measure_lt_top.ne
  have huniv : volume.restrict (Ω : Set (Fin n → ℝ)) Set.univ = volume (Ω : Set (Fin n → ℝ)) :=
    Measure.restrict_apply_univ _
  have hmeas : Measurable (⇑u.value) := (Lp.stronglyMeasurable _).measurable
  set m := (volume.real (Ω : Set (Fin n → ℝ)))⁻¹ *
    ∫ y in (Ω : Set (Fin n → ℝ)), u.value y with hm
  -- `|(u)_Ω| (|Ω|/2)^{1/q} ≤ ‖u - (u)_Ω‖_{L^q}`
  have key : ‖m‖ₑ * (volume (Ω : Set (Fin n → ℝ)) / 2) ^ (1 / q.toReal) ≤
      eLpNorm (fun x => u.value x - m) q (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    rcases lt_trichotomy m 0 with hm0 | hm0 | hm0
    · have hB : MeasurableSet {x | u.value x < 0} := measurableSet_lt hmeas measurable_const
      have hA : {x | u.value x < 0}ᶜ = {x | 0 ≤ u.value x} := by
        ext x
        simp
      have hhalf := DC4_half_le_compl hB (by rwa [huniv]) (by rwa [huniv])
      rw [huniv, hA] at hhalf
      refine le_trans ?_ (DC4_indicator_le hq0 hqt (hA ▸ hB.compl) fun x hx => ?_)
      · gcongr
      · have hx' : 0 ≤ u.value x := hx
        rw [abs_of_neg hm0, abs_of_nonneg (by linarith)]
        linarith
    · simp [hm0]
    · have hB : MeasurableSet {x | 0 < u.value x} := measurableSet_lt measurable_const hmeas
      have hA : {x | 0 < u.value x}ᶜ = {x | u.value x ≤ 0} := by
        ext x
        simp
      have hhalf := DC4_half_le_compl hB (by rwa [huniv]) (by rwa [huniv])
      rw [huniv, hA] at hhalf
      refine le_trans ?_ (DC4_indicator_le hq0 hqt (hA ▸ hB.compl) fun x hx => ?_)
      · gcongr
      · have hx' : u.value x ≤ 0 := hx
        rw [abs_of_pos hm0, abs_of_nonpos (by linarith)]
        linarith
  -- the constant part
  have hconst : eLpNorm (fun _ => m) q (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
      2 * eLpNorm (fun x => u.value x - m) q (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    rw [eLpNorm_const' m hq0 hqt, huniv]
    have h2 : (2 : ENNReal) ^ (1 / q.toReal) ≤ 2 := by
      simpa using ENNReal.rpow_le_rpow_of_exponent_le (x := (2 : ENNReal)) (by norm_num) hr1
    calc ‖m‖ₑ * volume (Ω : Set (Fin n → ℝ)) ^ (1 / q.toReal)
        = (2 : ENNReal) ^ (1 / q.toReal) *
            (‖m‖ₑ * (volume (Ω : Set (Fin n → ℝ)) / 2) ^ (1 / q.toReal)) := by
          rw [← mul_left_comm, ← ENNReal.mul_rpow_of_nonneg _ _ hr0,
            ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
      _ ≤ 2 * eLpNorm (fun x => u.value x - m) q (volume.restrict (Ω : Set (Fin n → ℝ))) := by
          gcongr
  have hsplit : ⇑u.value = (fun x => u.value x - m) + fun _ => m := by
    ext x
    simp
  calc eLpNorm (⇑u.value) q (volume.restrict (Ω : Set (Fin n → ℝ)))
      = eLpNorm ((fun x => u.value x - m) + fun _ => m) q
          (volume.restrict (Ω : Set (Fin n → ℝ))) := by rw [← hsplit]
    _ ≤ eLpNorm (fun x => u.value x - m) q (volume.restrict (Ω : Set (Fin n → ℝ))) +
          eLpNorm (fun _ => m) q (volume.restrict (Ω : Set (Fin n → ℝ))) := eLpNorm_add_le hq1
    _ ≤ eLpNorm (fun x => u.value x - m) q (volume.restrict (Ω : Set (Fin n → ℝ))) +
          2 * eLpNorm (fun x => u.value x - m) q (volume.restrict (Ω : Set (Fin n → ℝ))) := by
        gcongr
    _ = 3 * eLpNorm (fun x => u.value x - m) q (volume.restrict (Ω : Set (Fin n → ℝ))) := by
        ring
    _ ≤ 3 * (ENNReal.ofReal C * eLpNorm (⇑u.grad) (ENNReal.ofReal s)
          (volume.restrict (Ω : Set (Fin n → ℝ)))) := by
        gcongr
        exact hS u
    _ = ENNReal.ofReal (3 * C) * eLpNorm (⇑u.grad) (ENNReal.ofReal s)
          (volume.restrict (Ω : Set (Fin n → ℝ))) := by
        rw [ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
        norm_num

end PLaplace

end
