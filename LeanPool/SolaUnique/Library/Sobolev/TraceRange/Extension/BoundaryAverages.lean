/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import LeanPool.SolaUnique.Frozen.Sobolev.HasWeakGradient

/-!
# Averages with a boundary cutoff

Construct the averaged extension for Ahlfors-regular boundary data.
Differentiation and local Lipschitz estimates control the averages.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

open Set Metric
open scoped ENNReal NNReal

variable {n : ℕ}

/-- Ahlfors regularity of dimension `n - 1` of a finite measure carried by a compact set `B`. -/
structure DT9_Ahlfors (μ : Measure (Fin n → ℝ)) (B : Set (Fin n → ℝ)) (C c r₀ : ℝ) : Prop where
  isCompact : IsCompact B
  nonempty : B.Nonempty
  compl : μ Bᶜ = 0
  finite : IsFiniteMeasure μ
  C_nonneg : 0 ≤ C
  c_pos : 0 < c
  r₀_pos : 0 < r₀
  upper : ∀ x r, 0 < r → μ (closedBall x r) ≤ ENNReal.ofReal (C * r ^ (n - 1))
  lower : ∀ y ∈ B, ∀ r, 0 < r → r ≤ r₀ → ENNReal.ofReal (c * r ^ (n - 1)) ≤ μ (closedBall y r)

/-- The cutoff profile: `1` on `(-∞, 1]`, `0` on `[2, ∞)`, linear in between. -/
noncomputable def DT9_ψ (r : ℝ) : ℝ := max 0 (min 1 (2 - r))

theorem DT9_ψ_nonneg (r : ℝ) : 0 ≤ DT9_ψ r := le_max_left _ _

theorem DT9_ψ_le_one (r : ℝ) : DT9_ψ r ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem DT9_ψ_continuous : Continuous DT9_ψ :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_id))

theorem DT9_ψ_eq_one {r : ℝ} (hr : r ≤ 1) : DT9_ψ r = 1 := by
  unfold DT9_ψ
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem DT9_ψ_eq_zero {r : ℝ} (hr : 2 ≤ r) : DT9_ψ r = 0 := by
  unfold DT9_ψ
  exact max_eq_left (min_le_of_right_le (by linarith))

theorem DT9_ψ_lip (r r' : ℝ) : |DT9_ψ r - DT9_ψ r'| ≤ |r - r'| := by
  unfold DT9_ψ
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), sub_sub_sub_cancel_left, abs_sub_comm]

/-- The weighted average of `β` around `x` at scale `h`. -/
noncomputable def DT9_av (μ : Measure (Fin n → ℝ)) (β : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (h : ℝ) : ℝ :=
  (∫ y, β y * DT9_ψ (dist x y / h) ∂μ) / ∫ y, DT9_ψ (dist x y / h) ∂μ

/-- The averages along a continuous positive scale function are continuous. -/
theorem DT9_av_continuous {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ]
    {β : (Fin n → ℝ) → ℝ} (hβ : Integrable β μ) {H : (Fin n → ℝ) → ℝ} (hH : Continuous H)
    (hHpos : ∀ x, 0 < H x) (hm : ∀ x, 0 < ∫ y, DT9_ψ (dist x y / H x) ∂μ) :
    Continuous fun x => DT9_av μ β x (H x) := by
  have hcont : ∀ y, Continuous fun x => DT9_ψ (dist x y / H x) := fun y =>
    DT9_ψ_continuous.comp ((continuous_id.dist continuous_const).div hH fun x => (hHpos x).ne')
  have hmeas : ∀ x, Continuous fun y => DT9_ψ (dist x y / H x) := fun x =>
    DT9_ψ_continuous.comp ((continuous_const.dist continuous_id).div_const _)
  have h1 : Continuous fun x => ∫ y, β y * DT9_ψ (dist x y / H x) ∂μ := by
    refine continuous_of_dominated (bound := fun y => ‖β y‖) (fun x => ?_) (fun x => ?_)
      hβ.norm ?_
    · exact hβ.aestronglyMeasurable.mul (hmeas x).aestronglyMeasurable
    · refine Eventually.of_forall fun y => ?_
      rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [Real.norm_of_nonneg (DT9_ψ_nonneg _)]
      exact DT9_ψ_le_one _
    · exact Eventually.of_forall fun y => continuous_const.mul (hcont y)
  have h2 : Continuous fun x => ∫ y, DT9_ψ (dist x y / H x) ∂μ := by
    refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) (fun x => ?_) (fun x => ?_)
      (integrable_const 1) ?_
    · exact (hmeas x).aestronglyMeasurable
    · refine Eventually.of_forall fun y => ?_
      rw [Real.norm_of_nonneg (DT9_ψ_nonneg _)]
      exact DT9_ψ_le_one _
    · exact Eventually.of_forall hcont
  exact h1.div h2 fun x => (hm x).ne'

theorem DT9_ψ_integrable (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] (x : Fin n → ℝ)
    (h : ℝ) : Integrable (fun y => DT9_ψ (dist x y / h)) μ := by
  refine Integrable.of_bound (C := 1)
    (DT9_ψ_continuous.comp ((continuous_const.dist continuous_id).div_const _)).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (DT9_ψ_nonneg _)]
  exact DT9_ψ_le_one _

/-- The weight dominates the indicator of the ball of radius `h`. -/
theorem DT9_measureReal_le_mass (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ]
    (x : Fin n → ℝ) {h : ℝ} (hh : 0 < h) :
    μ.real (closedBall x h) ≤ ∫ y, DT9_ψ (dist x y / h) ∂μ := by
  rw [← integral_indicator_one measurableSet_closedBall]
  refine integral_mono (integrable_indicator_iff measurableSet_closedBall |>.2
    (integrable_const _).integrableOn) (DT9_ψ_integrable μ x h) fun y => ?_
  by_cases hy : y ∈ closedBall x h
  · rw [indicator_of_mem hy, Pi.one_apply, DT9_ψ_eq_one]
    rw [mem_closedBall, dist_comm] at hy
    exact (div_le_one hh).2 hy
  · rw [indicator_of_notMem hy]
    exact DT9_ψ_nonneg _

/-- The weight vanishes off the ball of radius `2 h`. -/
theorem DT9_ψ_eq_zero_of_notMem {x y : Fin n → ℝ} {h : ℝ} (hh : 0 < h)
    (hy : y ∉ closedBall x (2 * h)) : DT9_ψ (dist x y / h) = 0 := by
  refine DT9_ψ_eq_zero ?_
  rw [mem_closedBall, not_le, dist_comm] at hy
  rw [le_div_iff₀ hh]
  linarith

/-- The distance of the average at a point from the value there, by the ball averages. -/
theorem DT9_av_sub_le {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] {β : (Fin n → ℝ) → ℝ}
    (hβ : Integrable β μ) (y : Fin n → ℝ) {s : ℝ} (hs : 0 < s)
    (hpos : 0 < μ (closedBall y s)) :
    ‖DT9_av μ β y s - β y‖ₑ ≤
      (∫⁻ z in closedBall y (2 * s), ‖β z - β y‖ₑ ∂μ) / μ (closedBall y s) := by
  set w : (Fin n → ℝ) → ℝ := fun z => DT9_ψ (dist y z / s) with hw
  have hwi : Integrable w μ := DT9_ψ_integrable μ y s
  set m : ℝ := ∫ z, w z ∂μ with hm
  have hmle : μ.real (closedBall y s) ≤ m := DT9_measureReal_le_mass μ y hs
  have hreal : 0 < μ.real (closedBall y s) :=
    ENNReal.toReal_pos hpos.ne' (measure_ne_top μ _)
  have hm0 : 0 < m := hreal.trans_le hmle
  have hβw : Integrable (fun z => β z * w z) μ := by
    refine hβ.mul_bdd (c := 1) hwi.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (DT9_ψ_nonneg _)]
    exact DT9_ψ_le_one _
  have heq : DT9_av μ β y s - β y = (∫ z, (β z - β y) * w z ∂μ) / m := by
    have h1 : ∫ z, (β z - β y) * w z ∂μ = ∫ z, β z * w z ∂μ - β y * m := by
      simp_rw [sub_mul]
      rw [integral_sub hβw (hwi.const_mul _), integral_const_mul]
    rw [h1, DT9_av, sub_div, mul_div_assoc, div_self hm0.ne', mul_one]
  rw [heq, eNorm_eq_nnNorm, nnNorm_div, ENNReal.coe_div (nnNorm_ne_zero_iff.2 hm0.ne'),
    ← eNorm_eq_nnNorm, ← eNorm_eq_nnNorm, Real.eNorm_of_nonneg hm0.le]
  have hnum : ‖∫ z, (β z - β y) * w z ∂μ‖ₑ ≤
      ∫⁻ z in closedBall y (2 * s), ‖β z - β y‖ₑ ∂μ := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← lintegral_indicator measurableSet_closedBall]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ closedBall y (2 * s)
    · rw [indicator_of_mem hz, eNorm_mul]
      refine mul_le_of_le_one_right' ?_
      rw [Real.eNorm_of_nonneg (DT9_ψ_nonneg _)]
      exact ENNReal.ofReal_le_one.2 (DT9_ψ_le_one _)
    · rw [indicator_of_notMem hz, hw]
      simp only
      rw [DT9_ψ_eq_zero_of_notMem hs hz, mul_zero, eNorm_zero]
  have hden : μ (closedBall y s) ≤ ENNReal.ofReal m := by
    rw [← ofReal_measureReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hmle
  exact (ENNReal.div_le_div_right hnum _).trans (ENNReal.div_le_div_left hden _)

/-- Lebesgue points: the averages at the scales `s k → 0` converge to `β` `μ`-a.e. -/
theorem DT9_lebesgue {μ : Measure (Fin n → ℝ)} {B : Set (Fin n → ℝ)} {C c r₀ : ℝ}
    (hA : DT9_Ahlfors μ B C c r₀) {β : (Fin n → ℝ) → ℝ} (hβ : Integrable β μ)
    {s : ℕ → ℝ} (hs : ∀ k, 0 < s k) (hs0 : Tendsto s atTop (𝓝 0)) :
    ∀ᵐ y ∂μ, Tendsto (fun k => DT9_av μ β y (s k)) atTop (𝓝 (β y)) := by
  have := hA.finite
  have hv :=(Besicovitch.vitaliFamily μ).ae_tendsto_lintegral_eNorm_sub_div
    hβ.locallyIntegrable
  have hB : ∀ᵐ y ∂μ, y ∈ B := ae_iff.2 hA.compl
  filter_upwards [hv, hB] with y hy hyB
  have hr : Tendsto (fun k => 2 * s k) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hs0.const_mul 2,
      Eventually.of_forall fun k => ?_⟩
    have := hs k
    change 0 < 2 * s k
    positivity
  have hQ : Tendsto (fun k => (∫⁻ z in closedBall y (2 * s k), ‖β z - β y‖ₑ ∂μ) /
      μ (closedBall y (2 * s k))) atTop (𝓝 0) :=
    hy.comp ((Besicovitch.tendsto_filterAt μ y).comp hr)
  set K : ℝ≥0∞ := ENNReal.ofReal (C * 2 ^ (n - 1) / c) with hK
  have hQK : Tendsto (fun k => (∫⁻ z in closedBall y (2 * s k), ‖β z - β y‖ₑ ∂μ) /
      μ (closedBall y (2 * s k)) * K) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hQ (Or.inr ENNReal.ofReal_ne_top)
  have hbound : ∀ᶠ k in atTop, ‖DT9_av μ β y (s k) - β y‖ₑ ≤
      (∫⁻ z in closedBall y (2 * s k), ‖β z - β y‖ₑ ∂μ) /
        μ (closedBall y (2 * s k)) * K := by
    filter_upwards [hs0.eventually (Iic_mem_nhds hA.r₀_pos)] with k hk
    have hsk := hs k
    have hlow := hA.lower y hyB (s k) hsk hk
    have hlow0 : 0 < μ (closedBall y (s k)) :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.2 (mul_pos hA.c_pos (pow_pos hsk _))) hlow
    have hup := hA.upper y (2 * s k) (by positivity)
    have h0 : μ (closedBall y (2 * s k)) ≠ 0 :=
      (lt_of_lt_of_le hlow0 (measure_mono (closedBall_subset_closedBall
        (by linarith)))).ne'
    have ht : μ (closedBall y (2 * s k)) ≠ ⊤ := measure_ne_top μ _
    refine (DT9_av_sub_le hβ y hsk hlow0).trans ?_
    calc (∫⁻ z in closedBall y (2 * s k), ‖β z - β y‖ₑ ∂μ) / μ (closedBall y (s k))
        = ((∫⁻ z in closedBall y (2 * s k), ‖β z - β y‖ₑ ∂μ) / μ (closedBall y (2 * s k))) *
            (μ (closedBall y (2 * s k)) / μ (closedBall y (s k))) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
            ← mul_assoc (μ (closedBall y (2 * s k)))⁻¹, ENNReal.inv_mul_cancel h0 ht, one_mul]
      _ ≤ _ := by
        gcongr
        calc μ (closedBall y (2 * s k)) / μ (closedBall y (s k))
            ≤ ENNReal.ofReal (C * (2 * s k) ^ (n - 1)) /
                ENNReal.ofReal (c * s k ^ (n - 1)) := ENNReal.div_le_div hup hlow
          _ = K := by
            rw [← ENNReal.ofReal_div_of_pos (mul_pos hA.c_pos (pow_pos hsk _)), hK]
            congr 1
            rw [mul_pow]
            field_simp
  have hen : Tendsto (fun k => ‖DT9_av μ β y (s k) - β y‖ₑ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hQK
      (Eventually.of_forall fun k => bot_le) hbound
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hen).congr fun k => ?_
  simp only [Function.comp_apply, eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm]

/-- A function locally Lipschitz on `Ω` has its line derivatives along the coordinate directions
as weak gradient on `Ω`. -/
theorem DT9_hasWeakGradient_of_locLip {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hloc : LocallyLipschitzOn (Ω : Set (Fin n → ℝ)) f) :
    HasWeakGradient Ω f (fun x i => lineDeriv ℝ f x (Pi.single i 1)) := by
  intro i φ hφ hφc hφs
  set e : Fin n → ℝ := Pi.single i 1 with he
  set K := tsupport φ with hK
  have hKc : IsCompact K := hφc
  obtain ⟨δ, hδ, hδs⟩ := hKc.exists_cthickening_subset_open Ω.isOpen hφs
  have hLc : IsCompact (cthickening δ K) := hKc.cthickening
  have hLn : ∀ x ∈ K, cthickening δ K ∈ 𝓝 x := fun x hx =>
    mem_nhdsSet_iff_forall.1 (cthickening_mem_nhdsSet K hδ) x hx
  obtain ⟨Kg, hKg⟩ := (hloc.mono hδs).exists_lipschitzOnWith_of_compact hLc
  obtain ⟨F, hF, hFg⟩ := hKg.extend_real
  obtain ⟨Cφ, hφL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφc hφ (by simp)
  have hφdiff : ∀ x, DifferentiableAt ℝ φ x := fun x => hφ.differentiable (by simp) x
  have hlφ : ∀ x, lineDeriv ℝ φ x (-e) = -fderiv ℝ φ x e := fun x => by
    rw [(hφdiff x).lineDeriv_eq_fderiv, map_neg]
  have hIBP := hF.integral_lineDeriv_mul_eq (μ := volume) hφL hφc e
  have hpt : ∀ x ∈ K, lineDeriv ℝ f x e = lineDeriv ℝ F x e := fun x hx =>
    Filter.EventuallyEq.lineDeriv_eq
      (show f =ᶠ[𝓝 x] F from Filter.mem_of_superset (hLn x hx) fun y hy => hFg hy)
  have hφ0 : ∀ x, x ∉ (Ω : Set (Fin n → ℝ)) → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hφs h)
  have hdφ0 : ∀ x, x ∉ K → fderiv ℝ φ x e = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ φ x e)
      fun h => hx (tsupport_fderiv_apply_subset ℝ e h)
  have hval : ∀ x, f x * fderiv ℝ φ x e = F x * fderiv ℝ φ x e := by
    intro x
    by_cases hxK : x ∈ K
    · rw [show f x = F x from hFg (self_subset_cthickening K hxK)]
    · rw [hdφ0 x hxK, mul_zero, mul_zero]
  have hgrad : ∀ x, lineDeriv ℝ f x e * φ x = lineDeriv ℝ F x e * φ x := by
    intro x
    by_cases hxK : x ∈ K
    · rw [hpt x hxK]
    · rw [image_eq_zero_of_notMem_tsupport hxK, mul_zero, mul_zero]
  have hdφc : Continuous fun x => fderiv ℝ φ x e :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hI1 : Integrable (fun x => F x * fderiv ℝ φ x e) volume := by
    refine (hF.continuous.mul hdφc).integrable_of_hasCompactSupport ?_
    exact (hφc.fderiv_apply (𝕜 := ℝ) e).mul_left
  have hI2 : Integrable (fun x => lineDeriv ℝ F x e * φ x) volume :=
    (hφ.continuous.integrable_of_hasCompactSupport hφc).bdd_mul
      (aestronglyMeasurable_lineDeriv hF.continuous volume)
      (Eventually.of_forall fun x => norm_lineDeriv_le_of_lipschitz ℝ hF)
  refine ⟨?_, ?_, ?_⟩
  · exact (hI1.integrableOn).congr_fun (fun x _ => (hval x).symm) Ω.isOpen.measurableSet
  · exact (hI2.integrableOn).congr_fun (fun x _ => (hgrad x).symm) Ω.isOpen.measurableSet
  · have h1 : ∫ x in (Ω : Set (Fin n → ℝ)), f x * fderiv ℝ φ x e =
        ∫ x, F x * fderiv ℝ φ x e := by
      rw [setIntegral_congr_fun Ω.isOpen.measurableSet (fun x _ => hval x)]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hdφ0 x (fun h => hx (hφs h)), mul_zero]
    have h2 : ∫ x in (Ω : Set (Fin n → ℝ)), lineDeriv ℝ f x e * φ x =
        ∫ x, lineDeriv ℝ F x e * φ x := by
      rw [setIntegral_congr_fun Ω.isOpen.measurableSet (fun x _ => hgrad x)]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hφ0 x hx, mul_zero]
    have h3 : ∫ x, lineDeriv ℝ F x e * φ x = -∫ x, F x * fderiv ℝ φ x e := by
      rw [hIBP, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hlφ]
      ring
    rw [h1, h2, h3, neg_neg]

/-- The difference of two normalized weighted averages whose weights are carried by `S` and
differ by at most `ε` is controlled by the oscillation of `β` on `S`. -/
theorem DT9_weights {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] {β : (Fin n → ℝ) → ℝ}
    (hβ : Integrable β μ) {w w' : (Fin n → ℝ) → ℝ} (hw : Integrable w μ)
    (hw' : Integrable w' μ) {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) {ε : ℝ}
    (hw'0 : ∀ y, 0 ≤ w' y) (hwS : ∀ y, |w y| ≤ S.indicator 1 y)
    (hw'S : ∀ y, w' y ≤ S.indicator 1 y) (hdiff : ∀ y, |w y - w' y| ≤ ε * S.indicator 1 y)
    (hm : 0 < ∫ y, w y ∂μ) (hm' : 0 < ∫ y, w' y ∂μ) :
    ‖(∫ y, β y * w y ∂μ) / (∫ y, w y ∂μ) - (∫ y, β y * w' y ∂μ) / (∫ y, w' y ∂μ)‖ₑ * μ S ≤
      ENNReal.ofReal (ε * (1 / ∫ y, w y ∂μ + μ.real S / ((∫ y, w y ∂μ) * ∫ y, w' y ∂μ))) *
        ∫⁻ z in S, ∫⁻ y in S, ‖β y - β z‖ₑ ∂μ ∂μ := by
  set m := ∫ y, w y ∂μ with hmdef
  set m' := ∫ y, w' y ∂μ with hm'def
  set Λ := ε * (1 / m + μ.real S / (m * m')) with hΛ
  have hind : Integrable (S.indicator (1 : (Fin n → ℝ) → ℝ)) μ :=
    (integrable_indicator_iff hS).2 (integrable_const _).integrableOn
  have hmm : |m - m'| ≤ ε * μ.real S := by
    rw [hmdef, hm'def, ← integral_sub hw hw']
    calc |∫ y, (w y - w' y) ∂μ| ≤ ∫ y, |w y - w' y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ y, ε * S.indicator 1 y ∂μ :=
          integral_mono (hw.sub hw').abs (hind.const_mul ε) hdiff
      _ = ε * μ.real S := by rw [integral_const_mul, integral_indicator_one hS]
  have hpt : ∀ y, |w y / m - w' y / m'| ≤ Λ * S.indicator 1 y := by
    intro y
    have e : w y / m - w' y / m' = (w y - w' y) / m + w' y * ((m' - m) / (m * m')) := by
      field_simp
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos hm, abs_mul, abs_of_nonneg (hw'0 y), abs_div,
      abs_of_pos (mul_pos hm hm')]
    calc |w y - w' y| / m + w' y * (|m' - m| / (m * m'))
        ≤ ε * S.indicator 1 y / m + S.indicator 1 y * (ε * μ.real S / (m * m')) := by
          gcongr
          · exact hdiff y
          · exact (hw'0 y).trans (hw'S y)
          · exact hw'S y
          · rw [abs_sub_comm]; exact hmm
      _ = Λ * S.indicator 1 y := by rw [hΛ]; ring
  have key : ∀ a : ℝ, ‖(∫ y, β y * w y ∂μ) / m - (∫ y, β y * w' y ∂μ) / m'‖ₑ ≤
      ENNReal.ofReal Λ * ∫⁻ y in S, ‖β y - a‖ₑ ∂μ := by
    intro a
    have hβw : Integrable (fun y => β y * w y) μ :=
      hβ.mul_bdd (c := 1) hw.aestronglyMeasurable (Eventually.of_forall fun y =>
        (Real.norm_eq_abs _ ▸ hwS y).trans (indicator_le_self' (fun _ _ => zero_le_one) y))
    have hβw' : Integrable (fun y => β y * w' y) μ :=
      hβ.mul_bdd (c := 1) hw'.aestronglyMeasurable (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (hw'0 y)]
        exact (hw'S y).trans (indicator_le_self' (fun _ _ => zero_le_one) y))
    have e : (∫ y, β y * w y ∂μ) / m - (∫ y, β y * w' y ∂μ) / m' =
        ∫ y, (β y - a) * (w y / m - w' y / m') ∂μ := by
      have hf : (fun y => (β y - a) * (w y / m - w' y / m')) = fun y =>
          (β y * w y) * m⁻¹ - (β y * w' y) * m'⁻¹ - (a * m⁻¹ * w y - a * m'⁻¹ * w' y) := by
        funext y
        ring
      have i1 : Integrable (fun y => β y * w y * m⁻¹ - β y * w' y * m'⁻¹) μ :=
        (hβw.mul_const _).sub (hβw'.mul_const _)
      have i2 : Integrable (fun y => a * m⁻¹ * w y - a * m'⁻¹ * w' y) μ :=
        (hw.const_mul _).sub (hw'.const_mul _)
      rw [hf, integral_sub i1 i2,
        integral_sub (hβw.mul_const _) (hβw'.mul_const _),
        integral_sub (hw.const_mul _) (hw'.const_mul _), integral_mul_const, integral_mul_const,
        integral_const_mul, integral_const_mul, ← hmdef, ← hm'def, mul_assoc, mul_assoc,
        inv_mul_cancel₀ hm.ne', inv_mul_cancel₀ hm'.ne', sub_self, sub_zero, div_eq_mul_inv,
        div_eq_mul_inv]
    rw [e]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hS]
    refine lintegral_mono fun y => ?_
    rw [eNorm_mul]
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, mul_comm]
      refine mul_le_mul_left ?_ _
      have := hpt y
      rw [indicator_of_mem hy, Pi.one_apply, mul_one] at this
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal this
    · have := hpt y
      rw [indicator_of_notMem hy, mul_zero, abs_nonpos_iff] at this
      rw [indicator_of_notMem hy, this, eNorm_zero]
      simp
  calc ‖(∫ y, β y * w y ∂μ) / m - (∫ y, β y * w' y ∂μ) / m'‖ₑ * μ S
      = ∫⁻ z in S, ‖(∫ y, β y * w y ∂μ) / m - (∫ y, β y * w' y ∂μ) / m'‖ₑ ∂μ := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ z in S, ENNReal.ofReal Λ * ∫⁻ y in S, ‖β y - β z‖ₑ ∂μ ∂μ :=
        lintegral_mono fun z => key (β z)
    _ = ENNReal.ofReal Λ * ∫⁻ z in S, ∫⁻ y in S, ‖β y - β z‖ₑ ∂μ ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The scale `max (2 dist(x, B)) s`. -/
noncomputable def DT9_H (B : Set (Fin n → ℝ)) (s : ℝ) (x : Fin n → ℝ) : ℝ :=
  max (2 * infDist x B) s

theorem DT9_H_lip (B : Set (Fin n → ℝ)) (s : ℝ) (x x' : Fin n → ℝ) :
    |DT9_H B s x - DT9_H B s x'| ≤ 2 * dist x x' := by
  unfold DT9_H
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_two]
  gcongr
  have := (lipschitz_infDist_pt B).dist_le_mul x x'
  simpa [Real.dist_eq] using this

theorem DT9_H_continuous (B : Set (Fin n → ℝ)) (s : ℝ) : Continuous (DT9_H B s) :=
  (continuous_const.mul (continuous_infDist_pt B)).max continuous_const

/-- The lower mass bound at scales above twice the distance to `B`. -/
theorem DT9_mass_lower {μ : Measure (Fin n → ℝ)} {B : Set (Fin n → ℝ)} {C c r₀ : ℝ}
    (hA : DT9_Ahlfors μ B C c r₀) {Hm : ℝ} (hHm : 0 < Hm) {x : Fin n → ℝ} {h : ℝ}
    (h0 : 0 < h) (hh : h ≤ Hm) (hxh : 2 * infDist x B ≤ h) :
    ENNReal.ofReal (c * (min (1 / 2) (r₀ / Hm) * h) ^ (n - 1)) ≤ μ (closedBall x h) := by
  obtain ⟨y₀, hy₀, hdist⟩ := hA.isCompact.exists_infDist_eq_dist hA.nonempty x
  set κ := min (1 / 2 : ℝ) (r₀ / Hm) with hκ
  have hκ0 : 0 < κ := lt_min (by norm_num) (div_pos hA.r₀_pos hHm)
  have hκ1 : κ ≤ 1 / 2 := min_le_left _ _
  have hκ2 : κ ≤ r₀ / Hm := min_le_right _ _
  have hr : 0 < κ * h := mul_pos hκ0 h0
  have hr₀ : κ * h ≤ r₀ := by
    calc κ * h ≤ r₀ / Hm * h := mul_le_mul_of_nonneg_right hκ2 h0.le
      _ ≤ r₀ / Hm * Hm := mul_le_mul_of_nonneg_left hh (div_pos hA.r₀_pos hHm).le
      _ = r₀ := div_mul_cancel₀ _ hHm.ne'
  refine (hA.lower y₀ hy₀ _ hr hr₀).trans (measure_mono fun z hz => ?_)
  rw [mem_closedBall] at hz ⊢
  calc dist z x ≤ dist z y₀ + dist y₀ x := dist_triangle _ _ _
    _ ≤ κ * h + h / 2 := by
        rw [dist_comm y₀ x, ← hdist]
        linarith
    _ ≤ h := by nlinarith

/-- The extension at the scale `DT9_H B s`. -/
noncomputable def DT9_G (μ : Measure (Fin n → ℝ)) (B : Set (Fin n → ℝ)) (β : (Fin n → ℝ) → ℝ)
    (s : ℝ) (x : Fin n → ℝ) : ℝ :=
  DT9_av μ β x (DT9_H B s x)

/-- The pointwise Lipschitz estimate of the extension: near `x`, with `h = DT9_H B s x`,
`|G x' - G x| ≤ K d / (h ((κ h / 2)^(n-1))^2) ∫∫_{S×S} |β y - β z|`, `S = closedBall x (4h)`. -/
theorem DT9_lip_pt {μ : Measure (Fin n → ℝ)} {B : Set (Fin n → ℝ)} {C c r₀ : ℝ}
    (hA : DT9_Ahlfors μ B C c r₀) {β : (Fin n → ℝ) → ℝ} (hβ : Integrable β μ) {s Hm : ℝ}
    (hHm : 0 < Hm) {x x' : Fin n → ℝ} (hx : 0 < DT9_H B s x) (hxH : DT9_H B s x ≤ Hm)
    (hd : dist x x' ≤ DT9_H B s x / 4) :
    ‖DT9_G μ B β s x' - DT9_G μ B β s x‖ₑ ≤
      ENNReal.ofReal (32 * (1 + C * 16 ^ (n - 1) / (c * min (1 / 2) (r₀ / (2 * Hm)) ^ (n - 1))) /
          (c * min (1 / 2) (r₀ / (2 * Hm)) ^ (n - 1)) ^ 2 * dist x x' /
          (DT9_H B s x * ((DT9_H B s x / 4) ^ (n - 1)) ^ 2)) *
        ∫⁻ z in closedBall x (4 * DT9_H B s x),
          ∫⁻ y in closedBall x (4 * DT9_H B s x), ‖β y - β z‖ₑ ∂μ ∂μ := by
  have hfin := hA.finite
  set h := DT9_H B s x with hh
  set h' := DT9_H B s x' with hh'
  set d := dist x x' with hdd
  set S := closedBall x (4 * h) with hS
  set κ := min (1 / 2 : ℝ) (r₀ / (2 * Hm)) with hκ
  set c₁ := c * κ ^ (n - 1) with hc₁
  have hκ0 : 0 < κ := lt_min (by norm_num) (div_pos hA.r₀_pos (by positivity))
  have hc₁0 : 0 < c₁ := mul_pos hA.c_pos (pow_pos hκ0 _)
  have hd0 : 0 ≤ d := dist_nonneg
  have hhh' : |h - h'| ≤ 2 * d := DT9_H_lip B s x x'
  have hh'lo : h / 2 ≤ h' := by
    have := (abs_le.1 hhh').2
    linarith
  have hh'hi : h' ≤ 3 * h / 2 := by
    have := (abs_le.1 hhh').1
    linarith
  have hh'0 : 0 < h' := by linarith
  -- weights
  set w : (Fin n → ℝ) → ℝ := fun y => DT9_ψ (dist x' y / h') with hw
  set w' : (Fin n → ℝ) → ℝ := fun y => DT9_ψ (dist x y / h) with hw'
  have hwS : ∀ y, |w y| ≤ S.indicator 1 y := by
    intro y
    rw [abs_of_nonneg (DT9_ψ_nonneg _)]
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, Pi.one_apply]
      exact DT9_ψ_le_one _
    · rw [indicator_of_notMem hy]
      refine (DT9_ψ_eq_zero_of_notMem hh'0 fun hy' => hy ?_).le
      rw [mem_closedBall] at hy' ⊢
      calc dist y x ≤ dist y x' + dist x' x := dist_triangle _ _ _
        _ ≤ 2 * h' + d := by rw [dist_comm x' x]; linarith
        _ ≤ 4 * h := by linarith
  have hw'S : ∀ y, w' y ≤ S.indicator 1 y := by
    intro y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, Pi.one_apply]
      exact DT9_ψ_le_one _
    · rw [indicator_of_notMem hy]
      refine (DT9_ψ_eq_zero_of_notMem hx fun hy' => hy ?_).le
      rw [mem_closedBall] at hy' ⊢
      linarith
  have hdiff : ∀ y, |w y - w' y| ≤ 32 * d / h * S.indicator 1 y := by
    intro y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, Pi.one_apply, mul_one]
      refine (DT9_ψ_lip _ _).trans ?_
      have hyx : dist x y ≤ 4 * h := by rw [dist_comm]; exact hy
      have e : dist x' y / h' - dist x y / h =
          ((dist x' y - dist x y) * h + dist x y * (h - h')) / (h' * h) := by
        field_simp
        ring
      rw [e, abs_div, abs_of_pos (mul_pos hh'0 hx), div_le_div_iff₀ (mul_pos hh'0 hx) hx]
      have h1 : |dist x' y - dist x y| ≤ d := by
        rw [hdd, dist_comm x x']
        exact abs_dist_sub_le _ _ _
      calc |(dist x' y - dist x y) * h + dist x y * (h - h')| * h
          ≤ (d * h + 4 * h * (2 * d)) * h := by
            gcongr
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_pos hx, abs_of_nonneg dist_nonneg]
            gcongr
        _ ≤ 32 * d * (h' * h) := by
            have : 32 * d * (h / 2 * h) ≤ 32 * d * (h' * h) := by gcongr
            nlinarith [this, mul_nonneg hd0 (sq_nonneg h)]
    · rw [indicator_of_notMem hy, mul_zero, hw, hw']
      simp only
      have h1 : DT9_ψ (dist x' y / h') = 0 := by
        have := hwS y
        rw [indicator_of_notMem hy, abs_nonpos_iff] at this
        exact this
      rw [h1, DT9_ψ_eq_zero_of_notMem hx fun hy' => hy ?_, sub_zero, abs_zero]
      rw [mem_closedBall] at hy' ⊢
      linarith
  -- masses
  have hlow : ∀ z : Fin n → ℝ, ∀ r, 0 < r → r ≤ 2 * Hm → 2 * infDist z B ≤ r →
      c₁ * (r / 2) ^ (n - 1) ≤ μ.real (closedBall z r) := by
    intro z r hr hrH hzr
    have := DT9_mass_lower hA (by positivity : 0 < 2 * Hm) hr hrH hzr
    rw [← ofReal_measureReal (measure_ne_top μ _)] at this
    have h2 := (ENNReal.ofReal_le_ofReal_iff measureReal_nonneg).1 this
    refine le_trans ?_ h2
    rw [hc₁, mul_assoc, ← mul_pow]
    gcongr
    all_goals first | exact hA.c_pos.le | linarith
  set t := (h / 4) ^ (n - 1) with ht
  have ht0 : 0 < t := pow_pos (by positivity) _
  set ℓ := c₁ * t with hℓ
  have hℓ0 : 0 < ℓ := mul_pos hc₁0 ht0
  have hm : ℓ ≤ ∫ y, w y ∂μ := by
    refine le_trans ?_ ((hlow x' h' hh'0 (by linarith) (le_max_left _ _)).trans
      (DT9_measureReal_le_mass μ x' hh'0))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hc₁0.le
  have hm' : ℓ ≤ ∫ y, w' y ∂μ := by
    refine le_trans ?_ ((hlow x h hx (by linarith) (le_max_left _ _)).trans
      (DT9_measureReal_le_mass μ x hx))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hc₁0.le
  have hSlo : ℓ ≤ μ.real S := by
    refine le_trans ?_ ((hlow x h hx (by linarith) (le_max_left _ _)).trans
      (measureReal_mono (closedBall_subset_closedBall (by linarith))))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hc₁0.le
  have hSup : μ.real S ≤ C * 16 ^ (n - 1) * t := by
    have h1 := hA.upper x (4 * h) (by positivity)
    have e : C * (4 * h) ^ (n - 1) = C * 16 ^ (n - 1) * t := by
      rw [ht, mul_assoc, ← mul_pow]
      ring_nf
    rw [e] at h1
    exact ENNReal.toReal_le_of_le_ofReal (by have := hA.C_nonneg; positivity) h1
  have hW := DT9_weights hβ (DT9_ψ_integrable μ x' h') (DT9_ψ_integrable μ x h)
    measurableSet_closedBall (fun y => DT9_ψ_nonneg _) hwS hw'S hdiff
    (hℓ0.trans_le hm) (hℓ0.trans_le hm')
  set J := ∫⁻ z in closedBall x (4 * h), ∫⁻ y in closedBall x (4 * h), ‖β y - β z‖ₑ ∂μ ∂μ
    with hJ
  set Λ := 32 * d / h * (1 / (∫ y, w y ∂μ) + μ.real S / ((∫ y, w y ∂μ) * ∫ y, w' y ∂μ))
    with hΛ
  have hSlo' : ENNReal.ofReal ℓ ≤ μ S := by
    rw [← ofReal_measureReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hSlo
  have hstep : ‖DT9_G μ B β s x' - DT9_G μ B β s x‖ₑ ≤ ENNReal.ofReal (Λ / ℓ) * J := by
    have h1 : ‖DT9_G μ B β s x' - DT9_G μ B β s x‖ₑ * ENNReal.ofReal ℓ ≤
        ENNReal.ofReal Λ * J := (mul_le_mul_of_nonneg_left hSlo' bot_le).trans hW
    calc ‖DT9_G μ B β s x' - DT9_G μ B β s x‖ₑ ≤ ENNReal.ofReal Λ * J / ENNReal.ofReal ℓ :=
          (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hℓ0).ne')
            (Or.inl ENNReal.ofReal_ne_top)).2 h1
      _ = ENNReal.ofReal (Λ / ℓ) * J := by
          rw [ENNReal.ofReal_div_of_pos hℓ0, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
  refine hstep.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le)
  -- the real inequality for the coefficient
  have hmpos : 0 < ∫ y, w y ∂μ := hℓ0.trans_le hm
  have hm'pos : 0 < ∫ y, w' y ∂μ := hℓ0.trans_le hm'
  have hΛle : Λ ≤ 32 * d / h * (1 / ℓ + C * 16 ^ (n - 1) * t / (ℓ * ℓ)) := by
    have h1 : 1 / (∫ y, w y ∂μ) ≤ 1 / ℓ := one_div_le_one_div_of_le hℓ0 hm
    have h2 : μ.real S / ((∫ y, w y ∂μ) * ∫ y, w' y ∂μ) ≤ C * 16 ^ (n - 1) * t / (ℓ * ℓ) :=
      div_le_div₀ (by have := hA.C_nonneg; positivity) hSup (mul_pos hℓ0 hℓ0)
        (mul_le_mul hm hm' hℓ0.le hmpos.le)
    rw [hΛ]
    exact mul_le_mul_of_nonneg_left (add_le_add h1 h2)
      (div_nonneg (mul_nonneg (by norm_num) hd0) hx.le)
  calc Λ / ℓ ≤ 32 * d / h * (1 / ℓ + C * 16 ^ (n - 1) * t / (ℓ * ℓ)) / ℓ :=
        div_le_div_of_nonneg_right hΛle hℓ0.le
    _ = 32 * (1 + C * 16 ^ (n - 1) / c₁) / c₁ ^ 2 * d / (h * t ^ 2) := by
        rw [hℓ]
        field_simp

end PLaplace
