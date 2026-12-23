/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Uniqueness.Sharp.Step2

import LeanPool.SolaUnique.Paper.Prelim.Ramps.Spec
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
import LeanPool.SolaUnique.Library.Common.Potential.WeakGradientProduct
import LeanPool.SolaUnique.Library.Classical.SobolevDual.Full
import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Dual
import LeanPool.SolaUnique.Library.DMOP.Products.Ball
import LeanPool.SolaUnique.Library.Sobolev.Product.Global
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-!
# Cutoff and integral identities for recovery by sharp truncations
-/

open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction ContDiff

namespace PLaplace.Paper.lem_sharp

private theorem truncation_gradient {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] {u : (Fin n → ℝ) → ℝ} {Du : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : MemSobolev Ω 1 le_rfl u Du) {k : ℝ} (hk : 0 < k) (v : SobolevSpace Ω p)
    (hv : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x)) :
    (fun x => WithLp.ofLp (v.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => if |u x| < k then Du x else 0 := by
  have huLoc : MemSobolevLoc Ω 1 le_rfl u Du :=
    ⟨fun _ _ hVΩ => P2_memLp_restrict hu.1 hVΩ,
      fun _ _ hVΩ => P2_memLp_restrict hu.2.1 hVΩ, hu.2.2⟩
  have hvLoc := memSobolevLoc_of_sobolevSpace Fact.out v
  have hvTrunc : MemSobolevLoc Ω p Fact.out (fun x => trunc k hk (u x))
      (fun x => WithLp.ofLp (v.grad x)) :=
    ⟨fun V hV hVΩ => (hvLoc.1 V hV hVΩ).ae_eq
        (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVΩ) hv),
      hvLoc.2.1, hasWeakGradient_congr_ae hvLoc.2.2 hv (EventuallyEq.refl _ _)⟩
  exact weakGradient_ae_eq_of_memLpLoc hvTrunc (trunc_locJet le_rfl k hk huLoc)

private theorem pairing_norm {n : ℕ} {P : Problem} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (A : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    ∃ F : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ,
      ‖F‖ ≤ ‖A‖ ∧
      ∀ φ : ↥(P.testSubmodule Ω p),
        Integrable (fun x => dot (WithLp.ofLp (A x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        F φ = ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (WithLp.ofLp (A x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) := by
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  let q := p / (p - 1)
  have hc : q.HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have : ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal p) := hc.ennrealOfReal
  have : Fact (1 ≤ q) := ⟨hc.lt.le⟩
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hc.lt.le⟩
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp.le⟩
  let iN : NormedAddCommGroup ↥(P.testSubmodule Ω p) := inferInstance
  let iS : NormedSpace ℝ ↥(P.testSubmodule Ω p) := inferInstance
  let D := (DMOP.DL2_gradCLM Ω p).comp (P.testSubmodule Ω p).subtypeL
  let F := ((innerSL ℝ).lpPairing m (ENNReal.ofReal q) (ENNReal.ofReal p) A).comp D
  have hF (φ : ↥(P.testSubmodule Ω p)) : F φ =
      ∫ x, inner ℝ (A x) ((φ : SobolevSpace Ω p).grad x) ∂m := by
    change (innerSL ℝ).lpPairing m (ENNReal.ofReal q) (ENNReal.ofReal p) A
      ((φ : SobolevSpace Ω p).grad) = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    rfl
  refine ⟨F, ?_, ?_⟩
  · refine @ContinuousLinearMap.opNorm_le_bound ℝ ℝ ↥(P.testSubmodule Ω p) ℝ
      iN.toSeminormedAddCommGroup _ _ _ iS _ (RingHom.id ℝ) F ‖A‖ (norm_nonneg A) ?_
    intro φ
    let G := (φ : SobolevSpace Ω p).grad
    rw [hF]
    have hprod := (Lp.memLp A).norm.integrable_mul (Lp.memLp G).norm
    have hH := integral_mul_norm_le_Lp_mul_Lq hc (Lp.memLp A) (Lp.memLp G)
    have hA' : (∫ x, ‖A x‖ ^ q ∂m) ^ (1 / q) = ‖A‖ := by
      rw [integral_Lp_norm_rpow, one_div, Real.rpow_rpow_inv (norm_nonneg _) hc.pos.ne']
    have hG' : (∫ x, ‖G x‖ ^ p ∂m) ^ (1 / p) = ‖G‖ := by
      rw [integral_Lp_norm_rpow, one_div, Real.rpow_rpow_inv (norm_nonneg _) (zero_lt_one.trans
          hp).ne']
    rw [hA', hG'] at hH
    have hi : ‖∫ x, inner ℝ (A x) (G x) ∂m‖ ≤ ∫ x, ‖A x‖ * ‖G x‖ ∂m :=
      norm_integral_le_of_norm_le hprod (ae_of_all _ fun x => norm_inner_le_norm (A x) (G x))
    have hg : ‖G‖ ≤ ‖φ‖ := WithLp.norm_snd_le _ (φ : SobolevSpace Ω p).val
    exact (hi.trans hH).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg _))
  · intro φ
    have heq (x : Fin n → ℝ) : inner ℝ (A x) ((φ : SobolevSpace Ω p).grad x) =
        dot (WithLp.ofLp (A x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) := by
      rw [← DMOP.DL2_inner_toLp, WithLp.toLp_ofLp]
    exact ⟨(N3_integrable_inner A (φ : SobolevSpace Ω p).grad).congr (ae_of_all _ heq),
      (hF φ).trans (integral_congr_ae (ae_of_all _ heq))⟩

private theorem tail_lp_norm {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {m : Measure X} {p : ℝ} (hp : 0 < p) {u : X → ℝ} (hu : AEMeasurable u m)
    {A : X → E} (hA : MemLp A (ENNReal.ofReal p) m) :
    Tendsto (fun k : ℝ => lpNorm ({x | k ≤ |u x|}.indicator A) (ENNReal.ofReal p) m)
      atTop (𝓝 0) := by
  have hm (k : ℝ) : MemLp ({x | k ≤ |u x|}.indicator A) (ENNReal.ofReal p) m :=
    MemLp.indicator ((continuous_abs.measurable.comp_aemeasurable hu).nullMeasurable
      measurableSet_Ici) hA
  have he (k : ℝ) : lpNorm ({x | k ≤ |u x|}.indicator A) (ENNReal.ofReal p) m =
      (eLpNorm ({x | k ≤ |u x|}.indicator A) (ENNReal.ofReal p) m).toReal :=
    toReal_eLpNorm.symm
  simp only [he]
  refine (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ?_
  rw [tendsto_iff_seq_tendsto]
  intro k hk
  apply DMOP.DF4_tendsto_eLpNorm_of_dominated hp _ (fun j => (hm (k j)).aestronglyMeasurable)
    (fun x => ‖A x‖) hA.norm
  · intro j
    exact ae_of_all _ fun x => norm_indicator_le_norm_self A x
  · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [hk.eventually (eventually_gt_atTop |u x|)] with j hj
    exact (indicator_of_notMem (s := {y : X | k j ≤ |u y|}) (not_le_of_gt hj) A).symm

private theorem cutoff_lipschitz (k h : ℝ) (hk : 0 < k) (hh : 0 < h) :
    ∃ K : NNReal, LipschitzWith K (evenCutoff k h hk hh) := by
  let c : NNReal := ⟨h⁻¹, inv_nonneg.mpr hh.le⟩
  have hd : LipschitzWith c (fun t : ℝ => t / h) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hh, div_eq_mul_inv]
    exact (mul_comm _ _).le
  have hs : LipschitzWith 1 (fun t : ℝ => t - k) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, sub_sub_sub_cancel_right]
  have hr : LipschitzWith (c * 1) (ramp k h hh) :=
    (hd.comp (hs.max_const 0)).const_min 1
  have hl := hr.comp (LipschitzWith.id.neg : LipschitzWith 1 (fun t : ℝ => -t))
  exact ⟨_, ((LipschitzWith.const (1 : ℝ)).sub hr).sub hl⟩

private theorem cutoff_bounds (k h : ℝ) (hk : 0 < k) (hh : 0 < h) (t : ℝ) :
    0 ≤ evenCutoff k h hk hh t ∧ evenCutoff k h hk hh t ≤ 1 := by
  have hr (a : ℝ) : 0 ≤ ramp k h hh a ∧ ramp k h hh a ≤ 1 :=
    ⟨le_min zero_le_one (div_nonneg (le_max_right _ _) hh.le), min_le_left _ _⟩
  have hz : ramp k h hh t = 0 ∨ ramp k h hh (-t) = 0 := by
    have hR := (ramp_spec k h hh).1
    by_cases ht : t ≤ k
    · exact Or.inl (hR _ ht)
    · exact Or.inr (hR _ (by linarith))
  rcases hz with hz | hz
  · rw [evenCutoff, hz, sub_zero]
    exact ⟨sub_nonneg.mpr (hr _).2, sub_le_self _ (hr _).1⟩
  · rw [evenCutoff, hz, sub_zero]
    exact ⟨sub_nonneg.mpr (hr _).2, sub_le_self _ (hr _).1⟩

private noncomputable def cutoffKernel (k : ℝ) (hk : 0 < k) (h t : ℝ) : ℝ :=
  if hh : 0 < h then evenCutoff k h hk hh t else 0

private theorem cutoff_kernel_continuous (k : ℝ) (hk : 0 < k) (h : ℝ) :
    Continuous (cutoffKernel k hk h) := by
  by_cases hh : 0 < h
  · obtain ⟨_, hLip⟩ := cutoff_lipschitz k h hk hh
    rw [show cutoffKernel k hk h = evenCutoff k h hk hh from funext fun _ => dite_eq_left hh]
    exact hLip.continuous
  · rw [show cutoffKernel k hk h = fun _ => 0 from funext fun _ => dite_eq_right hh]
    exact continuous_const

private theorem cutoff_kernel_abs_le (k : ℝ) (hk : 0 < k) (h t : ℝ) :
    |cutoffKernel k hk h t| ≤ 1 := by
  by_cases hh : 0 < h
  · obtain ⟨h0, h1⟩ := cutoff_bounds k h hk hh t
    simpa only [cutoffKernel, dite_eq_left hh, abs_of_nonneg h0] using h1
  · simp [cutoffKernel, hh]

private theorem cutoff_kernel_eventually (k : ℝ) (hk : 0 < k) {t : ℝ} (ht : |t| ≠ k) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), cutoffKernel k hk h t = if |t| < k then 1 else 0 := by
  have hpos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  rcases ht.lt_or_gt with hlt | hgt
  · filter_upwards [hpos] with h hh
    rw [cutoffKernel, dite_eq_left hh, ite_eq_left hlt, (evenCutoff_spec k h hk hh).2.1 _ hlt.le]
  · have hb : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < |t| - k :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hgt))
    filter_upwards [hpos, hb] with h hh h'
    rw [cutoffKernel, dite_eq_left hh, ite_eq_right hgt.not_gt]
    exact (evenCutoff_spec k h hk hh).2.2.1 t (by linarith)

private theorem cutoff_slope {k h t : ℝ} (hk : 0 < k) (hh : 0 < h)
    (ht₁ : |t| ≠ k) (ht₂ : |t| ≠ k + h) :
    deriv (evenCutoff k h hk hh) t =
      (if k < -t ∧ -t < k + h then h⁻¹ else 0) -
        (if k < t ∧ t < k + h then h⁻¹ else 0) := by
  have hspec := evenCutoff_spec k h hk hh
  by_cases ht : |t| < k
  · have hnear : ∀ᶠ y in 𝓝 t, |y| < k :=
      continuous_abs.continuousAt.eventually (gt_mem_nhds ht)
    have hfun : evenCutoff k h hk hh =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
      hnear.mono fun y hy => hspec.2.1 y hy.le
    rw [hfun.deriv_eq, deriv_const]
    have hn := abs_lt.1 ht
    simp [show ¬ k < -t by linarith, show ¬ k < t by linarith]
  · by_cases ht' : k + h < |t|
    · have hnear : ∀ᶠ y in 𝓝 t, k + h < |y| :=
        continuous_abs.continuousAt.eventually (lt_mem_nhds ht')
      have hfun : evenCutoff k h hk hh =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
        hnear.mono fun y hy => hspec.2.2.1 y hy.le
      rw [hfun.deriv_eq, deriv_const]
      by_cases hsign : 0 ≤ t
      · rw [abs_of_nonneg hsign] at ht'
        simp [show ¬ k < -t by linarith, ht'.not_gt]
      · rw [abs_of_neg (lt_of_not_ge hsign)] at ht'
        simp [show ¬ k < t by linarith, ht'.not_gt]
    · have hlo : k < |t| := lt_of_le_of_ne (le_of_not_gt ht) (Ne.symm ht₁)
      have hhi : |t| < k + h := lt_of_le_of_ne (le_of_not_gt ht') ht₂
      by_cases hsign : 0 ≤ t
      · rw [abs_of_nonneg hsign] at hlo hhi
        rw [(hspec.2.2.2.1 t hlo hhi).deriv, ite_eq_right (by intro h'; linarith [h'.1]),
          ite_eq_left ⟨hlo, hhi⟩, zero_sub, one_div]
      · rw [abs_of_neg (lt_of_not_ge hsign)] at hlo hhi
        rw [(hspec.2.2.2.2 t hlo hhi).deriv, ite_eq_left ⟨hlo, hhi⟩,
          ite_eq_right (by intro h'; linarith [h'.1]), sub_zero, one_div]

private theorem cutoff_mul_limit {X : Type*} [MeasurableSpace X] {m : Measure X}
    {u g : X → ℝ} {k : ℝ} (hk : 0 < k) (hlevel : m {x | |u x| = k} = 0) :
    ∀ᵐ x ∂m, Tendsto (fun h => cutoffKernel k hk h (u x) * g x)
      (𝓝[>] (0 : ℝ)) (𝓝 ({x | |u x| < k}.indicator g x)) := by
  have hne : ∀ᵐ x ∂m, |u x| ≠ k := ae_iff.2 (by simpa only [not_not] using hlevel)
  filter_upwards [hne] with x hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [cutoff_kernel_eventually k hk hx] with h hh
  rw [hh]
  by_cases hu : |u x| < k <;> simp [hu]

private theorem cutoff_integral_limit {X : Type*} [MeasurableSpace X] {m : Measure X}
    {u g : X → ℝ} {k : ℝ} (hk : 0 < k) (hU : AEMeasurable u m) (hg : Integrable g m)
    (hlevel : m {x | |u x| = k} = 0) :
    Tendsto (fun h => ∫ x, cutoffKernel k hk h (u x) * g x ∂m)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in {x | |u x| < k}, g x ∂m)) := by
  have hA : NullMeasurableSet {x | |u x| < k} m :=
    (continuous_abs.measurable.comp_aemeasurable hU).nullMeasurable measurableSet_Iio
  rw [← integral_indicator₀ hA]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖)
    (Eventually.of_forall fun h => ((cutoff_kernel_continuous k hk h).comp_aestronglyMeasurable
      hU.aestronglyMeasurable).mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun h => ae_of_all _ fun x => ?_) hg.norm (cutoff_mul_limit hk hlevel)
  rw [norm_mul, Real.norm_eq_abs (cutoffKernel k hk h (u x))]
  exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_kernel_abs_le k hk h (u x))

private theorem ambient_c1 {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {φ : (Fin n → ℝ) → ℝ}
    (hφ : IsC1OnClosure Ω φ) :
    ∃ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 ψ ∧
      EqOn ψ φ (closure (Ω : Set (Fin n → ℝ))) ∧
      EqOn (fderiv ℝ ψ) (fderiv ℝ φ) Ω := by
  obtain ⟨O, hO, hΩO, hφO⟩ := hφ
  obtain ⟨χ, hχ, _, hχO, _, U, hU, hΩU, _, hχ1⟩ :=
    exists_smooth_cutoff_eq_one hO hΩb.isCompact_closure hΩO
  let ψ := fun x => χ x * φ x
  have heq : EqOn ψ φ U := fun x hx => by dsimp [ψ]; rw [hχ1 x hx, one_mul]
  refine ⟨ψ, contDiff_iff_contDiffAt.2 fun x => ?_, heq.mono hΩU, fun x hx => ?_⟩
  · by_cases hx : x ∈ O
    · have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
      exact hχ1.contDiffAt.mul (hφO.contDiffAt (hO.mem_nhds hx))
    · have hnot : x ∉ tsupport χ := fun ht => hx (hχO ht)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (f := χ)).isOpen_compl.mem_nhds hnot] with y hy
      exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hy) _
  · exact (heq.eventuallyEq_of_mem (hU.mem_nhds (hΩU (subset_closure hx)))).fderiv_eq

private theorem smooth_test_data {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {φ : (Fin n → ℝ) → ℝ}
    (hφ : IsC1OnClosure Ω φ) :
    let m := volume.restrict (Ω : Set (Fin n → ℝ))
    let Dφ := fun x i => fderiv ℝ φ x (Pi.single i 1)
    MemSobolev Ω 1 le_rfl φ Dφ ∧ MemLp φ ⊤ m ∧ MemLp Dφ ⊤ m ∧
      ∃ (φM : ↥(P.carrier Ω) →ᵇ ℝ) (φΩ : Ω →ᵇ ℝ),
        (∀ x, φM x = φ x) ∧ (∀ x, φΩ x = φ x) := by
  intro m Dφ
  have : IsFiniteMeasure m := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  obtain ⟨ψ, hψ, hψφ, hD⟩ := ambient_c1 Ω hΩb hφ
  let Dψ := fun x i => fderiv ℝ ψ x (Pi.single i 1)
  have hc : Continuous Dψ :=
    continuous_pi fun i => (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hv : ψ =ᵐ[m] φ := (ae_restrict_mem Ω.isOpen.measurableSet).mono
    fun x hx => hψφ (subset_closure hx)
  have hg : Dψ =ᵐ[m] Dφ := (ae_restrict_mem Ω.isOpen.measurableSet).mono
    fun x hx => funext fun _ => congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L _) (hD hx)
  obtain ⟨C, hC⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hψ.continuous.continuousOn
  obtain ⟨K, hK⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  have hvBdd : MemLp φ ⊤ m :=
    (memLp_top_of_bound hψ.continuous.aestronglyMeasurable C
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => hC x (subset_closure hx))).ae_eq hv
  have hgBdd : MemLp Dφ ⊤ m :=
    (memLp_top_of_bound hc.aestronglyMeasurable K
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => hK x (subset_closure hx))).ae_eq hg
  have hψw : HasWeakGradient Ω ψ Dψ := by
    have H := hasWeakGradient_mul_test
      (u := fun _ => (1 : ℝ)) (G := fun _ => 0)
      (fun L hL _ => integrableOn_const hL.measure_lt_top.ne)
      (fun L hL _ => integrableOn_const hL.measure_lt_top.ne)
      (memSobolev_const Ω hΩb le_rfl 1).2.2 hψ
    simpa only [one_mul, mul_one, Pi.zero_apply, mul_zero, zero_add, Dψ] using H
  refine ⟨⟨hvBdd.mono_exponent le_top, hgBdd.mono_exponent le_top,
    hasWeakGradient_congr_ae hψw hv hg⟩, hvBdd, hgBdd, ?_⟩
  have hcM : ∀ x : ↥(P.carrier Ω), (x : Fin n → ℝ) ∈ closure (Ω : Set (Fin n → ℝ)) := by
    cases P
    · exact fun x => subset_closure x.property
    · exact fun x => x.property
  let φM := BoundedContinuousFunction.mkOfBound
    ⟨fun x : ↥(P.carrier Ω) => ψ x, hψ.continuous.comp continuous_subtype_val⟩ (C + C)
    (fun x y => (dist_le_norm_add_norm _ _).trans (add_le_add (hC x (hcM x)) (hC y (hcM y))))
  let φΩ := BoundedContinuousFunction.mkOfBound
    ⟨fun x : Ω => ψ x, hψ.continuous.comp continuous_subtype_val⟩ (C + C)
    (fun x y => (dist_le_norm_add_norm _ _).trans
      (add_le_add (hC x (subset_closure x.property)) (hC y (subset_closure y.property))))
  exact ⟨φM, φΩ, fun x => hψφ (hcM x), fun x => hψφ (subset_closure x.property)⟩

private theorem gradient_of_representative {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] {u : (Fin n → ℝ) → ℝ} {Du : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : MemSobolev Ω 1 le_rfl u Du) (w : SobolevSpace Ω p)
    (hw : w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u) :
    (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] Du := by
  have hv := memSobolevLoc_of_sobolevSpace Fact.out w
  have hv' : MemSobolevLoc Ω p Fact.out u (fun x => WithLp.ofLp (w.grad x)) :=
    ⟨fun V hV hVΩ => (hv.1 V hV hVΩ).ae_eq
        (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVΩ) hw),
      hv.2.1, hasWeakGradient_congr_ae hv.2.2 hw (EventuallyEq.refl _ _)⟩
  exact weakGradient_ae_eq_of_memLpLoc (hr' := le_rfl) hv'
    ⟨fun _ _ hVΩ => P2_memLp_restrict hu.1 hVΩ,
      fun _ _ hVΩ => P2_memLp_restrict hu.2.1 hVΩ, hu.2.2⟩

private theorem cutoff_gradient {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)]
    {u φ : (Fin n → ℝ) → ℝ} {Du Dφ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : MemSobolev Ω 1 le_rfl u Du) (hφ : MemSobolev Ω 1 le_rfl φ Dφ)
    (hφBdd : MemLp φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    {k h : ℝ} (hk : 0 < k) (hh : 0 < h) (w : SobolevSpace Ω p)
    (hw : w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => evenCutoff k h hk hh (u x) * φ x) :
    (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => evenCutoff k h hk hh (u x) • Dφ x +
        φ x • (deriv (evenCutoff k h hk hh) (u x) • Du x) := by
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure m := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  obtain ⟨_, hLip⟩ := cutoff_lipschitz k h hk hh
  have hχBdd : MemLp (evenCutoff k h hk hh ∘ u) ⊤ m := by
    refine memLp_top_of_bound (hLip.continuous.comp_aestronglyMeasurable hu.1.aestronglyMeasurable)
      1 (ae_of_all _ fun x => ?_)
    obtain ⟨h0, h1⟩ := cutoff_bounds k h hk hh (u x)
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg h0] using h1
  have hχ := lipschitz_comp_jet le_rfl hu hLip (hχBdd.mono_exponent le_top)
  exact gradient_of_representative (bounded_mul_jet le_rfl hχ hφ hχBdd hφBdd).1 w hw

private theorem cutoff_deriv_smul {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {u : (Fin n → ℝ) → ℝ} {Du : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : MemSobolev Ω 1 le_rfl u Du) {k h : ℝ} (hk : 0 < k) (hh : 0 < h) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      deriv (evenCutoff k h hk hh) (u x) • Du x =
        ((if k < -u x ∧ -u x < k + h then h⁻¹ else 0) -
          (if k < u x ∧ u x < k + h then h⁻¹ else 0)) • Du x := by
  let E : Set ℝ := {k, -k, k + h, -(k + h)}
  have hE : volume E = 0 := (by simp [E] : E.Finite).measure_zero _
  have huLoc : MemSobolevLoc Ω 1 le_rfl u Du :=
    ⟨fun _ _ hVΩ => P2_memLp_restrict hu.1 hVΩ,
      fun _ _ hVΩ => P2_memLp_restrict hu.2.1 hVΩ, hu.2.2⟩
  filter_upwards [grad_zero_on_null_preimage le_rfl huLoc hE] with x hx
  by_cases hmem : u x ∈ E
  · rw [hx hmem, smul_zero, smul_zero]
  · have hn₁ : |u x| ≠ k := fun he => hmem (by
      rcases (abs_eq hk.le).1 he with he | he <;> simp [E, he])
    have hn₂ : |u x| ≠ k + h := fun he => hmem (by
      rcases (abs_eq (add_nonneg hk.le hh.le)).1 he with he | he <;> simp [E, he])
    rw [cutoff_slope hk hh hn₁ hn₂]

private theorem strip_average_eq {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    {u φ ρ : (Fin n → ℝ) → ℝ} (ψ : Ω →ᵇ ℝ) (hψ : ∀ x, ψ x = φ x)
    (σ k h : ℝ) :
    lem_slicing.stripAverage (lem_slicing.domainVolume Ω)
        (fun x : Ω => σ * u x) (fun x => ψ x * ρ x) k h =
      h⁻¹ * ∫ x in {x | k < σ * u x ∧ σ * u x < k + h}, φ x * ρ x
        ∂(volume.restrict (Ω : Set (Fin n → ℝ))) := by
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  have hpres : MeasurePreserving (Subtype.val : Ω → Fin n → ℝ) (lem_slicing.domainVolume Ω) m :=
    ⟨measurable_subtype_coe, map_comap_subtype_coe Ω.isOpen.measurableSet volume⟩
  have he := hpres.setIntegral_preimage_emb (MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet)
    (fun x => φ x * ρ x) {x | k < σ * u x ∧ σ * u x < k + h}
  rw [lem_slicing.stripAverage]
  simp_rw [hψ]
  change ((∫ x in (Subtype.val : Ω → Fin n → ℝ) ⁻¹'
    {x | k < σ * u x ∧ σ * u x < k + h}, φ x * ρ x ∂lem_slicing.domainVolume Ω) / h) = _
  rw [he, div_eq_mul_inv, mul_comm]

private theorem cutoff_test_flux {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {A Du Dφ : (Fin n → ℝ) → (Fin n → ℝ)} {u φ : (Fin n → ℝ) → ℝ}
    (hu : MemSobolev Ω 1 le_rfl u Du)
    (hφBdd : MemLp φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hAD : Integrable (fun x => dot (A x) (Dφ x)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hAG : ∀ t > 0, IntegrableOn (fun x => dot (A x) (Du x)) {x | |u x| < t}
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    {p : ℝ} [Fact (1 ≤ p)] {k h : ℝ} (hk : 0 < k) (hh : 0 < h) (w : SobolevSpace Ω p)
    (hw : (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => evenCutoff k h hk hh (u x) • Dφ x +
        φ x • (deriv (evenCutoff k h hk hh) (u x) • Du x)) :
    let m := volume.restrict (Ω : Set (Fin n → ℝ))
    let Sp := {x | k < u x ∧ u x < k + h}
    let Sm := {x | k < -u x ∧ -u x < k + h}
    ∫ x, dot (A x) (WithLp.ofLp (w.grad x)) ∂m =
      (∫ x, evenCutoff k h hk hh (u x) * dot (A x) (Dφ x) ∂m) +
        h⁻¹ * (∫ x in Sm, φ x * dot (A x) (Du x) ∂m) -
        h⁻¹ * ∫ x in Sp, φ x * dot (A x) (Du x) ∂m := by
  classical
  intro m Sp Sm
  let r := fun x => φ x * dot (A x) (Du x)
  have hUm := hu.1.aestronglyMeasurable.aemeasurable
  have hpmeas : NullMeasurableSet Sp m := hUm.nullMeasurable measurableSet_Ioo
  have hmmeas : NullMeasurableSet Sm m :=
    (continuous_neg.measurable.comp_aemeasurable hUm).nullMeasurable measurableSet_Ioo
  have hrint : IntegrableOn r {x | |u x| < k + h} m :=
    memLp_one_iff_integrable.1
      ((hφBdd.mono_measure Measure.restrict_le_self).mul
        (memLp_one_iff_integrable.2 (hAG _ (add_pos hk hh))))
  have hSp : Sp ⊆ {x | |u x| < k + h} := by
    intro x hx
    exact (abs_of_pos (hk.trans hx.1)).trans_lt hx.2
  have hSm : Sm ⊆ {x | |u x| < k + h} := by
    intro x hx
    have hu0 : u x < 0 := by linarith [hx.1]
    exact (abs_of_neg hu0).trans_lt hx.2
  have hIp := (integrable_indicator_iff₀ hpmeas).2 (hrint.mono_set hSp)
  have hIm := (integrable_indicator_iff₀ hmmeas).2 (hrint.mono_set hSm)
  have hc : Integrable (fun x => evenCutoff k h hk hh (u x) * dot (A x) (Dφ x)) m := by
    have hχ : AEStronglyMeasurable (fun x => evenCutoff k h hk hh (u x)) m :=
      (cutoff_lipschitz k h hk hh).choose_spec.continuous.comp_aestronglyMeasurable
        hu.1.aestronglyMeasurable
    exact hAD.bdd_mul hχ (ae_of_all _ fun x => by
      obtain ⟨h0, h1⟩ := cutoff_bounds k h hk hh (u x)
      simpa only [Real.norm_eq_abs, abs_of_nonneg h0] using h1)
  have he : (fun x => dot (A x) (WithLp.ofLp (w.grad x))) =ᵐ[m]
      (fun x => evenCutoff k h hk hh (u x) * dot (A x) (Dφ x) +
        h⁻¹ * Sm.indicator r x - h⁻¹ * Sp.indicator r x) := by
    filter_upwards [hw, cutoff_deriv_smul hu hk hh] with x hx hd
    rw [hx, hd, dot_add_right, dot_smul, dot_smul, dot_smul]
    simp only [Sm, Sp, r, indicator_apply, mem_ofPred_eq]
    split_ifs <;> ring
  have hi₀ := hc.add (hIm.const_mul h⁻¹)
  have he₁ := integral_sub hi₀ (hIp.const_mul h⁻¹)
  have he₂ := integral_add hc (hIm.const_mul h⁻¹)
  change (∫ x, evenCutoff k h hk hh (u x) * dot (A x) (Dφ x) +
      h⁻¹ * Sm.indicator r x - h⁻¹ * Sp.indicator r x ∂m) =
    (∫ x, evenCutoff k h hk hh (u x) * dot (A x) (Dφ x) + h⁻¹ * Sm.indicator r x ∂m) -
      ∫ x, h⁻¹ * Sp.indicator r x ∂m at he₁
  rw [integral_congr_ae he, he₁, he₂, integral_const_mul, integral_const_mul,
    integral_indicator₀ hmmeas, integral_indicator₀ hpmeas]

private theorem signed_cutoff_limit {X : Type*} [MeasurableSpace X] {m : SignedMeasure X}
    {u g : X → ℝ} {k : ℝ} (hk : 0 < k) (hu : AEMeasurable u m.totalVariation)
    (hg : m.Integrable g) (hlevel : m.totalVariation {x | |u x| = k} = 0) :
    Tendsto (fun h => ∫ᵛ x, cutoffKernel k hk h (u x) * g x ∂<•m)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ᵛ x, g x ∂<•m.restrict
        (toMeasurable m.totalVariation {x | |u x| < k}))) := by
  have hv := m.totalVariation_eq_variation
  have he : (∫ᵛ x, g x ∂<•m.restrict (toMeasurable m.totalVariation {x | |u x| < k})) =
      ∫ᵛ x, {x | |u x| < k}.indicator g x ∂<•m := by
    rw [← VectorMeasure.integral_indicator (measurableSet_toMeasurable _ _)]
    apply VectorMeasure.integral_congr_ae
    rw [← hv]
    have hs : NullMeasurableSet {x | |u x| < k} m.totalVariation :=
      (continuous_abs.measurable.comp_aemeasurable hu).nullMeasurable measurableSet_Iio
    filter_upwards [hs.toMeasurable_ae_eq] with x hx
    by_cases h : |u x| < k
    · rw [indicator_of_mem (Eq.mpr hx h), indicator_of_mem (show x ∈ {y | |u y| < k} from h)]
    · rw [indicator_of_notMem (fun hh => h (Eq.mp hx hh)),
        indicator_of_notMem (show x ∉ {y | |u y| < k} from h)]
  rw [he]
  have hg' : Integrable g m.variation := hg
  rw [hv] at hu hlevel
  refine VectorMeasure.tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖)
    (Eventually.of_forall fun h => ((cutoff_kernel_continuous k hk h).comp_aestronglyMeasurable
      hu.aestronglyMeasurable).mul hg'.aestronglyMeasurable)
    (Eventually.of_forall fun h => ae_of_all _ fun x => ?_) hg'.norm (cutoff_mul_limit hk hlevel)
  rw [norm_mul, Real.norm_eq_abs (cutoffKernel k hk h (u x))]
  exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_kernel_abs_le k hk h (u x))

end PLaplace.Paper.lem_sharp
