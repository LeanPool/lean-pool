/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

import all LeanPool.SolaUnique.Library.Sobolev.TraceRange.Extension.BoundaryAverages
import all LeanPool.SolaUnique.Library.Sobolev.TraceRange.Extension.SobolevBounds
public import LeanPool.SolaUnique.Library.Common.WeakGradient
public import LeanPool.SolaUnique.Library.Sobolev.Trace.Defs
public import LeanPool.SolaUnique.Library.Sobolev.TraceRange.Extension.BoundaryAverages

/-!
# Identifying the trace of the averaged extension

Construct Sobolev approximants from the boundary averages and use
convergence at the boundary to identify the trace.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

open Set Metric
open scoped ENNReal NNReal

variable {n : ℕ}

/-- The analytic core: the averaged extensions `G s` at scale `max (2 dist(x, ∂Ω)) s`. -/
theorem DT9_core (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {μ : Measure (Fin n → ℝ)} {C c r₀ : ℝ}
    (hA : DT9_Ahlfors μ (frontier (Ω : Set (Fin n → ℝ))) C c r₀)
    {p : ℝ} (hp : 1 < p) {β : (Fin n → ℝ) → ℝ} (hβm : StronglyMeasurable β)
    (hβp : MemLp β (ENNReal.ofReal p) μ)
    (hslobo : (∫⁻ x, ∫⁻ y, (if x = y then 0 else
      ENNReal.ofReal (|β x - β y| ^ p / len (x - y) ^ ((n : ℝ) - 1 + (p - 1)))) ∂μ ∂μ) < ⊤) :
    ∃ (G : ℕ → (Fin n → ℝ) → ℝ) (D : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (G₀ : (Fin n → ℝ) → ℝ)
      (D₀ : (Fin n → ℝ) → (Fin n → ℝ)),
      MemSobolev Ω p hp.le G₀ D₀ ∧
      (∀ k, MemSobolev Ω p hp.le (G k) (D k)) ∧
      (∀ k, ContinuousOn (G k) (closure (Ω : Set (Fin n → ℝ)))) ∧
      Tendsto (fun k => eLpNorm (G k - G₀) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (D k - D₀) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0) ∧
      ∀ᵐ y ∂μ, Tendsto (fun k => G k y) atTop (𝓝 (β y)) := by
  have hfin := hA.finite
  have hn1 : 1 ≤ n := by omega
  have hp0 : 0 < p := by linarith
  have hp1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp.le
  have hβi : Integrable β μ := hβp.integrable hp1'
  set B := frontier (Ω : Set (Fin n → ℝ)) with hB
  have hΩm : MeasurableSet (Ω : Set (Fin n → ℝ)) := Ω.isOpen.measurableSet
  have hδ : ∀ x ∈ (Ω : Set (Fin n → ℝ)), 0 < infDist x B := fun x hx =>
    (isClosed_frontier.notMem_iff_infDist_pos hA.nonempty).1 fun h => by
      rw [Ω.isOpen.frontier_eq] at h
      exact h.2 hx
  obtain ⟨y₀, hy₀⟩ := hA.nonempty
  obtain ⟨R, hR⟩ := hb.subset_closedBall y₀
  set Hm := max (2 * R) 1 + 1 with hHmdef
  have hHm : 0 < Hm := by have := le_max_right (2 * R) 1; linarith
  have hHm1 : 1 ≤ Hm := by have := le_max_right (2 * R) 1; linarith
  have hHle : ∀ s : ℝ, s ≤ 1 → ∀ x ∈ (Ω : Set (Fin n → ℝ)), DT9_H B s x ≤ Hm := by
    intro s hs1 x hx
    have h1 : infDist x B ≤ R := (infDist_le_dist_of_mem hy₀).trans (mem_closedBall.1 (hR hx))
    have := le_max_left (2 * R) 1
    have := le_max_right (2 * R) 1
    exact max_le (by linarith) (by linarith)
  have hHpos : ∀ s : ℝ, ∀ x ∈ (Ω : Set (Fin n → ℝ)), 0 < DT9_H B s x := fun s x hx =>
    lt_max_of_lt_left (by have := hδ x hx; linarith)
  -- the scales
  set s : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hsdef
  have hs0 : ∀ k, 0 < s k := fun k => by positivity
  have hs1 : ∀ k, s k ≤ 1 := fun k => by
    rw [hsdef]
    exact div_le_one_of_le₀ (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]) (by positivity)
  have hslim : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set G : ℕ → (Fin n → ℝ) → ℝ := fun k => DT9_G μ B β (s k) with hG
  set G₀ := DT9_G μ B β 0 with hG₀
  set D : ℕ → (Fin n → ℝ) → (Fin n → ℝ) := fun k x i => lineDeriv ℝ (G k) x (Pi.single i 1)
    with hD
  set D₀ : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => lineDeriv ℝ G₀ x (Pi.single i 1) with hD₀
  have hGc : ∀ k, Continuous (G k) := fun k => DT9_G_continuous hA hβi (hs0 k)
  -- agreement away from the boundary
  have hev : ∀ x ∈ (Ω : Set (Fin n → ℝ)), ∀ᶠ k in atTop, G k =ᶠ[𝓝 x] G₀ := fun x hx =>
    (hslim.eventually (Iio_mem_nhds (by have := hδ x hx; linarith :
      (0 : ℝ) < 2 * infDist x B))).mono fun k hk => DT9_G_eq_nhds μ B β hk
  have hGx : ∀ x ∈ (Ω : Set (Fin n → ℝ)), ∀ᶠ k in atTop, G k x = G₀ x := fun x hx =>
    (hev x hx).mono fun k hk => hk.eq_of_nhds
  have hDx : ∀ x ∈ (Ω : Set (Fin n → ℝ)), ∀ᶠ k in atTop, D k x = D₀ x := fun x hx =>
    (hev x hx).mono fun k hk => funext fun i => hk.lineDeriv_eq
  -- measurability
  have hGm : ∀ k, AEStronglyMeasurable (G k) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    fun k => (hGc k).aestronglyMeasurable
  have hDm : ∀ k, AEStronglyMeasurable (D k) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    fun k => (Measurable.of_eval fun i => measurable_lineDeriv (𝕜 := ℝ)
      (v := Pi.single i 1) (hGc k)).aestronglyMeasurable
  have hG₀m : AEStronglyMeasurable G₀ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    aestronglyMeasurable_of_tendsto_ae atTop hGm ((ae_restrict_iff' hΩm).2
      (Eventually.of_forall fun x hx =>
        tendsto_const_nhds.congr' ((hGx x hx).mono fun k hk => hk.symm)))
  have hD₀m : AEStronglyMeasurable D₀ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    aestronglyMeasurable_of_tendsto_ae atTop hDm ((ae_restrict_iff' hΩm).2
      (Eventually.of_forall fun x hx =>
        tendsto_const_nhds.congr' ((hDx x hx).mono fun k hk => hk.symm)))
  -- the integral bounds
  obtain ⟨Kg, hKg0, hKg⟩ := DT9_grad_int hn hA hβi hβm hp hHm
  obtain ⟨Kv, hKv0, hKv⟩ := DT9_val_int hn1 hA hβi hβm hp hHm
  obtain ⟨Kl, hKl0, hKl⟩ := DT9_val_layer hn1 hA hβi hβm hp hHm
  obtain ⟨hΦfin, hΦlim⟩ := DT9_Φ_prop hn1 hp hβm hslobo
  have hβfin : ∫⁻ y, ‖β y‖ₑ ^ p ∂μ < ⊤ := by
    have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by simpa using hp0)
      ENNReal.ofReal_ne_top hβp
    rwa [ENNReal.toReal_ofReal hp0.le] at this
  have hvalfin : ∀ s' : ℝ, s' ≤ 1 →
      ∫⁻ x in (Ω : Set (Fin n → ℝ)), ‖DT9_G μ B β s' x‖ₑ ^ p < ⊤ := fun s' hs' =>
    lt_of_le_of_lt (hKv s' _ hΩm (hHpos s') (hHle s' hs'))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hβfin)
  have hgradfin : ∀ s' : ℝ, s' ≤ 1 → ∫⁻ x in (Ω : Set (Fin n → ℝ)),
      ‖(fun i => lineDeriv ℝ (DT9_G μ B β s') x (Pi.single i 1))‖ₑ ^ p < ⊤ := fun s' hs' =>
    lt_of_le_of_lt (hKg s' _ Hm hΩm (hHpos s') (hHle s' hs') (hHle s' hs'))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hΦfin Hm))
  have hMS : ∀ s' : ℝ, s' ≤ 1 →
      AEStronglyMeasurable (DT9_G μ B β s') (volume.restrict (Ω : Set (Fin n → ℝ))) →
      AEStronglyMeasurable (fun x i => lineDeriv ℝ (DT9_G μ B β s') x (Pi.single i 1))
        (volume.restrict (Ω : Set (Fin n → ℝ))) →
      MemSobolev Ω p hp.le (DT9_G μ B β s')
        (fun x i => lineDeriv ℝ (DT9_G μ B β s') x (Pi.single i 1)) :=
    fun s' hs' hm1 hm2 => ⟨DT9_memLp_of_lintegral hp0 hm1 (hvalfin s' hs'),
      DT9_memLp_of_lintegral hp0 hm2 (hgradfin s' hs'),
      DT9_hasWeakGradient_of_locLip (DT9_locLip hA hβi hHm Ω.isOpen (hHpos s') (hHle s' hs'))⟩
  -- the boundary layers
  set L : ℕ → Set (Fin n → ℝ) := fun k =>
    (Ω : Set (Fin n → ℝ)) ∩ {x | 2 * infDist x B ≤ s k} with hLdef
  have hLm : ∀ k, MeasurableSet (L k) := fun k =>
    hΩm.inter (measurableSet_le (continuous_const.mul (continuous_infDist_pt B)).measurable
      measurable_const)
  have hLΩ : ∀ k, L k ⊆ (Ω : Set (Fin n → ℝ)) := fun k => inter_subset_left
  have hoff : ∀ k, ∀ x ∈ (Ω : Set (Fin n → ℝ)), x ∉ L k → G k =ᶠ[𝓝 x] G₀ := by
    intro k x hx hxL
    refine DT9_G_eq_nhds μ B β ?_
    by_contra h
    exact hxL ⟨hx, not_lt.1 h⟩
  have hHL : ∀ k, ∀ x ∈ L k, DT9_H B (s k) x = s k := fun k x hx => max_eq_right hx.2
  have hH0L : ∀ k, ∀ x ∈ L k, DT9_H B 0 x ≤ s k := fun k x hx =>
    max_le hx.2 (hs0 k).le
  have hβup : Tendsto (fun k => ENNReal.ofReal (Kl * s k) * ∫⁻ y, ‖β y‖ₑ ^ p ∂μ) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun k => ENNReal.ofReal (Kl * s k)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (hslim.const_mul Kl)
      rwa [mul_zero, ENNReal.ofReal_zero] at this
    have := ENNReal.Tendsto.mul_const h1 (Or.inr hβfin.ne)
    rwa [zero_mul] at this
  have hΦup : Tendsto (fun k => ENNReal.ofReal Kg * DT9_Φ μ β p (s k)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal Kg) (hΦlim hslim)
      (Or.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at this
  -- the value convergence
  have hGt : Tendsto (fun k => eLpNorm (G k - G₀) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => eLpNorm (G k) (ENNReal.ofReal p) (volume.restrict (L k)))
        atTop (𝓝 0) := by
      refine DT9_eLpNorm_tendsto hp0 (fun k => (hGc k).aestronglyMeasurable) ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hβup
        (fun k => bot_le) (fun k => ?_)
      exact hKl (s k) (L k) (hs0 k) ((hs1 k).trans hHm1) (hLm k) (hHL k)
    have h2 : Tendsto (fun k => eLpNorm G₀ (ENNReal.ofReal p) (volume.restrict (L k)))
        atTop (𝓝 0) := by
      refine DT9_eLpNorm_tendsto hp0 (fun k => hG₀m.mono_measure
        (Measure.restrict_mono (hLΩ k) le_rfl)) ?_
      have e : ∀ k, ∫⁻ x in L k, ‖G₀ x‖ₑ ^ p =
          ∫⁻ x in (Ω : Set (Fin n → ℝ)), (L k).indicator (fun x => ‖G₀ x‖ₑ ^ p) x := by
        intro k
        rw [lintegral_indicator (hLm k), Measure.restrict_restrict (hLm k),
          inter_eq_left.2 (hLΩ k)]
      simp_rw [e]
      have h := tendsto_lintegral_of_dominated_convergence'
        (μ := volume.restrict (Ω : Set (Fin n → ℝ)))
        (F := fun k => (L k).indicator (fun x => ‖G₀ x‖ₑ ^ p)) (f := fun _ => 0)
        (fun x => ‖G₀ x‖ₑ ^ p)
        (fun k => (hG₀m.eNorm.pow_const p).indicator (hLm k))
        (fun k => Eventually.of_forall fun x => indicator_le_self _ _ x)
        (hvalfin 0 (by norm_num)).ne
        ((ae_restrict_iff' hΩm).2 (Eventually.of_forall fun x hx => ?_))
      · simpa using h
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hslim.eventually (Iio_mem_nhds (by have := hδ x hx; linarith :
        (0 : ℝ) < 2 * infDist x B))] with k hk
      have hxL : x ∉ L k := by
        rw [hLdef, Set.mem_inter_iff]
        rintro ⟨_, hxL⟩
        exact (not_le_of_gt hk) hxL
      rw [indicator_of_notMem hxL]
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
      (fun k => bot_le) (fun k => ?_)
    exact DT9_split hΩm (hLm k) (hLΩ k) hp1'
      (fun x hx hxL => (hoff k x hx hxL).eq_of_nhds)
  -- the gradient convergence
  have hDt : Tendsto (fun k => eLpNorm (D k - D₀) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => eLpNorm (D k) (ENNReal.ofReal p) (volume.restrict (L k)))
        atTop (𝓝 0) := by
      refine DT9_eLpNorm_tendsto hp0 (fun k => (hDm k).mono_measure
        (Measure.restrict_mono (hLΩ k) le_rfl)) ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hΦup
        (fun k => bot_le) (fun k => ?_)
      exact hKg (s k) (L k) (s k) (hLm k) (fun x hx => hHpos _ x (hLΩ k hx))
        (fun x hx => hHle _ (hs1 k) x (hLΩ k hx)) (fun x hx => (hHL k x hx).le)
    have h2 : Tendsto (fun k => eLpNorm D₀ (ENNReal.ofReal p) (volume.restrict (L k)))
        atTop (𝓝 0) := by
      refine DT9_eLpNorm_tendsto hp0 (fun k => hD₀m.mono_measure
        (Measure.restrict_mono (hLΩ k) le_rfl)) ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hΦup
        (fun k => bot_le) (fun k => ?_)
      exact hKg 0 (L k) (s k) (hLm k) (fun x hx => hHpos _ x (hLΩ k hx))
        (fun x hx => hHle _ (by norm_num) x (hLΩ k hx)) (hH0L k)
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
      (fun k => bot_le) (fun k => ?_)
    exact DT9_split hΩm (hLm k) (hLΩ k) hp1'
      (fun x hx hxL => funext fun i => (hoff k x hx hxL).lineDeriv_eq)
  -- Lebesgue points on the boundary
  have hleb := DT9_lebesgue hA hβi hs0 hslim
  have hBae : ∀ᵐ y ∂μ, y ∈ B := ae_iff.2 hA.compl
  refine ⟨G, D, G₀, D₀, hMS 0 (by norm_num) hG₀m hD₀m,
    fun k => hMS (s k) (hs1 k) (hGm k) (hDm k), fun k => (hGc k).continuousOn, hGt, hDt, ?_⟩
  filter_upwards [hleb, hBae] with y hy hyB
  refine hy.congr fun k => ?_
  change DT9_av μ β y (s k) = DT9_av μ β y (DT9_H B (s k) y)
  rw [DT9_H, infDist_zero_of_mem hyB, mul_zero, max_eq_right (hs0 k).le]

/-- A `MemSobolev` pair is the pair of representatives of an element of `W^{1,p}(Ω)`. -/
theorem DT9_mk (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) [Fact (1 ≤ p)]
    {u : (Fin n → ℝ) → ℝ} {D : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : MemSobolev Ω p (Fact.out) u D) :
    ∃ w : SobolevSpace Ω p, w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u ∧
      ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), w.grad x = WithLp.toLp 2 (D x) := by
  obtain ⟨hu, hD, hw⟩ := h
  set F : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun x => WithLp.toLp 2 (D x) with hF
  have hFp : MemLp F (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp_memLp' hD
  have hW : HasWeakGradient Ω ⇑(hu.toLp u) (fun x i => (hFp.toLp F) x i) := by
    refine hasWeakGradient_congr_components hu.coeFn_toLp.symm (fun i => ?_) hw
    filter_upwards [hFp.coeFn_toLp] with x hx
    rw [hx, hF]
  exact ⟨⟨WithLp.toLp (ENNReal.ofReal p) (hu.toLp u, hFp.toLp F), hW⟩, hu.coeFn_toLp,
    hFp.coeFn_toLp⟩

/-- Convergence in `W^{1,p}(Ω)` from the convergence of the representatives. -/
theorem DT9_tendsto (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) [Fact (1 ≤ p)]
    {w : ℕ → SobolevSpace Ω p} {w₀ : SobolevSpace Ω p}
    {u : ℕ → (Fin n → ℝ) → ℝ} {D : ℕ → (Fin n → ℝ) → (Fin n → ℝ)}
    {u₀ : (Fin n → ℝ) → ℝ} {D₀ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hwu : ∀ k, (w k).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u k)
    (hwD : ∀ k, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      (w k).grad x = WithLp.toLp 2 (D k x))
    (hwu₀ : w₀.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u₀)
    (hwD₀ : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), w₀.grad x = WithLp.toLp 2 (D₀ x))
    (hu : Tendsto (fun k => eLpNorm (u k - u₀) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0))
    (hD : Tendsto (fun k => eLpNorm (D k - D₀) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0)) :
    Tendsto w atTop (𝓝 w₀) := by
  set L := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap with hL
  have hV : Tendsto (fun k => (w k).value) atTop (𝓝 w₀.value) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine hu.congr fun k => (eLpNorm_congr_ae ?_)
    filter_upwards [hwu k, hwu₀] with x hx hx₀
    simp only [Pi.sub_apply, hx, hx₀]
  have hG : Tendsto (fun k => (w k).grad) atTop (𝓝 w₀.grad) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hlim : Tendsto (fun k => ENNReal.ofReal ‖L‖ * eLpNorm (D k - D₀) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul hD (Or.inr (ENNReal.ofReal_ne_top (r := ‖L‖)))
      rwa [mul_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun k => bot_le) (fun k => ?_)
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)) ?_ _
    filter_upwards [hwD k, hwD₀] with x hx hx₀
    rw [Pi.sub_apply, Pi.sub_apply, hx, hx₀, ← WithLp.toLp_sub]
    exact L.le_opNorm (D k x - D₀ x)
  rw [tendsto_subtype_rng]
  exact (WithLp.prod_continuous_toLp (ENNReal.ofReal p) _ _).tendsto
    (w₀.value, w₀.grad) |>.comp (hV.prodMk_nhds hG)

/-- Identification of the trace by approximation with representatives continuous up to the
boundary whose boundary values converge a.e. -/
theorem DT9_identify (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (T : SobolevSpace Ω p →L[ℝ] Lp ℝ (ENNReal.ofReal p) (surfaceMeasure Ω))
    (hT : IsTraceOperator hn Ω hb hΩ p T) (b : Lp ℝ (ENNReal.ofReal p) (surfaceMeasure Ω))
    (G : SobolevSpace Ω p) (g : ℕ → SobolevSpace Ω p) (f : ℕ → (Fin n → ℝ) → ℝ)
    (hg : Tendsto g atTop (𝓝 G))
    (hfc : ∀ k, ContinuousOn (f k) (closure (Ω : Set (Fin n → ℝ))))
    (hgf : ∀ k, (g k).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] f k)
    (hfb : ∀ᵐ y ∂(surfaceMeasure Ω), Tendsto (fun k => f k y) atTop (𝓝 (b y))) :
    T G = b := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal (Fact.out : (1 : ℝ) ≤ p)
  have hp0 : ENNReal.ofReal p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hTg : Tendsto (fun k => T (g k)) atTop (𝓝 (T G)) := (T.continuous.tendsto G).comp hg
  have hmeas : TendstoInMeasure (surfaceMeasure Ω)
      (fun k => (T (g k) : (Fin n → ℝ) → ℝ)) atTop (T G) :=
    tendstoInMeasure_of_tendsto_eLpNorm hp0
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hTg)
  obtain ⟨ns, hns, hlim⟩ := hmeas.exists_seq_tendsto_ae
  have hae : ∀ k, (T (g k) : (Fin n → ℝ) → ℝ) =ᵐ[surfaceMeasure Ω] f k :=
    fun k => hT (g k) (f k) (hfc k) (hgf k)
  refine Lp.ext ?_
  filter_upwards [hlim, hfb, ae_all_iff.2 hae] with y h1 h2 h3
  have h2' : Tendsto (fun k => f (ns k) y) atTop (𝓝 (b y)) := h2.comp hns.tendsto_atTop
  have h1' : Tendsto (fun k => f (ns k) y) atTop (𝓝 (T G y)) := by
    refine h1.congr fun k => ?_
    exact h3 (ns k)
  exact tendsto_nhds_unique h1' h2'

end PLaplace
