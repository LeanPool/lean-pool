/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Library.Sobolev.Weak.ZeroExtension
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspaceIsClosed
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Group.Prod
public import LeanPool.SolaUnique.Library.Common.Mollification
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests

/-!
# A compact-support criterion for the zero-trace space

`mem_zeroTraceSubspace_of_isCompact`: on an arbitrary open `Ω ⊆ ℝⁿ` and for every finite
`r ≥ 1`, an element `w ∈ W^{1,r}(Ω)` whose value vanishes a.e. on `Ω \ K`, for a compact
`K ⊆ Ω`, lies in `W^{1,r}_0(Ω)`.

Route. The gradient of `w` vanishes a.e. on the open set `Ω \ K` (`P3_grad_ae_eq_zero`, by
`weakGradient_ae_eq`). Let `U = 1_K u` and `V = 1_K ∇u` on `ℝⁿ`, and pick `δ > 0` with
`thickening δ K ⊆ Ω` (`IsCompact.exists_thickening_subset_open`). Mollify with normed
`ContDiffBump` kernels of radii `δ / (k + 3) < δ / 2`: `ρₖ ⋆ U` is smooth with compact support in
`cthickening (δ / (k + 3)) K ⊆ Ω`, so its class is a generator of `W^{1,r}_0(Ω)`
`exists_zeroTrace_of_smooth_compactSupport`. Its gradient is `ρₖ ⋆ V` at every point: within `δ /
2` of `K` the reflected
kernel is a test function in `Ω` and the weak-gradient identity of `w` applies
`P3_fderiv_mollify`; farther away both sides vanish (`P3_mollify_indicator_eq_zero`). The
mollifications converge in `Lʳ` (`P3_tendsto_mollify`: a Young-type bound
`P3_eLpNorm_mollify_le` plus uniform convergence for continuous compactly supported functions,
`P3_tendsto_mollify_of_continuous`), so the generators converge to `w` in the graph norm, and
`W^{1,r}_0(Ω)` is closed (`P3_mem`).
-/

public section

open MeasureTheory

namespace PLaplace

section P3Helpers

open Filter Topology Metric
open scoped ContDiff Convolution ENNReal

/-- The weak gradient vanishes a.e. on the open set `Ω \ K` where the value vanishes: there both
`∇w` and `0` are weak gradients of the value, and they agree by `weakGradient_ae_eq`. -/
theorem P3_grad_ae_eq_zero {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    [Fact (1 ≤ r)] (w : SobolevSpace Ω r) {K : Set (Fin n → ℝ)} (hK : IsClosed K)
    (hw : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), x ∉ K → w.value x = 0) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), x ∉ K → w.grad x = 0 := by
  have hr : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := Fact.out
  let Ω' : TopologicalSpace.Opens (Fin n → ℝ) :=
    ⟨(Ω : Set (Fin n → ℝ)) ∩ Kᶜ, Ω.isOpen.inter hK.isOpen_compl⟩
  have hΩ' : (Ω' : Set (Fin n → ℝ)) = (Ω : Set (Fin n → ℝ)) ∩ Kᶜ := rfl
  have hW : HasWeakGradient Ω (⇑w.value) (fun x i => WithLp.ofLp (w.grad x) i) := w.2
  have hloc : ∀ i, LocallyIntegrableOn (fun x => WithLp.ofLp (w.grad x) i)
      (Ω' : Set (Fin n → ℝ)) volume := by
    intro i
    rw [locallyIntegrableOn_iff Ω'.isOpen.isLocallyClosed]
    intro k hk hkc
    have h1 : IntegrableOn (fun x => w.grad x) k (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      ((Lp.memLp w.grad).locallyIntegrable hr).integrableOn_isCompact hkc
    rw [IntegrableOn, Measure.restrict_restrict hkc.measurableSet,
      Set.inter_eq_left.2 (hk.trans (by rw [hΩ']; exact Set.inter_subset_left))] at h1
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).integrable_comp h1
  have h0 : (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω' : Set (Fin n → ℝ))]
      (fun _ _ => (0 : ℝ)) := by
    refine weakGradient_ae_eq (G := fun x => WithLp.ofLp (w.grad x)) (H := fun _ _ => (0 : ℝ))
      hloc (fun i => (locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn _) ?_
    intro i φ hφ hc hs
    have hs' : tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) :=
      hs.trans (by rw [hΩ']; exact Set.inter_subset_left)
    have hwk := (hW i φ hφ hc hs').2.2
    have hz : ∫ x in (Ω : Set (Fin n → ℝ)), w.value x * fderiv ℝ φ x (Pi.single i 1) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hw] with x hx
      by_cases hxK : x ∈ K
      · have : x ∉ tsupport (fderiv ℝ φ) := fun h => by
          have hm : x ∈ (Ω : Set (Fin n → ℝ)) ∩ Kᶜ := hs (tsupport_fderiv_subset ℝ h)
          exact hm.2 hxK
        simp [image_eq_zero_of_notMem_tsupport this]
      · simp [hx hxK]
    have hsub : ∫ x in (Ω : Set (Fin n → ℝ)), WithLp.ofLp (w.grad x) i * φ x =
        ∫ x in (Ω' : Set (Fin n → ℝ)), WithLp.ofLp (w.grad x) i * φ x :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet
        (by rw [hΩ']; exact Set.inter_subset_left) (fun x hx => by
          have : x ∉ tsupport φ := fun h => hx.2 (hs h)
          simp [image_eq_zero_of_notMem_tsupport this])
    simp only [zero_mul, integral_zero]
    rw [← hsub]
    linarith
  rw [Filter.EventuallyEq, ae_restrict_iff' Ω'.isOpen.measurableSet] at h0
  rw [ae_restrict_iff' Ω.isOpen.measurableSet]
  filter_upwards [h0] with x hx hxΩ hxK
  have h := hx ⟨hxΩ, hxK⟩
  ext i
  simpa using congrFun h i

/-- The derivative of the mollification of `K.indicator w.value` at a point `x` whose closed
`rOut`-ball lies in `Ω` is the mollification of `K.indicator ∇w`: the derivative falls on the
kernel, and the reflected kernel is a test function in `Ω`. -/
theorem P3_fderiv_mollify {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    [Fact (1 ≤ r)] (w : SobolevSpace Ω r) {K : Set (Fin n → ℝ)}
    (hKΩ : K ⊆ (Ω : Set (Fin n → ℝ)))
    (hUae : K.indicator ⇑w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] ⇑w.value)
    (hVae : K.indicator ⇑w.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] ⇑w.grad)
    (hUloc : LocallyIntegrable (K.indicator ⇑w.value) volume)
    (hVloc : LocallyIntegrable (K.indicator ⇑w.grad) volume)
    (ρ : ContDiffBump (0 : Fin n → ℝ)) (x : Fin n → ℝ)
    (hx : closedBall x ρ.rOut ⊆ (Ω : Set (Fin n → ℝ))) (i : Fin n) :
    fderiv ℝ (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K.indicator ⇑w.value) x
        (Pi.single i 1) =
      WithLp.ofLp ((ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        K.indicator ⇑w.grad) x) i := by
  have hW : HasWeakGradient Ω (⇑w.value) (fun x i => WithLp.ofLp (w.grad x) i) := w.2
  have hρs : ContDiff ℝ ∞ (ρ.normed volume) := ρ.contDiff_normed (n := ⊤)
  -- the reflected kernel `ψ s = ρ (x - s)` is a test function in `Ω`
  have hψs : ContDiff ℝ ∞ fun s => ρ.normed volume (x - s) :=
    hρs.comp (contDiff_const.sub contDiff_id)
  have hψsupp : tsupport (fun s => ρ.normed volume (x - s)) ⊆ closedBall x ρ.rOut := by
    refine closure_minimal (fun s hs => ?_) isClosed_closedBall
    have h1 : x - s ∈ ball (0 : Fin n → ℝ) ρ.rOut := by
      rw [← ρ.support_normed_eq (μ := volume)]
      exact hs
    rw [mem_ball_zero_iff, ← dist_eq_norm, dist_comm] at h1
    exact mem_closedBall.2 h1.le
  have hψc : HasCompactSupport fun s => ρ.normed volume (x - s) :=
    (isCompact_closedBall x ρ.rOut).of_isClosed_subset (isClosed_tsupport _) hψsupp
  have hdψ : ∀ s, fderiv ℝ (fun s => ρ.normed volume (x - s)) s (Pi.single i 1) =
      -fderiv ℝ (ρ.normed volume) (x - s) (Pi.single i 1) := by
    intro s
    have h1 : HasFDerivAt (ρ.normed volume) (fderiv ℝ (ρ.normed volume) (x - s)) (x - s) :=
      (hρs.differentiable (by simp) (x - s)).hasFDerivAt
    have h2 : HasFDerivAt (fun s : Fin n → ℝ => x - s)
        (-ContinuousLinearMap.id ℝ (Fin n → ℝ)) s :=
      (hasFDerivAt_id s).const_sub x
    have h3 : HasFDerivAt (fun s => ρ.normed volume (x - s))
        ((fderiv ℝ (ρ.normed volume) (x - s)).comp (-ContinuousLinearMap.id ℝ (Fin n → ℝ))) s :=
      h1.comp s h2
    rw [h3.fderiv]
    simp
  have hwk := (hW i _ hψs hψc (hψsupp.trans hx)).2.2
  -- the derivative of the mollification
  have hd := ρ.hasCompactSupport_normed.hasFDerivAt_convolution_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (hρs.of_le (by simp)) hUloc x
  have hI := (ρ.hasCompactSupport_normed.fderiv ℝ).convolutionExists_left
    (L := (ContinuousLinearMap.lsmul ℝ ℝ).precompL (Fin n → ℝ))
    (hρs.continuous_fderiv (by simp)) hUloc x
  rw [hd.fderiv, convolution_def, ContinuousLinearMap.integral_apply hI]
  simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hsub1 := integral_sub_left_eq_self (fun s => fderiv ℝ (ρ.normed volume) (x - s)
    (Pi.single i 1) * K.indicator (⇑w.value) s) volume x
  simp only [sub_sub_cancel] at hsub1
  rw [hsub1]
  -- the value side
  have h2 : ∫ s, fderiv ℝ (ρ.normed volume) (x - s) (Pi.single i 1) * K.indicator (⇑w.value) s =
      -∫ s in (Ω : Set (Fin n → ℝ)),
        w.value s * fderiv ℝ (fun s => ρ.normed volume (x - s)) s (Pi.single i 1) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set (Fin n → ℝ)))
      (fun s hs => by rw [Set.indicator_of_notMem (fun h => hs (hKΩ h)), mul_zero]),
      ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hUae] with s hs
    rw [hs, hdψ s]
    ring
  -- the gradient side
  have h4 : ∫ s in (Ω : Set (Fin n → ℝ)), WithLp.ofLp (w.grad s) i * ρ.normed volume (x - s) =
      ∫ s, ρ.normed volume (x - s) * WithLp.ofLp (K.indicator (⇑w.grad) s) i := by
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := (Ω : Set (Fin n → ℝ)))
      (fun s hs => by rw [Set.indicator_of_notMem (fun h => hs (hKΩ h))]; simp))
    refine integral_congr_ae ?_
    filter_upwards [hVae] with s hs
    rw [hs, mul_comm]
  have hVex := (ρ.hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ) ρ.continuous_normed hVloc x
  have h5 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).integral_comp_comm hVex
  rw [convolution_def]
  simp only [PiLp.proj_apply, ContinuousLinearMap.lsmul_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul] at h5 ⊢
  rw [← h5]
  have hsub2 := integral_sub_left_eq_self (fun s => ρ.normed volume (x - s) *
    WithLp.ofLp (K.indicator (⇑w.grad) s) i) volume x
  simp only [sub_sub_cancel] at hsub2
  rw [hsub2, h2, hwk, neg_neg, h4]

/-- The compact-support criterion, proved by mollification: the mollifications of the zero
extension are tests in `Ω` (radii below a thickening `δ` of `K` inside `Ω`), converging to `w` in
the graph norm; `W^{1,r}_0(Ω)` is closed. -/
theorem P3_mem {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    (w : SobolevSpace Ω r) {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hKΩ : K ⊆ (Ω : Set (Fin n → ℝ)))
    (hw : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), x ∉ K → w.value x = 0) :
    w ∈ zeroTraceSubspace Ω r := by
  have hr1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := Fact.out
  have hrtop : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hwg := P3_grad_ae_eq_zero w hK.isClosed hw
  have hKm : MeasurableSet K := hK.measurableSet
  have hμK : volume.restrict K ≤ volume.restrict (Ω : Set (Fin n → ℝ)) :=
    Measure.restrict_mono hKΩ le_rfl
  have hUm : MemLp (K.indicator ⇑w.value) (ENNReal.ofReal r) volume :=
    (memLp_indicator_iff_restrict hKm.nullMeasurableSet).2 ((Lp.memLp w.value).mono_measure hμK)
  have hVm : MemLp (K.indicator ⇑w.grad) (ENNReal.ofReal r) volume :=
    (memLp_indicator_iff_restrict hKm.nullMeasurableSet).2 ((Lp.memLp w.grad).mono_measure hμK)
  have hUae : K.indicator ⇑w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] ⇑w.value := by
    filter_upwards [hw] with x hx
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK]
    · rw [Set.indicator_of_notMem hxK, hx hxK]
  have hVae : K.indicator ⇑w.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] ⇑w.grad := by
    filter_upwards [hwg] with x hx
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK]
    · rw [Set.indicator_of_notMem hxK, hx hxK]
  have hUloc := hUm.locallyIntegrable hr1
  have hVloc := hVm.locallyIntegrable hr1
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_thickening_subset_open Ω.isOpen hKΩ
  have hε : ∀ k : ℕ, 0 < δ / ((k : ℝ) + 3) := fun k => by positivity
  have hεδ : ∀ k : ℕ, δ / ((k : ℝ) + 3) < δ / 2 := by
    intro k
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  let ρ : ℕ → ContDiffBump (0 : Fin n → ℝ) := fun k =>
    ⟨δ / ((k : ℝ) + 3) / 2, δ / ((k : ℝ) + 3), half_pos (hε k), half_lt_self (hε k)⟩
  have hρr : ∀ k, (ρ k).rOut = δ / ((k : ℝ) + 3) := fun k => rfl
  have hρ : Tendsto (fun k => (ρ k).rOut) atTop (𝓝 0) := by
    simp only [hρr]
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have key : ∀ k, ∃ v : SobolevSpace Ω r, v ∈ zeroTraceSubspace Ω r ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K.indicator ⇑w.value) ∧
      ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K.indicator ⇑w.grad) := by
    intro k
    have hm : ContDiff ℝ ∞
        ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K.indicator ⇑w.value) :=
      (ρ k).hasCompactSupport_normed.contDiff_convolution_left
        (L := ContinuousLinearMap.lsmul ℝ ℝ) ((ρ k).contDiff_normed (n := ⊤)) hUloc
    have hsupp : tsupport
        ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K.indicator ⇑w.value) ⊆
          cthickening (ρ k).rOut K := by
      refine closure_minimal (fun x hx => ?_) isClosed_cthickening
      by_contra h
      exact hx (mollify_eq_zero (ρ k) K _ (fun _ hs => Set.indicator_of_notMem hs _)
        (fun h' => h (thickening_subset_cthickening _ _ h')))
    have hcth : cthickening (ρ k).rOut K ⊆ thickening (δ / 2) K :=
      cthickening_subset_thickening' (half_pos hδ) (hεδ k) K
    have hmc : HasCompactSupport
        ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K.indicator ⇑w.value) :=
      hK.cthickening.of_isClosed_subset (isClosed_tsupport _) hsupp
    have hmΩ : tsupport
        ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K.indicator ⇑w.value) ⊆
          (Ω : Set (Fin n → ℝ)) :=
      hsupp.trans (hcth.trans ((thickening_mono (half_le_self hδ.le) K).trans hδΩ))
    obtain ⟨v, hv0, hvv, hvg⟩ := exists_zeroTrace_of_smooth_compactSupport Ω r _ hm hmc hmΩ
    have hgrad : ∀ x, (fun i => fderiv ℝ
        ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K.indicator ⇑w.value) x
          (Pi.single i 1)) =
        WithLp.ofLp (((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          K.indicator ⇑w.grad) x) := by
      intro x
      by_cases hx : x ∈ thickening (δ / 2) K
      · funext i
        refine P3_fderiv_mollify w hKΩ hUae hVae hUloc hVloc (ρ k) x ?_ i
        intro y hy
        obtain ⟨z, hzK, hxz⟩ := mem_thickening_iff.1 hx
        apply hδΩ
        refine mem_thickening_iff.2 ⟨z, hzK, ?_⟩
        have hy' : dist y x ≤ δ / ((k : ℝ) + 3) := mem_closedBall.1 hy
        have := hεδ k
        calc dist y z ≤ dist y x + dist x z := dist_triangle _ _ _
          _ < δ := by linarith
      · have hx1 : x ∉ tsupport (fderiv ℝ
            ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
              K.indicator ⇑w.value)) :=
          fun h => hx (hcth (hsupp (tsupport_fderiv_subset ℝ h)))
        have hx2 : x ∉ thickening (ρ k).rOut K :=
          fun h => hx (hcth (thickening_subset_cthickening _ _ h))
        rw [image_eq_zero_of_notMem_tsupport hx1, mollify_eq_zero (ρ k) K _ (fun _ hs =>
            Set.indicator_of_notMem hs _) hx2]
        funext i
        simp
    refine ⟨v, hv0, hvv, ?_⟩
    filter_upwards [hvg] with x hx
    have h := congrArg (WithLp.toLp 2) (hx.trans (hgrad x))
    simpa using h
  choose v hv0 hvv hvg using key
  have hval : Tendsto (fun k => (v k).value) atTop (𝓝 w.value) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_mollify hr1 hrtop hρ hUm) (fun _ => zero_le) (fun k => ?_)
    refine (le_of_eq (eLpNorm_congr_ae ?_)).trans
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
    filter_upwards [hvv k, hUae] with x h1 h2
    simp only [Pi.sub_apply]
    rw [h1, h2]
  have hgr : Tendsto (fun k => (v k).grad) atTop (𝓝 w.grad) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_mollify hr1 hrtop hρ hVm) (fun _ => zero_le) (fun k => ?_)
    refine (le_of_eq (eLpNorm_congr_ae ?_)).trans
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
    filter_upwards [hvg k, hVae] with x h1 h2
    simp only [Pi.sub_apply]
    rw [h1, h2]
  have hlim : Tendsto v atTop (𝓝 w) := by
    rw [tendsto_subtype_rng]
    exact ((WithLp.prod_continuous_toLp _ _ _).tendsto _).comp (hval.prodMk_nhds hgr)
  exact (zeroTraceSubspace_isClosed Ω r).mem_of_tendsto hlim (Eventually.of_forall hv0)

end P3Helpers

/-- Compact-support criterion: an element of `W^{1,r}(Ω)` whose value vanishes a.e. on `Ω` outside
a compact subset `K` of `Ω` lies in `W^{1,r}_0(Ω)`, on an arbitrary open `Ω`. This
criterion is used for zero-trace products. -/
theorem mem_zeroTraceSubspace_of_isCompact {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {r : ℝ} [Fact (1 ≤ r)] (w : SobolevSpace Ω r) {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hKΩ : K ⊆ (Ω : Set (Fin n → ℝ)))
    (hw : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), x ∉ K → w.value x = 0) :
    w ∈ zeroTraceSubspace Ω r := by
  exact P3_mem w hK hKΩ hw

end PLaplace

end
