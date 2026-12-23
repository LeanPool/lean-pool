/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.Predicates.Defs
public import LeanPool.SolaUnique.Library.DMOP.Products.Defs
public import LeanPool.SolaUnique.Library.DMOP.Products.Full
public import LeanPool.SolaUnique.Library.DMOP.Predicates.Energy
public import LeanPool.SolaUnique.Library.DMOP.DiffuseData.Split
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.ZeroTrace
public import LeanPool.SolaUnique.Library.Sobolev.Product.BoundedZero
public import LeanPool.SolaUnique.Library.Sobolev.Product.Global
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.BoundedPoincare
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Vague
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Frozen.Measure.IsCapacitaryDecomposition
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspaceIsClosed
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
public import LeanPool.SolaUnique.Library.Common.WeakGradient

/-!
# Tail solutions with positive data on a ball

`nonneg_product_on_ball`: on an open Euclidean ball `Ω`, a tail solution `(u, G, U)` (`IsTail`)
for the capacitary decomposition `(μd, μp, μm)` of a finite positive datum `m` has `u ≥ 0` a.e.,
`μm = 0`, and the product formula of `IsProduct` with the single polar term `h(M) ∫ φ dμp`. Only
boundedness of `Ω` is used; the whole argument is `DF4_main`.

1. **Measures** `DF4_positive_split`. Let `B` be a polar carrier of `μm` and `S` a set with
   `μp S = 0`, `μm Sᶜ = 0`. On `T = B ∩ S` the diffuse part and `μp` vanish, so
   `0 ≤ m(T) = -μm(T)`; hence `μm = 0`. With `A` a polar carrier of `μp`, `μd(T) = m(T \ A)`, so
   `μd = (m ⌊ Aᶜ).toSignedMeasure ≥ 0`.
2. **Product formula**: `isProduct_of_isTail` (the tail-to-product implication) with `μm = 0`.
3. **`u ≥ 0`**. Every test function available from the inputs is odd in `u`, so the proof constructs
   `-T_k(u⁻)`:
   * `v ∈ W^{1,p}_0(Ω)` is the class of `T_1 u` given by `TruncationRep`. Its gradient vanishes
     a.e. on `{v = 0}` (`DF4_grad_zero`): there `u = 0`, `∇v = G = ∇v_t` for every `t > 0`, and the
     the truncation energy estimate gives `ν ∫ |∇v_t|^p ≤ t |m|(Ω) → 0`.
   * `min(w, 0) = T_K(w + K) - K` for `|w| ≤ K`: with the constant `1 ∈ W^{1,p}(Ω)` and
     `exists_truncation` this is an element of `W^{1,p}(Ω)` with gradient `1_{w < 0} ∇w`
     (`DF4_negPart`).
   * For a test class `ψ ∈ C^∞_c(Ω)`, `min(ψ, 0) = T_K(ψ + Kχ) - Kχ` with a cutoff `χ = 1` on
     `tsupport ψ`, so it lies in `W^{1,p}_0(Ω)` by `truncW_mem_zero` (`DF4_negPart_mem_test`).
   * For `v`: test classes `z_j → v` with values converging a.e.; `min(z_j, 0) → min(v, 0)` in the
     graph, the gradient defect `(1_{z_j < 0} - 1_{v < 0}) ∇v` tending to `0` by dominated
     convergence because `∇v = 0` a.e. on `{v = 0}`; `W^{1,p}_0(Ω)` is closed (`DF4_negPart_mem`).
   * The product identity with `φ = 1`, `h = max(min(·, 0), -1)`, `M = 1`, `w = min(v, 0)`:
     `∫ h'(u) a(x,G)·G = ∫ h(T_1 U) dμd ≤ 0` (`h ≤ 0`, `μd ≥ 0`), while coercivity and
     `h' = 1` on `(-1, 0)` (`DF4_deriv`) bound it below by `ν ∫ |∇ min(v, 0)|^p`. Zero-trace
     The zero-trace Poincaré inequality gives `min(v, 0) = 0`, so `T_1 u ≥ 0` and `u ≥ 0` a.e.
-/

public section

section DF4Helpers

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.DMOP

/-- For a finite positive datum `m`, the capacitary decomposition has no negative concentrated
part, and its diffuse part is `m` restricted off a polar carrier of `μp`. -/
theorem DF4_positive_split {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    (m : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    {μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    {μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    (hd : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩ
      (m : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure μd μp μm) :
    μm = 0 ∧ ∃ A : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet A ∧
      μd = ((m : Measure ↥(Problem.dirichlet.carrier Ω)).restrict Aᶜ).toSignedMeasure := by
  obtain ⟨hμ, hdiff, ⟨S, hSm, hpS, hmS⟩, ⟨A, hAm, hAP, hAc⟩, ⟨B, hBm, hBP, hBc⟩⟩ := hd
  have hev : ∀ T, MeasurableSet T →
      (m : Measure ↥(Problem.dirichlet.carrier Ω)).real T =
        μd T + (μp : Measure ↥(Problem.dirichlet.carrier Ω)).real T -
          (μm : Measure ↥(Problem.dirichlet.carrier Ω)).real T := by
    intro T hT
    have e := congrArg (fun ν : SignedMeasure ↥(Problem.dirichlet.carrier Ω) => ν T) hμ
    simp only [sub_apply, add_apply,
      Measure.toSignedMeasure_apply_measurable hT] at e
    exact e
  have hm0 : μm = 0 := by
    have hTm : MeasurableSet (B ∩ S) := hBm.inter hSm
    have hdT : μd (B ∩ S) = 0 := SignedMeasure.null_of_totalVariation_zero μd
      (hdiff _ hTm (isPolar_mono (Set.image_mono Set.inter_subset_left) hBP))
    have hpT : (μp : Measure ↥(Problem.dirichlet.carrier Ω)).real (B ∩ S) = 0 := by
      rw [measureReal_def, measure_mono_null Set.inter_subset_right hpS, ENNReal.toReal_zero]
    have h1 := hev _ hTm
    rw [hdT, hpT] at h1
    have hmT : 0 ≤ (m : Measure ↥(Problem.dirichlet.carrier Ω)).real (B ∩ S) :=
      measureReal_nonneg
    have h2 : (μm : Measure ↥(Problem.dirichlet.carrier Ω)).real (B ∩ S) = 0 :=
      le_antisymm (by linarith) measureReal_nonneg
    have h3 : (μm : Measure ↥(Problem.dirichlet.carrier Ω)) (B ∩ S) = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h2
      exact h2.resolve_right (measure_ne_top _ _)
    have h4 : (μm : Measure ↥(Problem.dirichlet.carrier Ω)) (B ∩ S)ᶜ = 0 := by
      rw [Set.compl_inter]
      exact measure_union_null hBc hmS
    have huniv : (μm : Measure ↥(Problem.dirichlet.carrier Ω)) Set.univ = 0 := by
      rw [← Set.union_compl_self (B ∩ S)]
      exact measure_union_null h3 h4
    apply FiniteMeasure.toMeasure_injective
    rw [FiniteMeasure.toMeasure_zero]
    exact Measure.measure_univ_eq_zero.1 huniv
  refine ⟨hm0, A, hAm, VectorMeasure.ext fun T hT => ?_⟩
  have hdA : μd (T ∩ A) = 0 := SignedMeasure.null_of_totalVariation_zero μd
    (hdiff _ (hT.inter hAm) (isPolar_mono (Set.image_mono Set.inter_subset_right) hAP))
  have hdisj : Disjoint (T ∩ A) (T \ A) :=
    Set.disjoint_of_subset_left Set.inter_subset_right Set.disjoint_sdiff_right
  have hsplit : μd T = μd (T ∩ A) + μd (T \ A) := by
    conv_lhs => rw [← Set.inter_union_sdiff T A]
    exact VectorMeasure.of_union hdisj (hT.inter hAm) (hT.diff hAm)
  have h1 := hev (T \ A) (hT.diff hAm)
  have hp0 : (μp : Measure ↥(Problem.dirichlet.carrier Ω)).real (T \ A) = 0 := by
    rw [measureReal_def, measure_mono_null (s := T \ A) (fun x hx => hx.2) hAc, ENNReal.toReal_zero]
  rw [hm0, hp0] at h1
  rw [Measure.toSignedMeasure_apply_measurable hT, measureReal_restrict_apply hT, hsplit, hdA,
    zero_add, ← Set.sdiff_eq]
  simp only [FiniteMeasure.toMeasure_zero, measureReal_zero, Pi.zero_apply, add_zero,
    sub_zero] at h1
  linarith

/-- An element of the graph `W^{1,p}(Ω)` is determined by its value. -/
theorem DF4_ext_of_value {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    {v w : SobolevSpace Ω p}
    (h : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value) : v = w := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  exact Prod.ext (Lp.ext h) (Lp.ext (sobolev_grad_ae_eq h))

/-- The gradient `∇ψ` as a field with values in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def DF4_D {n : ℕ} (ψ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm fun i => fderiv ℝ ψ x (Pi.single i 1)

theorem DF4_continuous_D {n : ℕ} {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    Continuous (DF4_D ψ) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
    (continuous_pi fun _ => (hψ.continuous_fderiv (by simp)).clm_apply continuous_const)

theorem DF4_hasCompactSupport_D {n : ℕ} {ψ : (Fin n → ℝ) → ℝ} (hc : HasCompactSupport ψ) :
    HasCompactSupport (DF4_D ψ) :=
  (hc.fderiv ℝ).comp_left (g := fun L : (Fin n → ℝ) →L[ℝ] ℝ =>
    (EuclideanSpace.equiv (Fin n) ℝ).symm fun i => L (Pi.single i 1)) (by simp; rfl)

/-- A smooth compactly supported function defines a graph element with value `ψ` and gradient
`∇ψ`. -/
theorem DF4_exists_test {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∃ u : SobolevSpace Ω r, u.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] ψ ∧
      (fun x => WithLp.ofLp (u.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x i => fderiv ℝ ψ x (Pi.single i 1) := by
  have hv : MemLp ψ (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (hψ.continuous.memLp_of_hasCompactSupport (μ := volume) hc).restrict _
  have hg : MemLp (DF4_D ψ) (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ((DF4_continuous_D hψ).memLp_of_hasCompactSupport (μ := volume)
      (DF4_hasCompactSupport_D hc)).restrict _
  have hmem : HasWeakGradient Ω (⇑(hv.toLp _)) (fun x i => (hg.toLp _) x i) := by
    refine PLaplace.hasWeakGradient_congr_ae (PLaplace.hasWeakGradient_of_contDiff hψ)
        hv.coeFn_toLp.symm ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    funext i
    rw [hx]
    rfl
  refine ⟨⟨WithLp.toLp _ (hv.toLp _, hg.toLp _), hmem⟩, hv.coeFn_toLp, ?_⟩
  filter_upwards [hg.coeFn_toLp] with x hx
  change WithLp.ofLp ((hg.toLp (DF4_D ψ)) x) = _
  rw [hx]
  rfl

/-- The classes of `C^∞_c(Ω)` tests: the generating set of `zeroTraceSubspace Ω r`. -/
@[expose] def DF4_tests {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (r : ℝ) [Fact (1 ≤ r)] :
    Set (SobolevSpace Ω r) :=
  {w | ∃ φ : (Fin n → ℝ) → ℝ,
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) ∧
    w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ ∧
    (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x i => fderiv ℝ φ x (Pi.single i 1)}

/-- The generating set of `zeroTraceSubspace` contains its span. -/
theorem DF4_span_subset {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)] :
    (Submodule.span ℝ (DF4_tests Ω r) : Set (SobolevSpace Ω r)) ⊆ DF4_tests Ω r := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp, ?_, ?_⟩
    · change ⇑(0 : SobolevSpace Ω r).value =ᵐ[_] _
      exact Lp.coeFn_zero _ _ _
    · filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r)
        (volume.restrict (Ω : Set (Fin n → ℝ)))] with x hx
      change WithLp.ofLp ((0 : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) x) = _
      rw [hx]
      funext i
      simp
  | add x y _ _ hx hy =>
    obtain ⟨φ, hφ, hc, hs, hv, hg⟩ := hx
    obtain ⟨ψ, hψ, hc', hs', hv', hg'⟩ := hy
    refine ⟨fun z => φ z + ψ z, hφ.add hψ, hc.add hc',
      (tsupport_add φ ψ).trans (Set.union_subset hs hs'), ?_, ?_⟩
    · have e : (x + y).value = x.value + y.value := rfl
      rw [e]
      filter_upwards [Lp.coeFn_add x.value y.value, hv, hv'] with z h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3]
    · have e : (x + y).grad = x.grad + y.grad := rfl
      rw [e]
      filter_upwards [Lp.coeFn_add x.grad y.grad, hg, hg'] with z h1 h2 h3
      rw [h1, Pi.add_apply, WithLp.ofLp_add, h2, h3,
        show (fun z => φ z + ψ z) = φ + ψ from rfl,
        fderiv_add (hφ.differentiable (by simp) z) (hψ.differentiable (by simp) z)]
      rfl
  | smul c x _ hx =>
    obtain ⟨φ, hφ, hc, hs, hv, hg⟩ := hx
    refine ⟨fun z => c * φ z, contDiff_const.mul hφ, hc.mul_left,
      tsupport_mul_subset_right.trans hs, ?_, ?_⟩
    · have e : (c • x).value = c • x.value := rfl
      rw [e]
      filter_upwards [Lp.coeFn_smul c x.value, hv] with z h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    · have e : (c • x).grad = c • x.grad := rfl
      rw [e]
      filter_upwards [Lp.coeFn_smul c x.grad, hg] with z h1 h2
      rw [h1, Pi.smul_apply, WithLp.ofLp_smul, h2,
        fderiv_const_mul (hφ.differentiable (by simp) z)]
      rfl

open Metric in
/-- Convergence in the graph follows from convergence of values and of gradients. -/
theorem DF4_tendsto_of_components {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    [Fact (1 ≤ r)] {z : ℕ → SobolevSpace Ω r} {z₀ : SobolevSpace Ω r}
    (hv : Tendsto (fun m => (z m).value) atTop (𝓝 z₀.value))
    (hg : Tendsto (fun m => (z m).grad) atTop (𝓝 z₀.grad)) :
    Tendsto z atTop (𝓝 z₀) := by
  rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff,
    (WithLp.homeomorphProd _ _ _).isInducing.tendsto_nhds_iff]
  exact hv.prodMk_nhds hg

/-- Dominated convergence for `eLpNorm`: a.e. convergence to `0` under a common `Lʳ` majorant
gives `eLpNorm → 0`. -/
theorem DF4_tendsto_eLpNorm_of_dominated {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {r : ℝ} (hr0 : 0 < r) (b : ℕ → α → E)
    (hbm : ∀ j, AEStronglyMeasurable (b j) μ) (H : α → ℝ)
    (hH : MemLp H (ENNReal.ofReal r) μ) (hb : ∀ j, ∀ᵐ x ∂μ, ‖b j x‖ ≤ H x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun j => b j x) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (b j) (ENNReal.ofReal r) μ) atTop (𝓝 0) := by
  have hp0 : ENNReal.ofReal r ≠ 0 := by simpa using hr0
  have hptop : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpr : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr0.le
  have heq : ∀ j, eLpNorm (b j) (ENNReal.ofReal r) μ =
      (∫⁻ x, ‖b j x‖ₑ ^ r ∂μ) ^ (1 / r) := fun j => by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (hbm j), hpr]
  simp_rw [heq]
  have hfin : ∫⁻ x, ‖H x‖ₑ ^ r ∂μ ≠ ⊤ := by
    have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hptop hH.eLpNorm_lt_top
    rw [hpr] at this
    exact this.ne
  have hlim : Tendsto (fun j => ∫⁻ x, ‖b j x‖ₑ ^ r ∂μ) atTop
      (𝓝 (∫⁻ _, (0 : ENNReal) ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ‖H x‖ₑ ^ r)
      (fun j => (hbm j).eNorm.pow_const r) (fun j => ?_) hfin ?_
    · filter_upwards [hb j] with x hx
      refine ENNReal.rpow_le_rpow ?_ hr0.le
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hx.trans (Real.le_norm_self _))
    · filter_upwards [hl] with x hx
      have h1 := (continuous_eNorm.tendsto (0 : E)).comp hx
      have h2 := (ENNReal.continuous_rpow_const (y := r)).tendsto _ |>.comp h1
      simp only [eNorm_zero, ENNReal.zero_rpow_of_pos hr0] at h2
      exact h2
  rw [lintegral_zero] at hlim
  have := (ENNReal.continuous_rpow_const (y := 1 / r)).tendsto _ |>.comp hlim
  rwa [ENNReal.zero_rpow_of_pos (by positivity)] at this

/-- `T_K(s + K) - K = min(s, 0)` for `|s| ≤ K`. -/
theorem DF4_trunc_shift {K : ℝ} (hK : 0 < K) {s : ℝ} (hs : |s| ≤ K) :
    trunc K hK (s + K) - K = min s 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  simp only [trunc]
  rcases le_total s 0 with h | h
  · rw [min_eq_left (by linarith : s + K ≤ K), max_eq_right (by linarith : -K ≤ s + K),
      min_eq_left h]
    ring
  · rw [min_eq_right (by linarith : K ≤ s + K), max_eq_right (by linarith : -K ≤ K),
      min_eq_right h]
    ring

/-- The negative part `min(w, 0)` of a bounded `w ∈ W^{1,p}(Ω)` on a bounded open `Ω` lies in
`W^{1,p}(Ω)`, with gradient `1_{w < 0} ∇w`. -/
theorem DF4_negPart {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)]
    (w : SobolevSpace Ω p) {K : ℝ} (hK : 0 < K)
    (hw : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |w.value x| ≤ K) :
    ∃ y : SobolevSpace Ω p,
      y.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => min (w.value x) 0) ∧
      y.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => if w.value x < 0 then w.grad x else 0) := by
  have hp : 1 ≤ p := Fact.out
  obtain ⟨hv1, -, hw1⟩ := memSobolev_const Ω hΩ hp 1
  have hmem : HasWeakGradient Ω (⇑(hv1.toLp _))
      (fun x i => (0 : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) x i) := by
    refine PLaplace.hasWeakGradient_congr_ae hw1 hv1.coeFn_toLp.symm ?_
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ)))] with x hx
    funext i
    rw [hx]
    rfl
  let one : SobolevSpace Ω p := ⟨WithLp.toLp _ (hv1.toLp _, 0), hmem⟩
  have hone_v : one.value = hv1.toLp _ := rfl
  have hone_g : one.grad = 0 := rfl
  obtain ⟨t, ht, -⟩ := exists_truncation K hK (w + K • one)
  have e2 : (w + K • one).value = w.value + K • one.value := rfl
  have e3 : (w + K • one).grad = w.grad := by
    change w.grad + K • one.grad = w.grad
    rw [hone_g, smul_zero, add_zero]
  obtain ⟨ht1, ht2⟩ := ht
  rw [e2] at ht1
  rw [e2, e3] at ht2
  -- pointwise, `(w + K) = w + K` and it is `≥ 0`
  have hsum : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      (w.value + K • one.value) x = w.value x + K := by
    filter_upwards [Lp.coeFn_add w.value (K • one.value), Lp.coeFn_smul K one.value,
      hv1.coeFn_toLp] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, hone_v, h3, smul_eq_mul, mul_one]
  refine ⟨t - K • one, ?_, ?_⟩
  · have e : (t - K • one).value = t.value - K • one.value := rfl
    rw [e]
    filter_upwards [Lp.coeFn_sub t.value (K • one.value), Lp.coeFn_smul K one.value,
      ht1, hv1.coeFn_toLp, hw, hsum] with x h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply, h3, h6, h2, Pi.smul_apply, hone_v, h4, smul_eq_mul, mul_one]
    exact DF4_trunc_shift hK h5
  · have e : (t - K • one).grad = t.grad := by
      change t.grad - K • one.grad = t.grad
      rw [hone_g, smul_zero, sub_zero]
    rw [e]
    filter_upwards [ht2, hw, hsum] with x h1 h2 h3
    rw [h1, h3]
    obtain ⟨h4, -⟩ := abs_le.1 h2
    have hiff : |w.value x + K| < K ↔ w.value x < 0 := by
      rw [abs_of_nonneg (by linarith)]
      constructor <;> intro h <;> linarith
    simp only [hiff]

/-- For the class `z` of a test `ψ ∈ C^∞_c(Ω)`, every `y ∈ W^{1,p}(Ω)` with value `min(z, 0)`
lies in `W^{1,p}_0(Ω)`: with a cutoff `χ = 1` on `tsupport ψ` and `K ≥ sup |ψ|`,
`min(ψ, 0) = T_K(ψ + K χ) - K χ`. -/
theorem DF4_negPart_mem_test {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] {z y : SobolevSpace Ω p} (hz : z ∈ DF4_tests Ω p)
    (hy : y.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => min (z.value x) 0)) :
    y ∈ zeroTraceSubspace Ω p := by
  obtain ⟨ψ, hψ, hc, hs, hval, hgrad⟩ := hz
  obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hc
  have hK : 0 < |C| + 1 := by positivity
  have hψK : ∀ x, |ψ x| ≤ |C| + 1 := fun x => by
    have := hC x
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self C]
  obtain ⟨χ, hχ, hχc, hχs, hχ01, U, -, hKU, -, hχU⟩ := exists_smooth_cutoff_eq_one Ω.isOpen hc hs
  obtain ⟨c, hcv, hcg⟩ := DF4_exists_test (Ω := Ω) (r := p) hχ hχc
  have hc0 : c ∈ zeroTraceSubspace Ω p :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨χ, hχ, hχc, hχs, hcv, hcg⟩)
  have hz0 : z ∈ zeroTraceSubspace Ω p :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ψ, hψ, hc, hs, hval, hgrad⟩)
  have hs0 : z + (|C| + 1) • c ∈ zeroTraceSubspace Ω p :=
    Submodule.add_mem _ hz0 (Submodule.smul_mem _ _ hc0)
  obtain ⟨t, ht, -⟩ := exists_truncation (|C| + 1) hK (z + (|C| + 1) • c)
  have ht0 : t ∈ zeroTraceSubspace Ω p := truncW_mem_zero (|C| + 1) hK hs0 ht
  have hy' : t - (|C| + 1) • c ∈ zeroTraceSubspace Ω p :=
    Submodule.sub_mem _ ht0 (Submodule.smul_mem _ _ hc0)
  have heq : y = t - (|C| + 1) • c := by
    apply DF4_ext_of_value
    have e : (t - (|C| + 1) • c).value = t.value - (|C| + 1) • c.value := rfl
    have e2 : (z + (|C| + 1) • c).value = z.value + (|C| + 1) • c.value := rfl
    have ht1 := ht.1
    rw [e2] at ht1
    rw [e]
    filter_upwards [hy, Lp.coeFn_sub t.value ((|C| + 1) • c.value),
      Lp.coeFn_smul (|C| + 1) c.value, ht1, hcv, hval,
      Lp.coeFn_add z.value ((|C| + 1) • c.value)] with x h1 h2 h3 h4 h5 h6 h7
    rw [h1, h2, Pi.sub_apply, h4, h7, Pi.add_apply, h3, Pi.smul_apply, h5, h6, smul_eq_mul]
    by_cases hx : ψ x = 0
    · obtain ⟨hχ0, hχ1⟩ := hχ01 x
      have hle : (|C| + 1) * χ x ≤ |C| + 1 := mul_le_of_le_one_right hK.le hχ1
      have hge : 0 ≤ (|C| + 1) * χ x := mul_nonneg hK.le hχ0
      rw [hx, zero_add, min_self]
      simp only [trunc]
      rw [min_eq_left hle, max_eq_right (by linarith)]
      ring
    · have hx1 : χ x = 1 := hχU x (hKU (subset_tsupport _ hx))
      rw [hx1, mul_one]
      exact (DF4_trunc_shift hK (hψK x)).symm
  rw [heq]
  exact hy'

/-- The negative part of a bounded `v ∈ W^{1,p}_0(Ω)` whose gradient vanishes a.e. on `{v = 0}`
lies in `W^{1,p}_0(Ω)`: approximate `v` by test classes `z_j` converging a.e.; the negative parts
`min(z_j, 0) ∈ W^{1,p}_0(Ω)` converge to `min(v, 0)` in the graph norm, by dominated convergence
for the gradient defect `(1_{z_j < 0} - 1_{v < 0}) ∇v`. -/
theorem DF4_negPart_mem {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)]
    {v y : SobolevSpace Ω p} (hv : v ∈ zeroTraceSubspace Ω p)
    (h0 : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), v.value x = 0 → v.grad x = 0)
    (hyv : y.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => min (v.value x) 0))
    (hyg : y.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => if v.value x < 0 then v.grad x else 0)) :
    y ∈ zeroTraceSubspace Ω p := by
  have hp : 1 ≤ p := Fact.out
  have hp0 : 0 < p := by linarith
  have hv' : v ∈ closure (DF4_tests Ω p) := by
    have e : zeroTraceSubspace Ω p = (Submodule.span ℝ (DF4_tests Ω p)).topologicalClosure := rfl
    rw [e, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hv
    exact closure_mono DF4_span_subset hv
  obtain ⟨z₀, hz₀S, hz₀lim⟩ := mem_closure_iff_seq_limit.1 hv'
  have hcv : Continuous fun w : SobolevSpace Ω p => w.value :=
    continuous_fst.comp ((WithLp.homeomorphProd _ _ _).continuous.comp continuous_subtype_val)
  have hcg : Continuous fun w : SobolevSpace Ω p => w.grad :=
    continuous_snd.comp ((WithLp.homeomorphProd _ _ _).continuous.comp continuous_subtype_val)
  -- a subsequence whose values converge a.e.
  have hval0 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 ((hcv.tendsto v).comp hz₀lim)
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by simpa using hp0) hval0).exists_seq_tendsto_ae
  set z : ℕ → SobolevSpace Ω p := fun j => z₀ (ns j) with hzdef
  have hzS : ∀ j, z j ∈ DF4_tests Ω p := fun j => hz₀S (ns j)
  have hzlim : Tendsto z atTop (𝓝 v) := hz₀lim.comp hns.tendsto_atTop
  have hbd : ∀ j, ∃ K : ℝ, 0 < K ∧
      ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |(z j).value x| ≤ K := by
    intro j
    obtain ⟨ψ, hψ, hc, -, hval, -⟩ := hzS j
    obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hc
    refine ⟨|C| + 1, by positivity, hval.mono fun x hx => ?_⟩
    rw [hx]
    have := hC x
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self C]
  choose K hK hzK using hbd
  choose yj hyjv hyjg using fun j => DF4_negPart Ω hΩ (z j) (hK j) (hzK j)
  have hyj0 : ∀ j, yj j ∈ zeroTraceSubspace Ω p := fun j =>
    DF4_negPart_mem_test (hzS j) (hyjv j)
  refine (zeroTraceSubspace_isClosed Ω p).mem_of_tendsto
    (DF4_tendsto_of_components ?_ ?_) (Eventually.of_forall hyj0)
  · rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hzv := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 ((hcv.tendsto v).comp hzlim)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzv
      (fun _ => zero_le) (fun j => ?_)
    refine eLpNorm_mono_ae ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [hyjv j, hyv] with x h1 h2
    simp only [Pi.sub_apply, Function.comp_apply]
    rw [h1, h2, Real.norm_eq_abs, Real.norm_eq_abs]
    have := abs_min_sub_min_le_max ((z j).value x) 0 (v.value x) 0
    rwa [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at this
  · rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hzg := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 ((hcg.tendsto v).comp hzlim)
    set b : ℕ → (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun j =>
      {x | (z j).value x < 0}.indicator ⇑v.grad - {x | v.value x < 0}.indicator ⇑v.grad
      with hb
    have hbm : ∀ j, AEStronglyMeasurable (b j) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      fun j => ((Lp.aestronglyMeasurable v.grad).indicator
        (measurableSet_lt (Lp.stronglyMeasurable _).measurable measurable_const)).sub
        ((Lp.aestronglyMeasurable v.grad).indicator
          (measurableSet_lt (Lp.stronglyMeasurable _).measurable measurable_const))
    have hbt : Tendsto (fun j => eLpNorm (b j) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0) := by
      refine DF4_tendsto_eLpNorm_of_dominated hp0 b hbm (fun x => ‖v.grad x‖)
        (Lp.memLp v.grad).norm (fun j => Eventually.of_forall fun x => ?_) ?_
      · simp only [hb, Pi.sub_apply, Set.indicator_apply, Set.mem_ofPred_eq]
        split_ifs <;> simp
      · filter_upwards [hae, h0] with x hx hx0
        have hx' : Tendsto (fun j => (z j).value x) atTop (𝓝 (v.value x)) := hx
        refine tendsto_const_nhds.congr' ?_
        rcases lt_trichotomy (v.value x) 0 with hlt | heq | hgt
        · filter_upwards [hx'.eventually (gt_mem_nhds hlt)] with j hj
          simp [hb, hj, hlt]
        · refine Eventually.of_forall fun j => ?_
          simp [hb, Set.indicator_apply, hx0 heq]
        · filter_upwards [hx'.eventually (lt_mem_nhds hgt)] with j hj
          simp [hb, not_lt.2 hj.le, not_lt.2 hgt.le]
    have hsum := hzg.add hbt
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) (fun j => ?_)
    have hA : AEStronglyMeasurable (⇑(z j).grad - ⇑v.grad)
        (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      (Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)
    calc eLpNorm (⇑(yj j).grad - ⇑y.grad) (ENNReal.ofReal p)
          (volume.restrict (Ω : Set (Fin n → ℝ)))
        ≤ eLpNorm (fun x => ‖(⇑(z j).grad - ⇑v.grad) x‖ + ‖b j x‖) (ENNReal.ofReal p)
          (volume.restrict (Ω : Set (Fin n → ℝ))) := by
          refine eLpNorm_mono_ae_real
            ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)) ?_
          filter_upwards [hyjg j, hyg] with x h1 h2
          rw [Pi.sub_apply, h1, h2, Pi.sub_apply]
          simp only [hb, Pi.sub_apply, Set.indicator_apply, Set.mem_ofPred_eq]
          split_ifs
          · simp
          · simp only [sub_zero]
            calc ‖(z j).grad x‖ = ‖((z j).grad x - v.grad x) + v.grad x‖ := by
                  rw [sub_add_cancel]
              _ ≤ ‖(z j).grad x - v.grad x‖ + ‖v.grad x‖ := norm_add_le _ _
          · simp only [zero_sub, norm_neg]
            linarith [norm_nonneg ((z j).grad x - v.grad x)]
          · simp only [sub_zero, norm_zero]
            positivity
      _ ≤ eLpNorm (fun x => ‖(⇑(z j).grad - ⇑v.grad) x‖) (ENNReal.ofReal p)
            (volume.restrict (Ω : Set (Fin n → ℝ))) +
          eLpNorm (fun x => ‖b j x‖) (ENNReal.ofReal p)
            (volume.restrict (Ω : Set (Fin n → ℝ))) :=
          eLpNorm_add_le (f := fun x => ‖(⇑(z j).grad - ⇑v.grad) x‖)
            (g := fun x => ‖b j x‖) (by simpa using hp)
      _ = eLpNorm (⇑(z j).grad - ⇑v.grad) (ENNReal.ofReal p)
            (volume.restrict (Ω : Set (Fin n → ℝ))) +
          eLpNorm (b j) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
          rw [eLpNorm_norm, eLpNorm_norm]
          all_goals first | exact hA | exact hbm j

/-- The gradient of the truncation class `v` of `T_k u` vanishes a.e. on `{v = 0}`: on that set
`u = 0`, so `∇v = G = ∇v_t` for every `t > 0`, and the energy bound gives
`ν ∫_{v = 0} |∇v|^p ≤ t |μ|(Ω) → 0`. -/
theorem DF4_grad_zero {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p) {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {ν M : ℝ} (hν : 0 < ν)
    (hrep : ∀ (k : ℝ) (hk : 0 < k), ∃ v ∈ zeroTraceSubspace Ω p,
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) ∧
      (fun x => WithLp.ofLp (v.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |u x| < k}.indicator G)
    (hen : ∀ (k : ℝ) (hk : 0 < k) (v : SobolevSpace Ω p), v ∈ zeroTraceSubspace Ω p →
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      ν * ∫ x in (Ω : Set (Fin n → ℝ)), len (WithLp.ofLp (v.grad x)) ^ p ≤ k * M)
    (v : SobolevSpace Ω p) (k : ℝ) (hk : 0 < k)
    (hvv : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)))
    (hvg : (fun x => WithLp.ofLp (v.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      {x | |u x| < k}.indicator G) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), v.value x = 0 → v.grad x = 0 := by
  have hp0 : 0 < p := by linarith
  set q : (Fin n → ℝ) → ENNReal := {x | v.value x = 0}.indicator
    (fun x => ENNReal.ofReal (‖v.grad x‖ ^ p)) with hq
  have hqm : Measurable q :=
    (((Lp.stronglyMeasurable v.grad).measurable.norm.pow_const p).ennreal_ofReal).indicator
      (measurableSet_eq_fun (Lp.stronglyMeasurable v.value).measurable measurable_const)
  have hbound : ∀ j : ℕ, ∫⁻ x, q x ∂(volume.restrict (Ω : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal ((1 / ((j : ℝ) + 1)) * k * M / ν) := by
    intro j
    have ht : 0 < (1 / ((j : ℝ) + 1)) * k := by positivity
    obtain ⟨w, hw, hwv, hwg⟩ := hrep _ ht
    have hle : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        q x ≤ ENNReal.ofReal (‖w.grad x‖ ^ p) := by
      filter_upwards [hvv, hvg, hwg] with x h1 h2 h3
      by_cases hx : v.value x = 0
      · rw [hq, Set.indicator_of_mem (show x ∈ {x | v.value x = 0} from hx)]
        have hu : u x = 0 := by
          rw [h1] at hx
          simp only [trunc, max_def, min_def] at hx
          split_ifs at hx <;> linarith
        have e : v.grad x = w.grad x := by
          apply WithLp.ofLp_injective
          rw [h2, h3, Set.indicator_of_mem (show x ∈ {x | |u x| < k} by simp [hu, hk]),
            Set.indicator_of_mem (show x ∈ {x | |u x| < (1 / ((j : ℝ) + 1)) * k} by
              change |u x| < (1 / ((j : ℝ) + 1)) * k
              rw [hu, abs_zero]
              exact ht)]
        rw [e]
      · rw [hq, Set.indicator_of_notMem (show x ∉ {x | v.value x = 0} from hx)]
        exact zero_le
    have hint : Integrable (fun x => ‖w.grad x‖ ^ p) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
      have h := (Lp.memLp w.grad).integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
      rwa [ENNReal.toReal_ofReal hp0.le] at h
    calc ∫⁻ x, q x ∂(volume.restrict (Ω : Set (Fin n → ℝ)))
        ≤ ∫⁻ x, ENNReal.ofReal (‖w.grad x‖ ^ p) ∂(volume.restrict (Ω : Set (Fin n → ℝ))) :=
          lintegral_mono_ae hle
      _ = ENNReal.ofReal (∫ x, ‖w.grad x‖ ^ p ∂(volume.restrict (Ω : Set (Fin n → ℝ)))) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (Eventually.of_forall fun x => by positivity)).symm
      _ ≤ ENNReal.ofReal ((1 / ((j : ℝ) + 1)) * k * M / ν) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [le_div_iff₀ hν]
          have := hen _ ht w hw hwv
          simp only [← norm_ofLp_eq_len] at this
          linarith
  have hlim : Tendsto (fun j : ℕ => ENNReal.ofReal ((1 / ((j : ℝ) + 1)) * k * M / ν)) atTop
      (𝓝 0) := by
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat.mul_const k).mul_const M).div_const ν
    rw [zero_mul, zero_mul, zero_div] at h
    simpa using ENNReal.tendsto_ofReal h
  have hq0 : ∫⁻ x, q x ∂(volume.restrict (Ω : Set (Fin n → ℝ))) = 0 :=
    le_antisymm (ge_of_tendsto' hlim hbound) bot_le
  have hae := (lintegral_eq_zero_iff hqm).1 hq0
  filter_upwards [hae] with x hx hx0
  rw [hq, Pi.zero_apply, Set.indicator_of_mem (show x ∈ {x | v.value x = 0} from hx0),
    ENNReal.ofReal_eq_zero] at hx
  by_contra hne
  have := Real.rpow_pos_of_pos (norm_pos_iff.2 hne) p
  linarith

/-- `h(t) = max(min(t, 0), -1)`: Mathlib's totalized derivative is `1` on `(-1, 0)` and `0`
elsewhere, also at the kinks `-1` and `0`, a global minimum and a global maximum. -/
theorem DF4_deriv (t : ℝ) :
    deriv (fun s : ℝ => max (min s 0) (-1)) t = if -1 < t ∧ t < 0 then 1 else 0 := by
  split_ifs with ht
  · have hev : (fun s : ℝ => max (min s 0) (-1)) =ᶠ[𝓝 t] id := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      simp only [id]
      rw [min_eq_left hs.2.le, max_eq_left hs.1.le]
    rw [hev.deriv_eq, deriv_id]
  · rcases le_or_gt 0 t with h0 | h0
    · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s => ?_)
      simp only
      rw [min_eq_right h0, max_eq_left (by norm_num : (-1 : ℝ) ≤ 0)]
      exact max_le (min_le_right _ _) (by norm_num)
    · have h1 : t ≤ -1 := by
        by_contra hc
        exact ht ⟨not_le.1 hc, h0⟩
      refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => ?_)
      simp only
      rw [min_eq_left h0.le, max_eq_right h1]
      exact le_max_right _ _

end PLaplace.DMOP

end DF4Helpers

open MeasureTheory Filter Topology
open scoped ContDiff BoundedContinuousFunction NNReal

namespace PLaplace.DMOP

/-- The target on any bounded open `Ω`, with the exponent bound `1 ≤ r` of the `W^{1,r}` factor
given as an argument `hrr`. -/
theorem DF4_main {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ))
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν Λ : ℝ) (k₀ : (Fin n → ℝ) → ℝ)
    (ha : IsCaratheodory Ω a) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfield : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      (∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z ∧
        len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1))) ∧
      ∀ z y : Fin n → ℝ, z ≠ y → 0 < dot (a x z - a x y) (z - y))
    (m : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hd : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩ
      (m : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure μd μp μm)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hT : IsTail hn Ω hΩ p hp a μd μp μm u G U) (hrr : ∀ r : ℝ, (n : ℝ) < r → 1 ≤ r) :
    (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ u x) ∧ μm = 0 ∧
      ∀ (r : ℝ) (hr : (n : ℝ) < r) (φ : (Fin n → ℝ) → ℝ) (Gφ : (Fin n → ℝ) → (Fin n → ℝ))
        (h : ℝ → ℝ) (M : ℝ), 0 < M →
        MemSobolev Ω r (hrr r hr) φ Gφ →
        MemLp φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
        ContinuousOn φ (Ω : Set (Fin n → ℝ)) →
        (∃ L : ℝ≥0, LipschitzWith L h) → (∀ t : ℝ, M ≤ t → h t = h M) →
        (∀ t : ℝ, t ≤ -M → h t = h (-M)) →
        (∃ w ∈ zeroTraceSubspace Ω p,
          w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => h (u x) * φ x)) →
        Integrable (fun x => deriv h (u x) * φ x * dot (a x (G x)) (G x))
            (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
          Integrable (fun x => h (u x) * dot (a x (G x)) (Gφ x))
            (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
          μd.Integrable (fun x => h ((max ((-M : ℝ) : EReal)
            (min (M : EReal) (U (x : Fin n → ℝ)))).toReal) * φ x) ∧
          Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => φ x)
            (μp : Measure ↥(Problem.dirichlet.carrier Ω)) ∧
          (∫ x in (Ω : Set (Fin n → ℝ)), deriv h (u x) * φ x * dot (a x (G x)) (G x)) +
              ∫ x in (Ω : Set (Fin n → ℝ)), h (u x) * dot (a x (G x)) (Gφ x) =
            (∫ᵛ x, h ((max ((-M : ℝ) : EReal) (min (M : EReal) (U (x : Fin n → ℝ)))).toReal) *
                φ x ∂<•μd) +
              h M * ∫ x, φ (x : Fin n → ℝ) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω)) := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : 0 < p := by linarith
  obtain ⟨hμm, A, -, hμd⟩ := DF4_positive_split m hd
  have hP := isProduct_of_isTail hn Ω hΩ p hp hpn a ν Λ k₀ ha hν hΛ hk₀ hfield _ μd μp μm hd hT
  obtain ⟨hen, -⟩ :=
    energy_and_qe_finite_of_isTail hn Ω hΩ p hp hpn a ν Λ k₀ ha hν hΛ hk₀ hfield _ μd μp μm hd hT
  subst hμm
  refine ⟨?_, rfl, ?_⟩
  swap
  · intro r hr φ Gφ h M hM hφ hφt hφc hL hM1 hM2 hw
    obtain ⟨i1, i2, i3, i4, -, heq⟩ := hP.2.2 r hr φ Gφ h M hM hφ hφt hφc hL hM1 hM2 hw
    refine ⟨i1, i2, i3, i4, ?_⟩
    rw [heq]
    simp only [FiniteMeasure.toMeasure_zero, integral_zero_measure, mul_zero, sub_zero]
  -- `u ≥ 0`: the product identity with `φ = 1`, `h = max(min(·, 0), -1)`, `M = 1`
  obtain ⟨⟨-, -, -, -, hrep⟩, -, -⟩ := hT
  obtain ⟨v, hv, hvv, hvg, -⟩ := hrep 1 one_pos
  have h0 := DF4_grad_zero hp hν
    (fun k hk => by
      obtain ⟨w, hw, hw1, hw2, -⟩ := hrep k hk
      exact ⟨w, hw, hw1, hw2⟩) hen v 1 one_pos hvv hvg
  have hb : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |v.value x| ≤ 1 :=
    hvv.mono fun x hx => by
      rw [hx]
      exact abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  obtain ⟨y, hyv, hyg⟩ := DF4_negPart Ω hΩ v one_pos hb
  have hy0 : y ∈ zeroTraceSubspace Ω p := DF4_negPart_mem hΩ hv h0 hyv hyg
  have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr1 : (n : ℝ) < (n : ℝ) + 1 := by linarith
  have hconst := memSobolev_const Ω hΩ (r := (n : ℝ) + 1) (by linarith) 1
  have hLip : ∃ L : ℝ≥0, LipschitzWith L (fun s : ℝ => max (min s 0) (-1)) :=
    ⟨1, (LipschitzWith.id.min_const 0).max_const (-1)⟩
  have hhi : ∀ t : ℝ, 1 ≤ t →
      (fun s : ℝ => max (min s 0) (-1)) t = (fun s : ℝ => max (min s 0) (-1)) 1 := by
    intro t ht
    simp only
    rw [min_eq_right (by linarith), min_eq_right (by norm_num)]
  have hlo : ∀ t : ℝ, t ≤ -1 →
      (fun s : ℝ => max (min s 0) (-1)) t = (fun s : ℝ => max (min s 0) (-1)) (-1) := by
    intro t ht
    simp only
    rw [min_eq_left (by linarith), max_eq_right ht, min_eq_left (by norm_num), max_self]
  have hwy : ∃ w ∈ zeroTraceSubspace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => (fun s : ℝ => max (min s 0) (-1)) (u x) * (fun _ => (1 : ℝ)) x) := by
    refine ⟨y, hy0, ?_⟩
    filter_upwards [hyv, hvv] with x h1 h2
    rw [h1, h2, mul_one]
    simp only [trunc, max_def, min_def]
    split_ifs <;> linarith
  obtain ⟨i1, -, -, -, -, heq⟩ := hP.2.2 ((n : ℝ) + 1) hr1 (fun _ => 1) (fun _ => 0)
    (fun s : ℝ => max (min s 0) (-1)) 1 one_pos hconst (memLp_top_const 1) continuousOn_const
    hLip hhi hlo hwy
  -- the right side is `≤ 0`
  have hdot0 : ∀ z : Fin n → ℝ, dot z 0 = 0 := fun z => by simp [dot]
  simp only [hdot0, mul_zero, integral_zero, add_zero, mul_one] at heq
  have hRHS : (∫ᵛ x, max (min (max ((-1 : ℝ) : EReal)
      (min ((1 : ℝ) : EReal) (U (x : Fin n → ℝ)))).toReal 0) (-1) ∂<•μd) ≤ 0 := by
    rw [hμd, VectorMeasure.integral_toSignedMeasure]
    exact integral_nonpos fun x => max_le (min_le_right _ _) (by norm_num)
  have hI : ∫ x in (Ω : Set (Fin n → ℝ)),
      deriv (fun s : ℝ => max (min s 0) (-1)) (u x) * dot (a x (G x)) (G x) ≤ 0 := by
    rw [heq]
    have hz : max (min (1 : ℝ) 0) (-1) = 0 := by norm_num
    rw [hz, zero_mul, add_zero]
    simp only [FiniteMeasure.toMeasure_zero, integral_zero_measure, mul_zero, sub_zero]
    exact hRHS
  -- the left side dominates `ν ∫ |∇y|^p`
  have hgle : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ν * ‖y.grad x‖ ^ p ≤
      deriv (fun s : ℝ => max (min s 0) (-1)) (u x) * dot (a x (G x)) (G x) := by
    filter_upwards [hyg, hvg, hvv, hfield] with x h1 h2 h3 hf
    have hcoer := (hf.2.1 (G x)).1
    have hlen0 : 0 ≤ ν * len (G x) ^ p := by
      unfold len
      positivity
    have hdot0 : 0 ≤ dot (a x (G x)) (G x) := hlen0.trans hcoer
    rw [DF4_deriv, h1]
    by_cases hu : -1 < u x ∧ u x < 0
    · have hvn : v.value x < 0 := by
        rw [h3]
        simp only [trunc]
        rw [min_eq_left (by linarith [hu.2]), max_eq_right hu.1.le]
        exact hu.2
      simp only [hu, hvn, and_self, ite_true, one_mul]
      rw [norm_ofLp_eq_len, h2,
        Set.indicator_of_mem (show x ∈ {x | |u x| < 1} from abs_lt.2 ⟨hu.1, by linarith [hu.2]⟩)]
      exact hcoer
    · have hgz : (if v.value x < 0 then v.grad x else 0) = 0 := by
        by_cases hvn : v.value x < 0
        · have hu1 : u x ≤ -1 := by
            rw [h3] at hvn
            simp only [trunc, max_def, min_def] at hvn
            by_contra hc
            apply hu
            constructor
            · linarith
            · split_ifs at hvn <;> linarith
          simp only [hvn, ite_true]
          apply WithLp.ofLp_injective
          rw [h2, Set.indicator_of_notMem (show x ∉ {x | |u x| < 1} by
            change ¬ |u x| < 1
            rw [abs_of_neg (by linarith)]
            linarith)]
          rfl
        · simp [hvn]
      simp only [hu, ite_false, zero_mul]
      rw [hgz, norm_zero, Real.zero_rpow hp0.ne', mul_zero]
  have hgi : Integrable (fun x => ν * ‖y.grad x‖ ^ p) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have h := (Lp.memLp y.grad).integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at h
    exact h.const_mul ν
  have i1' : Integrable (fun x => deriv (fun s : ℝ => max (min s 0) (-1)) (u x) *
      dot (a x (G x)) (G x)) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    simpa only [mul_one] using i1
  have hint0 : ∫ x in (Ω : Set (Fin n → ℝ)), ν * ‖y.grad x‖ ^ p = 0 :=
    le_antisymm ((integral_mono_ae hgi i1' hgle).trans hI)
      (integral_nonneg fun x => by positivity)
  have hg0 := (integral_eq_zero_iff_of_nonneg (fun x => by positivity) hgi).1 hint0
  have hyg0 : ⇑y.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] 0 := by
    filter_upwards [hg0] with x hx
    rw [Pi.zero_apply, mul_eq_zero] at hx
    rcases hx with hx | hx
    · exact absurd hx hν.ne'
    · by_contra hne
      have := Real.rpow_pos_of_pos (norm_pos_iff.2 hne) p
      linarith
  -- zero-trace Poincaré: `y = 0`
  obtain ⟨C, hC⟩ := norm_le_grad_of_memW10_boundedOpen (by omega : 1 ≤ n) p Ω hΩ
  have hP0 := hC ⟨y, hy0⟩
  simp only at hP0
  rw [eLpNorm_congr_ae hyg0, eLpNorm_zero, mul_zero, nonpos_iff_eq_zero,
    eLpNorm_eq_zero_iff (by simpa using hp0)] at hP0
  filter_upwards [hP0, hyv, hvv] with x h1 h2 h3
  rw [h1, Pi.zero_apply] at h2
  have hv0 : 0 ≤ v.value x := min_eq_right_iff.1 h2.symm
  rw [h3] at hv0
  simp only [trunc, max_def, min_def] at hv0
  split_ifs at hv0 <;> linarith

/-- On an open Euclidean ball `Ω = B(c, R)`, a tail solution for the capacitary decomposition of
a finite positive datum `m` has `u ≥ 0` a.e., `μm = 0`, and the product formula with the single
polar term `h(M) ∫ φ dμp`. -/
theorem nonneg_product_on_ball {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ)) (c : Fin n → ℝ) (R : ℝ) (hR : 0 < R)
    (hball : (Ω : Set (Fin n → ℝ)) = euclidBall c R)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν Λ : ℝ) (k₀ : (Fin n → ℝ) → ℝ)
    (ha : IsCaratheodory Ω a) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfield : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      (∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z ∧
        len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1))) ∧
      ∀ z y : Fin n → ℝ, z ≠ y → 0 < dot (a x z - a x y) (z - y))
    (m : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hd : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩ
      (m : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure μd μp μm)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hT : IsTail hn Ω hΩ p hp a μd μp μm u G U) :
    (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ u x) ∧ μm = 0 ∧
      ∀ (r : ℝ) (hr : (n : ℝ) < r) (φ : (Fin n → ℝ) → ℝ) (Gφ : (Fin n → ℝ) → (Fin n → ℝ))
        (h : ℝ → ℝ) (M : ℝ), 0 < M →
        MemSobolev Ω r
          (by have _h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
              linarith) φ Gφ →
        MemLp φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
        ContinuousOn φ (Ω : Set (Fin n → ℝ)) →
        (∃ L : ℝ≥0, LipschitzWith L h) → (∀ t : ℝ, M ≤ t → h t = h M) →
        (∀ t : ℝ, t ≤ -M → h t = h (-M)) →
        (∃ w ∈ zeroTraceSubspace Ω p,
          w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => h (u x) * φ x)) →
        Integrable (fun x => deriv h (u x) * φ x * dot (a x (G x)) (G x))
            (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
          Integrable (fun x => h (u x) * dot (a x (G x)) (Gφ x))
            (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
          μd.Integrable (fun x => h ((max ((-M : ℝ) : EReal)
            (min (M : EReal) (U (x : Fin n → ℝ)))).toReal) * φ x) ∧
          Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => φ x)
            (μp : Measure ↥(Problem.dirichlet.carrier Ω)) ∧
          (∫ x in (Ω : Set (Fin n → ℝ)), deriv h (u x) * φ x * dot (a x (G x)) (G x)) +
              ∫ x in (Ω : Set (Fin n → ℝ)), h (u x) * dot (a x (G x)) (Gφ x) =
            (∫ᵛ x, h ((max ((-M : ℝ) : EReal) (min (M : EReal) (U (x : Fin n → ℝ)))).toReal) *
                φ x ∂<•μd) +
              h M * ∫ x, φ (x : Fin n → ℝ) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω)) := by
  -- the ball is not needed beyond boundedness
  have _ := hR
  have _ := hball
  exact DF4_main hn Ω hΩ p hp hpn a ν Λ k₀ ha hν hΛ hk₀ hfield m μd μp μm hd hT
    (fun r hr => le_trans (by norm_num) ((show (2 : ℝ) ≤ n by exact_mod_cast hn).trans hr.le))

end PLaplace.DMOP

end
