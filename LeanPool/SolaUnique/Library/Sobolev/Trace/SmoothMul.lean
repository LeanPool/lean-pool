/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.Trace.Defs
public import LeanPool.SolaUnique.Library.Sobolev.Trace.Operator
public import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.AmbientDensity
public import LeanPool.SolaUnique.Library.Sobolev.Product.Multiplier
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Smooth multipliers and the boundary trace

`trace_smooth_mul`: on a bounded Lipschitz domain `Ω ⊆ ℝⁿ`, `n ≥ 2`, `1 ≤ s < ∞`, with `T` the
trace operator, for an ambient `C^∞` function `η` and `u ∈ W^{1,s}(Ω)`, every class `w` with value
`η u` a.e. on `Ω` has `T w = η · T u` `σ`-a.e.

Route.
* `η` and its gradient `H = (∂ᵢη)ᵢ` are bounded on the compact `closure Ω` (`DT5_memLp_top`), and
  `H` is a weak gradient of `η` on `Ω` by integration by parts (`DT5_hasWeakGradient`), so the
  `exists_mul_w1infty` gives the bounded multiplier `M: W^{1,s}(Ω) →L W^{1,s}(Ω)`, `M v = η v`.
* Multiplication by the bounded `η` is a bounded operator `Φ` on `Lˢ(σ)` (the Hölder map of
  `Mathlib`, with `η ∈ L^∞(σ)`).
* For ambient smooth approximants `φ_j` (classes `t_j → u`), `T (M t_j) = η φ_j = Φ (T t_j)` by the
  defining property of the trace operator, so `T (M u) = Φ (T u)` in the limit.
* `w - M u` has value `0` a.e., so its trace vanishes and `T w = T (M u)`.
-/

public section

open MeasureTheory
open scoped ContDiff NNReal

namespace PLaplace

section DT5Helpers

/-- A continuous function is essentially bounded for a measure living on a compact set. -/
theorem DT5_memLp_top {n : ℕ} {E : Type*} [NormedAddCommGroup E] {μ : Measure (Fin n → ℝ)}
    {f : (Fin n → ℝ) → E} (hf : Continuous f) {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hμ : ∀ᵐ x ∂μ, x ∈ K) : MemLp f ⊤ μ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact memLp_top_of_bound hf.aestronglyMeasurable C (hμ.mono fun x hx => hC x hx)

/-- The classical gradient of a smooth function is its weak gradient on any open set. -/
theorem DT5_hasWeakGradient {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    {η : (Fin n → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) :
    HasWeakGradient Ω η (fun x i => fderiv ℝ η x (Pi.single i 1)) := by
  intro i φ hφ hc hs
  beta_reduce
  have hηd : ∀ x, DifferentiableAt ℝ η x := fun x => hη.differentiable (by simp) x
  have hφd : ∀ x, DifferentiableAt ℝ φ x := fun x => hφ.differentiable (by simp) x
  have hDη : Continuous fun x => fderiv ℝ η x (Pi.single i 1) :=
    (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDφ : Continuous fun x => fderiv ℝ φ x (Pi.single i 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcDφ : HasCompactSupport fun x => fderiv ℝ φ x (Pi.single i 1) :=
    hc.fderiv_apply (𝕜 := ℝ) (Pi.single i 1)
  have h1 : Integrable fun x => η x * fderiv ℝ φ x (Pi.single i 1) :=
    (hη.continuous.mul hDφ).integrable_of_hasCompactSupport (hcDφ.mul_left (f := η))
  have h2 : Integrable fun x => fderiv ℝ η x (Pi.single i 1) * φ x :=
    (hDη.mul hφ.continuous).integrable_of_hasCompactSupport
      (hc.mul_left (f := fun x => fderiv ℝ η x (Pi.single i 1)))
  have h3 : Integrable fun x => η x * φ x :=
    (hη.continuous.mul hφ.continuous).integrable_of_hasCompactSupport (hc.mul_left (f := η))
  refine ⟨h1.restrict, h2.restrict, ?_⟩
  have hout1 : ∀ x ∉ (Ω : Set (Fin n → ℝ)), η x * fderiv ℝ φ x (Pi.single i 1) = 0 := by
    intro x hx
    have hx' : x ∉ tsupport φ := fun h => hx (hs h)
    have : fderiv ℝ φ x = 0 :=
      Function.notMem_support.mp fun h => hx' (support_fderiv_subset ℝ h)
    simp [this]
  have hout2 : ∀ x ∉ (Ω : Set (Fin n → ℝ)), fderiv ℝ η x (Pi.single i 1) * φ x = 0 := by
    intro x hx
    have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hs h)
    simp [this]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout1,
    setIntegral_eq_integral_of_forall_compl_eq_zero hout2]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h2 h1 h3
    (fun x _ => hηd x) (fun x _ => hφd x)

/-- The value of a difference is the difference of the values. -/
theorem DT5_value_sub {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ} [Fact (1 ≤ s)]
    (w z : SobolevSpace Ω s) : (w - z).value = w.value - z.value :=
  rfl

end DT5Helpers

/-- For an ambient smooth `η` and `u ∈ W^{1,s}(Ω)`, every class `w` with value `η u` has trace
`η · Tr u` `σ`-a.e.. -/
theorem trace_smooth_mul {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)]
    (T : SobolevSpace Ω s →L[ℝ] Lp ℝ (ENNReal.ofReal s) (surfaceMeasure Ω))
    (hT : IsTraceOperator hn Ω hb hΩ s T) (η : (Fin n → ℝ) → ℝ) (hη : ContDiff ℝ ∞ η)
    (u w : SobolevSpace Ω s)
    (hw : w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => η x * u.value x) :
    (T w : (Fin n → ℝ) → ℝ) =ᵐ[surfaceMeasure Ω] fun x => η x * T u x := by
  have hK : IsCompact (closure (Ω : Set (Fin n → ℝ))) := hb.isCompact_closure
  have hΩK : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), x ∈ closure (Ω : Set (Fin n → ℝ)) :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => subset_closure hx
  have hσK : ∀ᵐ x ∂surfaceMeasure Ω, x ∈ closure (Ω : Set (Fin n → ℝ)) := by
    unfold surfaceMeasure
    exact (ae_restrict_mem isClosed_frontier.measurableSet).mono fun x hx =>
      frontier_subset_closure hx
  -- the multiplier `M` on `W^{1,s}(Ω)`
  have hDη : Continuous fun x => fun i : Fin n => fderiv ℝ η x (Pi.single i 1) :=
    continuous_pi fun i => (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨M, hM, -⟩ := exists_mul_w1infty (r := s) (DT5_memLp_top hη.continuous hK hΩK)
    (DT5_memLp_top hDη hK hΩK) (DT5_hasWeakGradient Ω hη)
  -- multiplication by `η` on `Lˢ(σ)`
  have hησ : MemLp η ⊤ (surfaceMeasure Ω) := DT5_memLp_top hη.continuous hK hσK
  let Φ : Lp ℝ (ENNReal.ofReal s) (surfaceMeasure Ω) →L[ℝ]
      Lp ℝ (ENNReal.ofReal s) (surfaceMeasure Ω) :=
    (ContinuousLinearMap.mul ℝ ℝ).holderL (surfaceMeasure Ω) ⊤ (ENNReal.ofReal s)
      (ENNReal.ofReal s) (hησ.toLp η)
  have hΦ : ∀ g : Lp ℝ (ENNReal.ofReal s) (surfaceMeasure Ω),
      (Φ g : (Fin n → ℝ) → ℝ) =ᵐ[surfaceMeasure Ω] fun x => η x * g x := by
    intro g
    filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := ENNReal.ofReal s)
      (hησ.toLp η) g, hησ.coeFn_toLp] with x h1 h2
    simp only [Φ, ContinuousLinearMap.holderL_apply_apply]
    rw [h1, ContinuousLinearMap.mul_apply', h2]
  -- the smooth approximants
  obtain ⟨φ, _wExt, _sq, t, hφ, _, _, ht, _⟩ := exists_ambient_smooth_approx Ω hb hΩ s u
  have key : ∀ j, T (M (t j)) = Φ (T (t j)) := by
    intro j
    have htv := (hφ j).2.2.2.2.1
    have h1 : (T (M (t j)) : (Fin n → ℝ) → ℝ) =ᵐ[surfaceMeasure Ω] fun x => η x * φ j x := by
      refine hT _ _ (hη.continuous.mul (hφ j).1.continuous).continuousOn ?_
      filter_upwards [(hM (t j)).1, htv] with x h1 h2
      rw [h1, h2]
    have h2 : (T (t j) : (Fin n → ℝ) → ℝ) =ᵐ[surfaceMeasure Ω] φ j :=
      hT _ _ (hφ j).1.continuous.continuousOn htv
    refine Lp.ext ?_
    filter_upwards [h1, h2, hΦ (T (t j))] with x h1 h2 h3
    rw [h1, h3, h2]
  have hlim1 : Filter.Tendsto (fun j => T (M (t j))) Filter.atTop (nhds (T (M u))) :=
    (T.continuous.tendsto _).comp ((M.continuous.tendsto u).comp ht)
  have hlim2 : Filter.Tendsto (fun j => Φ (T (t j))) Filter.atTop (nhds (Φ (T u))) :=
    (Φ.continuous.tendsto _).comp ((T.continuous.tendsto u).comp ht)
  have hfun : (fun j => T (M (t j))) = fun j => Φ (T (t j)) := funext key
  rw [hfun] at hlim1
  have heq : T (M u) = Φ (T u) := tendsto_nhds_unique hlim1 hlim2
  -- `w` and `M u` have the same value, hence the same trace
  have hwM : T w = T (M u) := by
    rw [← sub_eq_zero, ← map_sub]
    have hv : (w - M u).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun _ => (0 : ℝ) := by
      rw [DT5_value_sub]
      filter_upwards [Lp.coeFn_sub w.value (M u).value, hw, (hM u).1] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, sub_self]
    have h0 := hT (w - M u) (fun _ => 0) continuousOn_const hv
    refine Lp.ext ?_
    filter_upwards [h0, Lp.coeFn_zero ℝ (ENNReal.ofReal s) (surfaceMeasure Ω)] with x h1 h2
    rw [h1, h2]
    rfl
  rw [hwM, heq]
  exact hΦ (T u)

end PLaplace

end
