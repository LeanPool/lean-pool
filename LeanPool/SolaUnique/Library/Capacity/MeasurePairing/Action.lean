/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.QE
public import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.Extension
public import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.Diffuse
public import LeanPool.SolaUnique.Library.Classical.SmoothMeasureApprox.Bounded
public import LeanPool.SolaUnique.Library.Sobolev.Weak.ZeroExtension
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz
public import LeanPool.SolaUnique.Library.Capacity.Representative.Subsequence
public import LeanPool.SolaUnique.Library.Capacity.Representative.Existence
public import LeanPool.SolaUnique.Library.Capacity.Representative.Unique
public import LeanPool.SolaUnique.Library.Capacity.Outer.Basic
public import LeanPool.SolaUnique.Library.Potential.WolffEnergyDual.Defs
public import LeanPool.SolaUnique.Library.Potential.WolffEnergyDual.TestDensity
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Positive
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousRep
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
public import LeanPool.SolaUnique.Library.Common.Sobolev.CarrierMeasures

/-!
# The dual action on bounded zero-trace functions by quasi continuous values

On a bounded open `D ⊆ ℝⁿ`, `n ≥ 1`, `1 < p`, let `L` be a continuous linear functional on
`W^{1,p}_0(D)` that agrees on smooth tests with a finite positive measure `μ` on `D`. Then
`L w = ∫ f dμ` for every essentially bounded `w ∈ W^{1,p}_0(D)` and every quasi continuous
representative `f` of its zero extension, and `f` is `μ`-integrable on `D`
`energyExtension_apply`.

* `μ` is diffuse: `|∫ φ dμ| = |L w_φ| ≤ ‖L‖ ‖w_φ‖` on smooth tests, so `diffuse_of_testBound`
applies with `A = ‖L‖₊`.
* `PLaplace.exists_bounded_smooth_approx` gives smooth tests `φ_j`, with classes `w_j → w`
  and `|φ_j| ≤ M`. `PLaplace.exists_zeroExtension` gives the zero-extension isometry `Z`, so
  `Z w_j → Z w`. Each `φ_j` is continuous, hence quasi continuous
  (`isQuasiContinuousOn_of_continuous`),
  and equals the value of `Z w_j` a.e. `indicator_ae_eq_of_tsupport_subset`; `f` is a quasi
  continuous
  representative of `Z w`, whose value agrees a.e. with that of `wExt`.
* `exists_subseq_qe_tendsto` gives a subsequence with `φ_{k_j} → f` quasi everywhere; by
  monotonicity of the capacity (`capacity_mono`) the failure set in `D` is polar, so
  `ae_of_qe_of_diffuse` turns the convergence into `μ`-a.e. convergence on `D`. Hence `f` is
  `μ`-a.e. strongly measurable and bounded by `M`, so integrable, and dominated convergence gives
  `∫ φ_{k_j} dμ → ∫ f dμ`, while `L w_{k_j} → L w` by continuity.

The subsequence converges quasi everywhere directly to the given representative `f`.
-/

public section

section EP5Helpers

open MeasureTheory Filter Topology
open scoped ContDiff NNReal

namespace PLaplace.Capacity

end PLaplace.Capacity

end EP5Helpers

open MeasureTheory Filter Topology
open scoped ContDiff NNReal

namespace PLaplace.Capacity

/-- On a bounded open `D`, every continuous linear functional on `W^{1,p}_0(D)` agreeing on smooth
tests with a finite positive measure `μ` evaluates each bounded `w ∈ W^{1,p}_0(D)` as the
`μ`-integral of any quasi continuous representative `f` of the zero extension of `w`, and the
restriction of `f` to `D` is `μ`-integrable. -/
theorem energyExtension_apply {n : ℕ} (hn : 0 < n) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (D : TopologicalSpace.Opens (Fin n → ℝ)) (hD : Bornology.IsBounded (D : Set (Fin n → ℝ)))
    (μ : Measure D) [IsFiniteMeasure μ]
    (L : zeroTraceSubspace D p →L[ℝ] ℝ) (hL : RepresentsOnTests D p μ L)
    (w : zeroTraceSubspace D p)
    (hw : ∃ M : ℝ≥0, ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))),
      |(w : SobolevSpace D p).value x| ≤ M)
    (wExt : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p)
    (hwExt : wExt.value =ᵐ[volume]
      (D : Set (Fin n → ℝ)).indicator ⇑(w : SobolevSpace D p).value)
    (f : (Fin n → ℝ) → ℝ) (hr : IsQuasiContinuousRep p wExt f) :
    Integrable (fun x : D => f x) μ ∧ L w = ∫ x : D, f x ∂μ := by
  have : NeZero n := ⟨hn.ne'⟩
  -- step 1: `μ` is diffuse
  have hdiff : ∀ E : Set D, MeasurableSet E → IsPolar p (Subtype.val '' E) → μ E = 0 := by
    refine diffuse_of_testBound hn hp D hD μ ‖L‖₊ fun φ v hφ hφc hφs hφv hφg => ?_
    rw [← hL φ v hφ hφc hφs hφv hφg, coe_nnNorm, ← Real.norm_eq_abs]
    exact @ContinuousLinearMap.le_opNorm ℝ ℝ _ ℝ _ _ _ _ (zeroTraceSubspace D p).normedSpace _
      (RingHom.id ℝ) _ L v
  -- step 2: bounded smooth approximants
  obtain ⟨M, hM⟩ := hw
  obtain ⟨φ, v, hY, hvw, hφM⟩ := exists_bounded_smooth_approx D hD hp w M hM
  have hφt : ∀ j, ContDiff ℝ ∞ (φ j) ∧ HasCompactSupport (φ j) ∧
      tsupport (φ j) ⊆ (D : Set (Fin n → ℝ)) := fun j => (hY j).1
  -- step 3: quasi-everywhere convergence of a subsequence
  obtain ⟨Z, hZ⟩ := exists_zeroExtension D p
  have hZt : Tendsto (fun j => Z (v j)) atTop (𝓝 (Z w)) :=
    (Z.continuous.tendsto w).comp hvw
  have hfZ : IsQuasiContinuousRep p (Z w) f :=
    ⟨hr.1, hr.2.trans (hwExt.trans (hZ w).1.symm)⟩
  have haZ : ∀ j, IsQuasiContinuousRep p (Z (v j)) (φ j) := fun j =>
    ⟨isQuasiContinuousOn_of_continuous hp _ (hφt j).1.continuous,
      ((indicator_ae_eq_of_tsupport_subset D (hφt j).2.2 (hY j).2.1).symm.trans (hZ (v j)).1.symm)⟩
  obtain ⟨k, hk, hqe⟩ := exists_subseq_qe_tendsto hn hp hZt hfZ haZ
  -- step 4: pass to the limit
  have hpol : IsPolar p (Subtype.val '' {x : D |
      ¬ Tendsto (fun j => φ (k j) x) atTop (𝓝 (f x))}) := by
    refine le_antisymm ((capacity_mono ?_).trans (le_of_eq hqe)) bot_le
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨Set.mem_univ _, hx⟩
  have hlim : ∀ᵐ x : D ∂μ, Tendsto (fun j => φ (k j) x) atTop (𝓝 (f x)) :=
    ae_of_qe_of_diffuse hp (D : Set (Fin n → ℝ)) D.isOpen.measurableSet hdiff hpol
  have hcont : ∀ j, Continuous fun x : D => φ (k j) x := fun j =>
    (hφt (k j)).1.continuous.comp continuous_subtype_val
  have hfm : AEStronglyMeasurable (fun x : D => f x) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hcont j).aestronglyMeasurable) hlim
  have hfb : ∀ᵐ x : D ∂μ, ‖f x‖ ≤ (M : ℝ) := by
    filter_upwards [hlim] with x hx
    rw [Real.norm_eq_abs]
    exact le_of_tendsto' hx.abs fun j => hφM (k j) x
  have hint : Integrable (fun x : D => f x) μ := Integrable.of_bound hfm (M : ℝ) hfb
  refine ⟨hint, ?_⟩
  have hI : Tendsto (fun j => ∫ x : D, φ (k j) x ∂μ) atTop (𝓝 (∫ x : D, f x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (M : ℝ))
      (fun j => (hcont j).aestronglyMeasurable) (integrable_const _)
      (fun j => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact hφM (k j) x) hlim
  have hLv : Tendsto (fun j => L (v (k j))) atTop (𝓝 (L w)) :=
    (L.continuous.tendsto w).comp (hvw.comp hk.tendsto_atTop)
  have heq : (fun j => L (v (k j))) = fun j => ∫ x : D, φ (k j) x ∂μ := by
    funext j
    obtain ⟨h1, h2, h3⟩ := hφt (k j)
    exact hL _ _ h1 h2 h3 (hY (k j)).2.1 (hY (k j)).2.2
  rw [heq] at hLv
  exact tendsto_nhds_unique hLv hI

end PLaplace.Capacity

end
