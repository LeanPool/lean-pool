/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Extension by zero

`exists_zeroExtension`: extension by zero is a linear isometry
`W^{1,r}_0(Ω) → W^{1,r}(ℝⁿ)` (the whole space being `⊤: Opens`), whose value and gradient are,
a.e., the indicators of `Ω` times the value and gradient of the argument.

Route. Extension by zero of an `Lʳ(Ω)` class is a linear isometry `Lʳ(Ω) → Lʳ(ℝⁿ)`
`W3_extendL`; its `r`-product with the same map on gradients is a linear isometry
`W3_extendPair` of `Lʳ(Ω) × Lʳ(Ω; ℝⁿ)` into `Lʳ(ℝⁿ) × Lʳ(ℝⁿ; ℝⁿ)`. It sends the class of a test
`φ ∈ C^∞_c(Ω)` to the class of `φ` on `ℝⁿ`, whose weak gradient is its classical gradient by
integration by parts (`W3_extendPair_mem_of_test`). The preimage of the graph `W^{1,r}(ℝⁿ)`,
closed because it is complete (`completeSpace_w1p`), is a closed subspace of `W^{1,r}(Ω)`
containing the test classes, hence `W^{1,r}_0(Ω)` (`W3_extendPair_mem`). No extension from a
dense subspace is needed.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace

section W3Helpers

variable {α F : Type*} {m : MeasurableSpace α} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : ENNReal} [Fact (1 ≤ P)]

omit [NormedSpace ℝ F] [Fact (1 ≤ P)] in
/-- The extension by zero of an `Lᴾ(μ)` class, with `μ = ν|_s`, is in `Lᴾ(ν)`. -/
theorem W3_memLp_indicator {μ ν : Measure α} {s : Set α} (hs : MeasurableSet s)
    (h : ν.restrict s = μ) (f : Lp F P μ) : MemLp (s.indicator f) P ν := by
  subst h
  exact (memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp f)

/-- Extension by zero `Lᴾ(ν|_s) → Lᴾ(ν)`, as a function. -/
noncomputable def W3_extend {μ ν : Measure α} {s : Set α} (hs : MeasurableSet s)
    (h : ν.restrict s = μ) (f : Lp F P μ) : Lp F P ν :=
  (W3_memLp_indicator hs h f).toLp (s.indicator f)

omit [NormedSpace ℝ F] [Fact (1 ≤ P)] in
/-- The extension by zero is represented by the indicator of the class. -/
theorem W3_coeFn_extend {μ ν : Measure α} {s : Set α} (hs : MeasurableSet s)
    (h : ν.restrict s = μ) (f : Lp F P μ) : ⇑(W3_extend hs h f) =ᵐ[ν] s.indicator f :=
  MemLp.coeFn_toLp _

/-- Functions equal `ν|_s`-a.e. have `ν`-a.e. equal extensions by zero. -/
theorem W3_indicator_ae_congr {β : Type*} [Zero β] {μ ν : Measure α} {s : Set α}
    (hs : MeasurableSet s) (h : ν.restrict s = μ) {f g : α → β} (hfg : f =ᵐ[μ] g) :
    s.indicator f =ᵐ[ν] s.indicator g := by
  subst h
  filter_upwards [(ae_restrict_iff' hs).1 hfg] with x hx
  by_cases hxs : x ∈ s
  · simp [hxs, hx hxs]
  · simp [hxs]

/-- Extension by zero `Lᴾ(ν|_s) → Lᴾ(ν)` is a linear isometry. -/
noncomputable def W3_extendL {μ ν : Measure α} {s : Set α} (hs : MeasurableSet s)
    (h : ν.restrict s = μ) : Lp F P μ →ₗᵢ[ℝ] Lp F P ν where
  toFun := W3_extend hs h
  map_add' f g := by
    apply Lp.ext
    filter_upwards [W3_coeFn_extend hs h (f + g),
      Lp.coeFn_add (W3_extend hs h f) (W3_extend hs h g), W3_coeFn_extend hs h f,
      W3_coeFn_extend hs h g, W3_indicator_ae_congr hs h (Lp.coeFn_add f g)]
      with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5]
    by_cases hx : x ∈ s <;> simp [hx]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [W3_coeFn_extend hs h (c • f), Lp.coeFn_smul c (W3_extend hs h f),
      W3_coeFn_extend hs h f, W3_indicator_ae_congr hs h (Lp.coeFn_smul c f)]
      with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4]
    by_cases hx : x ∈ s <;> simp [hx]
  norm_map' f := by
    change ‖W3_extend hs h f‖ = ‖f‖
    subst h
    rw [W3_extend, Lp.norm_toLp, Lp.norm_def,
      eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]

end W3Helpers

/-- Lebesgue measure restricted to `Ω`, seen inside the restriction to the whole space. -/
theorem W3_restrict_top {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) :
    (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))).restrict
      (Ω : Set (Fin n → ℝ)) = volume.restrict (Ω : Set (Fin n → ℝ)) := by
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]

/-- An a.e. property for Lebesgue measure restricted to the whole space holds a.e. -/
theorem W3_ae_top {n : ℕ} {p : (Fin n → ℝ) → Prop}
    (h : ∀ᵐ x ∂(volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) :
      Set (Fin n → ℝ))), p x) : ∀ᵐ x ∂volume, p x := by
  rwa [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at h

/-- Extension by zero of both components, `Lʳ(Ω) × Lʳ(Ω; ℝⁿ) → Lʳ(ℝⁿ) × Lʳ(ℝⁿ; ℝⁿ)`, a linear
isometry for the `r`-product norms. -/
noncomputable def W3_extendPair {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (r : ℝ)
    [Fact (1 ≤ r)] :
    WithLp (ENNReal.ofReal r)
      (Lp ℝ (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r)
          (volume.restrict (Ω : Set (Fin n → ℝ)))) →ₗᵢ[ℝ]
    WithLp (ENNReal.ofReal r)
      (Lp ℝ (ENNReal.ofReal r)
          (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r)
          (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)))) :=
  LinearIsometry.withLpProdMap _ (W3_extendL Ω.isOpen.measurableSet (W3_restrict_top Ω))
    (W3_extendL Ω.isOpen.measurableSet (W3_restrict_top Ω))

/-- The zero extension of the class of a test `φ ∈ C^∞_c(Ω)` lies in `W^{1,r}(ℝⁿ)`: it is the
class of `φ` itself, whose weak gradient is its classical gradient (integration by parts). -/
theorem W3_extendPair_mem_of_test {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (r : ℝ)
    [Fact (1 ≤ r)] (w : SobolevSpace Ω r) (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ (Ω : Set (Fin n → ℝ)))
    (hv : w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ)
    (hg : (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x i => fderiv ℝ φ x (Pi.single i 1)) :
    W3_extendPair Ω r (w : WithLp (ENNReal.ofReal r)
      (Lp ℝ (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r)
          (volume.restrict (Ω : Set (Fin n → ℝ))))) ∈
      sobolevSubmodule (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) r := by
  have hΩ : MeasurableSet (Ω : Set (Fin n → ℝ)) := Ω.isOpen.measurableSet
  have hv' : ⇑(WithLp.ofLp (W3_extendPair Ω r (w : WithLp (ENNReal.ofReal r)
      (Lp ℝ (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r)
          (volume.restrict (Ω : Set (Fin n → ℝ))))))).1
      =ᵐ[volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))] φ := by
    have h1 := W3_coeFn_extend hΩ (W3_restrict_top Ω) w.value
    have h2 := W3_indicator_ae_congr hΩ (W3_restrict_top Ω) hv
    rw [Set.indicator_eq_self.2 ((subset_tsupport φ).trans hs)] at h2
    exact h1.trans h2
  have hg' : ∀ᵐ x ∂(volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) :
      Set (Fin n → ℝ))), ∀ i, (WithLp.ofLp (W3_extendPair Ω r (w : WithLp (ENNReal.ofReal r)
      (Lp ℝ (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r)
          (volume.restrict (Ω : Set (Fin n → ℝ))))))).2 x i =
        fderiv ℝ φ x (Pi.single i 1) := by
    have h1 := W3_coeFn_extend hΩ (W3_restrict_top Ω) w.grad
    have h2 := W3_indicator_ae_congr hΩ (W3_restrict_top Ω) hg
    filter_upwards [h1, h2] with x hx1 hx2 i
    change W3_extend hΩ (W3_restrict_top Ω) w.grad x i = _
    rw [hx1]
    by_cases hxΩ : x ∈ (Ω : Set (Fin n → ℝ))
    · have := congrFun hx2 i
      simp only [Set.indicator_of_mem hxΩ] at this ⊢
      exact this
    · have hx : x ∉ tsupport (fderiv ℝ φ) := fun h => hxΩ (hs (tsupport_fderiv_subset ℝ h))
      simp [Set.indicator_of_notMem hxΩ, image_eq_zero_of_notMem_tsupport hx]
  intro i ψ hψ hψc _
  have hdφ : Continuous fun x => fderiv ℝ φ x (Pi.single i 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdψ : Continuous fun x => fderiv ℝ ψ x (Pi.single i 1) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφc : HasCompactSupport fun x => fderiv ℝ φ x (Pi.single i 1) :=
    hc.fderiv_apply ℝ _
  have e1 : (fun x => (WithLp.ofLp (W3_extendPair Ω r (w : WithLp (ENNReal.ofReal r)
      (Lp ℝ (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r)
          (volume.restrict (Ω : Set (Fin n → ℝ))))))).1 x *
        fderiv ℝ ψ x (Pi.single i 1))
      =ᵐ[volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))]
      fun x => φ x * fderiv ℝ ψ x (Pi.single i 1) := by
    filter_upwards [hv'] with x hx
    rw [hx]
  have e2 : (fun x => (WithLp.ofLp (W3_extendPair Ω r (w : WithLp (ENNReal.ofReal r)
      (Lp ℝ (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r)
          (volume.restrict (Ω : Set (Fin n → ℝ))))))).2 x i * ψ x)
      =ᵐ[volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))]
      fun x => fderiv ℝ φ x (Pi.single i 1) * ψ x := by
    filter_upwards [hg'] with x hx
    rw [hx i]
  have i1 : Integrable (fun x => φ x * fderiv ℝ ψ x (Pi.single i 1)) :=
    (hφ.continuous.mul hdψ).integrable_of_hasCompactSupport (hc.mul_right (f' := fun x =>
      fderiv ℝ ψ x (Pi.single i 1)))
  have i2 : Integrable (fun x => fderiv ℝ φ x (Pi.single i 1) * ψ x) :=
    (hdφ.mul hψ.continuous).integrable_of_hasCompactSupport (hdφc.mul_right (f' := ψ))
  have i3 : Integrable (fun x => φ x * ψ x) :=
    (hφ.continuous.mul hψ.continuous).integrable_of_hasCompactSupport (hc.mul_right (f' := ψ))
  refine ⟨i1.integrableOn.congr e1.symm, i2.integrableOn.congr e2.symm, ?_⟩
  rw [integral_congr_ae e1, integral_congr_ae e2]
  simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i2 i1 i3
    (fun x _ => hφ.differentiable (by simp) x) (fun x _ => hψ.differentiable (by simp) x)

/-- The zero extension maps `W^{1,r}_0(Ω)` into `W^{1,r}(ℝⁿ)`: the preimage of the closed graph
`W^{1,r}(ℝⁿ)` is a closed subspace containing the test classes. -/
theorem W3_extendPair_mem {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (r : ℝ)
    [Fact (1 ≤ r)] (w : SobolevSpace Ω r) (hw : w ∈ zeroTraceSubspace Ω r) :
    W3_extendPair Ω r (w : WithLp (ENNReal.ofReal r)
      (Lp ℝ (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r)
          (volume.restrict (Ω : Set (Fin n → ℝ))))) ∈
      sobolevSubmodule (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) r := by
  have hc : IsClosed (sobolevSubmodule (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) r :
      Set (WithLp (ENNReal.ofReal r)
      (Lp ℝ (ENNReal.ofReal r)
          (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r)
          (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) :
            Set (Fin n → ℝ)))))) :=
    (completeSpace_coe_iff_isComplete.1
      (completeSpace_w1p (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) r)).isClosed
  have hle : zeroTraceSubspace Ω r ≤ (sobolevSubmodule (⊤ : TopologicalSpace.Opens
      (Fin n → ℝ)) r).comap
        ((W3_extendPair Ω r).toLinearMap ∘ₗ (sobolevSubmodule Ω r).subtype) := by
    refine Submodule.topologicalClosure_minimal _ ?_
      (hc.preimage ((W3_extendPair Ω r).continuous.comp continuous_subtype_val))
    rw [Submodule.span_le]
    rintro w ⟨φ, hφ, hφc, hs, hv, hg⟩
    exact W3_extendPair_mem_of_test Ω r w φ hφ hφc hs hv hg
  exact hle hw

/-- Extension by zero `W^{1,r}_0(Ω) → W^{1,r}(ℝⁿ)` is a linear isometry extending the value and
the gradient by zero a.e.. -/
theorem exists_zeroExtension {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (r : ℝ)
    [Fact (1 ≤ r)] :
    ∃ Z : zeroTraceSubspace Ω r →ₗᵢ[ℝ] SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) r,
      ∀ u : zeroTraceSubspace Ω r,
        ⇑(Z u).value =ᵐ[volume]
          (Ω : Set (Fin n → ℝ)).indicator ⇑(u : SobolevSpace Ω r).value ∧
        ⇑(Z u).grad =ᵐ[volume]
          (Ω : Set (Fin n → ℝ)).indicator ⇑(u : SobolevSpace Ω r).grad := by
  refine ⟨{ ((W3_extendPair Ω r).toLinearMap ∘ₗ (sobolevSubmodule Ω r).subtype ∘ₗ
      (zeroTraceSubspace Ω r).subtype).codRestrict
        (sobolevSubmodule (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) r)
        (fun u => W3_extendPair_mem Ω r u u.2) with
      norm_map' := fun u => (W3_extendPair Ω r).norm_map _ }, fun u => ⟨?_, ?_⟩⟩
  · exact W3_ae_top (W3_coeFn_extend Ω.isOpen.measurableSet (W3_restrict_top Ω)
      (u : SobolevSpace Ω r).value)
  · exact W3_ae_top (W3_coeFn_extend Ω.isOpen.measurableSet (W3_restrict_top Ω)
      (u : SobolevSpace Ω r).grad)

end PLaplace

end
