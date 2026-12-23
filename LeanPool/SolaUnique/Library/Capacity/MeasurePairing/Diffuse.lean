/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Capacity.Outer.Basic
public import LeanPool.SolaUnique.Library.Capacity.Outer.Compact
public import LeanPool.SolaUnique.Library.Capacity.Outer.Null
public import LeanPool.SolaUnique.Library.Capacity.Outer.Defs
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.BoundedPoincare
public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.MetricSpace.Polish
public import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
public import LeanPool.SolaUnique.Library.Common.ScalarComposition
public import LeanPool.SolaUnique.Library.Common.Sobolev.SmoothTests
public import LeanPool.SolaUnique.Library.Common.WeakGradient
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-!
# Energy measures are diffuse

On a bounded open `D ⊆ ℝⁿ`, `n ≥ 1`, `1 < p`, a finite positive measure `μ` on `D` whose action
on smooth tests is bounded by a multiple `A` of the `W^{1,p}` norm of their classes in
`W^{1,p}_0(D)` charges no Borel set with polar image (`diffuse_of_testBound`).

* Compact sets (`EP4_measure_compact_eq_zero`). For compact `K` with polar image,
  `condenser D p K = 0` (`condenser_eq_zero_iff`) and so `smoothCost D p K = 0`
  (`condenser_eq_smoothCost`): there are smooth `φ`, compactly supported in `D`, `φ ≥ 1` near `K`,
  with `∫_D |Dφ|^p < δ^p`. The composition `s ∘ φ` with the smooth transition function
  `s = Real.smoothTransition` is smooth, nonnegative, `= 1` near `K`, with
  `|D(s ∘ φ)| ≤ L |Dφ|` (`exists_bound_deriv_smoothTransition`). Its class `w ∈ W^{1,p}_0(D)`
  (`EP4_exists_smoothClass`) has `‖Dw‖ ≤ L δ` (`EP4_eLpNorm_grad_eq`), and so `‖w‖ ≤ C L δ` by the
  bounded-open Poincaré inequality (`EP4_exists_norm_le_grad`). Then
  `μ K ≤ ∫ s ∘ φ dμ ≤ A ‖w‖ ≤ A C L δ` for every `δ > 0`.
* Borel sets. A finite measure on the Polish space `D` is inner regular by compacts, and compact
  subsets of `E` have polar images (`wholeCap_mono`).
-/

public section

section EP4Helpers

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace PLaplace.Capacity

variable {n : ℕ}

/-- A smooth function with compact support in `D` has a class in `W^{1,p}_0(D)`: value `ψ` and
gradient `Dψ` almost everywhere in `D`. -/
theorem EP4_exists_smoothClass {p : ℝ} [Fact (1 ≤ p)] (D : TopologicalSpace.Opens (Fin n → ℝ))
    {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ (D : Set (Fin n → ℝ))) :
    ∃ w : zeroTraceSubspace D p,
      (w : SobolevSpace D p).value =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] ψ ∧
      (fun x => WithLp.ofLp ((w : SobolevSpace D p).grad x))
        =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] (fun x i => fderiv ℝ ψ x (Pi.single i 1)) ∧
      ⇑(w : SobolevSpace D p).grad =ᵐ[volume.restrict (D : Set (Fin n → ℝ))]
        (fun x => (WithLp.toLp 2 (fun i => fderiv ℝ ψ x (Pi.single i 1)) :
          EuclideanSpace ℝ (Fin n))) := by
  set g : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun x => WithLp.toLp 2 (fun i => fderiv ℝ ψ x (Pi.single i 1)) with hg
  have hgc : Continuous g :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => (hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hgs : HasCompactSupport g := by
    refine hc.mono' fun x hx => ?_
    by_contra hxs
    have h0 : fderiv ℝ ψ x = 0 :=
      Function.notMem_support.1 fun h' => hxs (support_fderiv_subset ℝ h')
    exact hx (by simp [g, h0]; rfl)
  have hv : MemLp ψ (ENNReal.ofReal p) (volume.restrict (D : Set (Fin n → ℝ))) :=
    (hψ.continuous.memLp_of_hasCompactSupport hc).restrict _
  have hG : MemLp g (ENNReal.ofReal p) (volume.restrict (D : Set (Fin n → ℝ))) :=
    (hgc.memLp_of_hasCompactSupport hgs).restrict _
  have hgae : (fun x => WithLp.ofLp (hG.toLp g x))
      =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] (fun x i => fderiv ℝ ψ x (Pi.single i 1)) := by
    filter_upwards [hG.coeFn_toLp] with x hx
    rw [hx]
  have hmem : HasWeakGradient D (⇑(hv.toLp ψ)) (fun x i => (hG.toLp g) x i) := by
    refine hasWeakGradient_congr_of_aeEq (hasWeakGradient_smooth_compactSupport hψ hc)
        hv.coeFn_toLp.symm ?_
    filter_upwards [hgae] with x hx
    funext i
    exact (congrFun hx i).symm
  let y : SobolevSpace D p := ⟨WithLp.toLp _ (hv.toLp ψ, hG.toLp g), hmem⟩
  have hy : y ∈ zeroTraceSubspace D p := by
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ψ, hψ, hc, hs, ?_, ?_⟩)
    · exact hv.coeFn_toLp
    · exact hgae
  exact ⟨⟨y, hy⟩, hv.coeFn_toLp, hgae, hG.coeFn_toLp⟩

/-- The bounded-open Poincaré inequality, for the full graph norm of `W^{1,p}_0(D)`. -/
theorem EP4_exists_norm_le_grad (hn : 0 < n) {p : ℝ} [Fact (1 ≤ p)]
    (D : TopologicalSpace.Opens (Fin n → ℝ)) (hD : Bornology.IsBounded (D : Set (Fin n → ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : zeroTraceSubspace D p,
      ‖w‖ ≤ C * ‖(w : SobolevSpace D p).grad‖ := by
  obtain ⟨C, hC⟩ := norm_le_grad_of_memW10_boundedOpen hn p D hD
  refine ⟨(C : ℝ) + 1, by positivity, fun w => ?_⟩
  have hv : ‖(w : SobolevSpace D p).value‖ ≤ (C : ℝ) * ‖(w : SobolevSpace D p).grad‖ :=
    calc ‖(w : SobolevSpace D p).value‖
        = (eLpNorm (⇑(w : SobolevSpace D p).value) (ENNReal.ofReal p)
            (volume.restrict (D : Set (Fin n → ℝ)))).toReal := Lp.norm_def _
      _ ≤ ((C : ℝ≥0∞) * eLpNorm (⇑(w : SobolevSpace D p).grad) (ENNReal.ofReal p)
            (volume.restrict (D : Set (Fin n → ℝ)))).toReal :=
          ENNReal.toReal_mono (by finiteness) (hC w)
      _ = (C : ℝ) * ‖(w : SobolevSpace D p).grad‖ := by
          rw [ENNReal.toReal_mul, Lp.norm_def, ENNReal.coe_toReal]
  have h1 : ‖w‖ ≤ ‖(w : SobolevSpace D p).value‖ + ‖(w : SobolevSpace D p).grad‖ :=
    withLp_norm_le_add (w : SobolevSpace D p).1
  linarith

/-- The `Lᵖ(D)` norm of the Euclidean gradient field of a `C¹` function is the `p`-th root of the
gradient cost `∫_D |Dφ|^p` in the form used by `smoothCost`. -/
theorem EP4_eLpNorm_grad_eq {p : ℝ} (hp : 0 < p) (D : Set (Fin n → ℝ))
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    eLpNorm (fun x => (WithLp.toLp 2 (fun i => fderiv ℝ φ x (Pi.single i 1)) :
        EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal p) (volume.restrict D) =
      (∫⁻ x in D, ENNReal.ofReal (len (fun i => fderiv ℝ φ x (Pi.single i 1)) ^ p)) ^
        (1 / p) := by
  have hgc : Continuous fun x => (WithLp.toLp 2 (fun i => fderiv ℝ φ x (Pi.single i 1)) :
      EuclideanSpace ℝ (Fin n)) :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top
    hgc.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  congr 1
  refine lintegral_congr fun x => ?_
  have h0 : 0 ≤ len (fun i => fderiv ℝ φ x (Pi.single i 1)) := Real.sqrt_nonneg _
  rw [← ofReal_norm, ← PLaplace.len_eq_euclideanNorm, ENNReal.ofReal_rpow_of_nonneg h0 hp.le]

/-- A compact set with polar image is not charged by a measure whose smooth-test action is bounded
by the `W^{1,p}` norm. -/
theorem EP4_measure_compact_eq_zero (hn : 0 < n) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (D : TopologicalSpace.Opens (Fin n → ℝ)) (hD : Bornology.IsBounded (D : Set (Fin n → ℝ)))
    (μ : Measure D) [IsFiniteMeasure μ] (A : ℝ≥0)
    (hA : ∀ (φ : (Fin n → ℝ) → ℝ) (w : zeroTraceSubspace D p),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ (D : Set (Fin n → ℝ)) →
      (w : SobolevSpace D p).value =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] φ →
      (fun x => WithLp.ofLp ((w : SobolevSpace D p).grad x))
        =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] (fun x i => fderiv ℝ φ x (Pi.single i 1)) →
      |∫ y, φ y ∂μ| ≤ (A : ℝ) * ‖w‖)
    {K : Set D} (hK : IsCompact K) (hpol : IsPolar p (Subtype.val '' K)) : μ K = 0 := by
  have hp0 : 0 < p := by linarith
  set K' : Set (Fin n → ℝ) := Subtype.val '' K with hK'
  have hK'c : IsCompact K' := hK.image continuous_subtype_val
  have hK'D : K' ⊆ (D : Set (Fin n → ℝ)) := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hcost : smoothCost D p K' = 0 := by
    rw [← condenser_eq_smoothCost hp D hK'c hK'D]
    exact (condenser_eq_zero_iff hn hp D hD hK'D).2 hpol
  obtain ⟨L, hL0, hL⟩ := exists_bound_deriv_smoothTransition
  obtain ⟨C, hC0, hC⟩ := EP4_exists_norm_le_grad (p := p) hn D hD
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  -- for every `δ > 0`, `μ K ≤ A C L δ`
  have hbound : ∀ δ : ℝ, 0 < δ → μ.real K ≤ (A : ℝ) * (C * (L * δ)) := by
    intro δ hδ
    have hlt : smoothCost D p K' < ENNReal.ofReal (δ ^ p) := by
      rw [hcost]
      exact ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hδ _)
    unfold smoothCost at hlt
    obtain ⟨φ, hlt⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hφ, hlt⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hφc, hlt⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hφs, hlt⟩ := iInf_lt_iff.1 hlt
    obtain ⟨⟨G, -, hKG, -, hG1⟩, hlt⟩ := iInf_lt_iff.1 hlt
    set ψ : (Fin n → ℝ) → ℝ := Real.smoothTransition ∘ φ with hψdef
    have hψ : ContDiff ℝ ∞ ψ := (Real.smoothTransition.contDiff (n := ⊤)).comp hφ
    have hψc : HasCompactSupport ψ := hφc.comp_left Real.smoothTransition.zero
    have hψs : tsupport ψ ⊆ (D : Set (Fin n → ℝ)) :=
      (tsupport_comp_subset Real.smoothTransition.zero φ).trans hφs
    obtain ⟨w, hwv, hwg, hwg'⟩ := EP4_exists_smoothClass (p := p) D hψ hψc hψs
    -- the gradient bound
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
    have hfd : ∀ x, fderiv ℝ ψ x = deriv Real.smoothTransition (φ x) • fderiv ℝ φ x := fun x =>
      (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
        (φ x)).hasDerivAt.comp_hasFDerivAt x
          ((hφ1.differentiable one_ne_zero) x).hasFDerivAt).fderiv
    have hpt : ∀ x, ‖(WithLp.toLp 2 (fun i => fderiv ℝ ψ x (Pi.single i 1)) :
        EuclideanSpace ℝ (Fin n))‖ ≤
        L * ‖(WithLp.toLp 2 (fun i => fderiv ℝ φ x (Pi.single i 1)) :
          EuclideanSpace ℝ (Fin n))‖ := by
      intro x
      have he : (WithLp.toLp 2 (fun i => fderiv ℝ ψ x (Pi.single i 1)) :
          EuclideanSpace ℝ (Fin n)) = deriv Real.smoothTransition (φ x) •
            (WithLp.toLp 2 (fun i => fderiv ℝ φ x (Pi.single i 1)) :
              EuclideanSpace ℝ (Fin n)) := by
        rw [← WithLp.toLp_smul]
        congr 1
        funext i
        rw [hfd x]
        rfl
      rw [he, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hL _) (norm_nonneg _)
    have hψc1 : Continuous fun x => (WithLp.toLp 2 (fun i => fderiv ℝ ψ x (Pi.single i 1)) :
        EuclideanSpace ℝ (Fin n)) :=
      (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i => (hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hgradE : eLpNorm ⇑(w : SobolevSpace D p).grad (ENNReal.ofReal p)
        (volume.restrict (D : Set (Fin n → ℝ))) ≤ ENNReal.ofReal (L * δ) := by
      rw [eLpNorm_congr_ae hwg']
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hψc1.aestronglyMeasurable
        (Eventually.of_forall hpt) _).trans ?_
      rw [EP4_eLpNorm_grad_eq hp0 _ hφ1, ENNReal.ofReal_mul hL0]
      refine mul_le_mul_right ?_ _
      calc (∫⁻ x in (D : Set (Fin n → ℝ)),
            ENNReal.ofReal (len (fun i => fderiv ℝ φ x (Pi.single i 1)) ^ p)) ^ (1 / p)
          ≤ (ENNReal.ofReal δ ^ p) ^ (1 / p) := by
            refine ENNReal.rpow_le_rpow ?_ (by positivity)
            rw [ENNReal.ofReal_rpow_of_nonneg hδ.le hp0.le]
            exact hlt.le
        _ = ENNReal.ofReal δ := by
            rw [one_div, ENNReal.rpow_rpow_inv hp0.ne']
    have hgrad : ‖(w : SobolevSpace D p).grad‖ ≤ L * δ := by
      rw [Lp.norm_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hgradE).trans
        (ENNReal.toReal_ofReal (by positivity)).le
    -- the mass bound
    have hψ01 : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1 := fun x =>
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hint : Integrable (fun y : D => ψ y) μ :=
      Integrable.of_bound (hψ.continuous.comp continuous_subtype_val).aestronglyMeasurable 1
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hψ01 _).1]
          exact (hψ01 _).2)
    have hmass : μ.real K ≤ ∫ y, ψ y ∂μ := by
      rw [← integral_indicator_one hKm]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator hKm) hint fun y => ?_
      by_cases hy : y ∈ K
      · rw [Set.indicator_of_mem hy, Pi.one_apply]
        exact (Real.smoothTransition.one_of_one_le (hG1 _ (hKG ⟨y, hy, rfl⟩))).ge
      · rw [Set.indicator_of_notMem hy]
        exact (hψ01 _).1
    calc μ.real K ≤ ∫ y, ψ y ∂μ := hmass
      _ ≤ |∫ y, ψ y ∂μ| := le_abs_self _
      _ ≤ (A : ℝ) * ‖w‖ := hA ψ w hψ hψc hψs hwv hwg
      _ ≤ (A : ℝ) * (C * (L * δ)) := by
          refine mul_le_mul_of_nonneg_left ((hC w).trans ?_) A.coe_nonneg
          exact mul_le_mul_of_nonneg_left hgrad hC0
  -- conclude
  have hle : μ.real K ≤ 0 := by
    by_contra h
    rw [not_le] at h
    set M : ℝ := (A : ℝ) * (C * L) with hM
    have hM0 : 0 ≤ M := by positivity
    have h1 := hbound (μ.real K / (M + 1)) (by positivity)
    have h2 : (A : ℝ) * (C * (L * (μ.real K / (M + 1)))) = M * (μ.real K / (M + 1)) := by
      rw [hM]
      ring
    rw [h2] at h1
    have h3 : M * (μ.real K / (M + 1)) < μ.real K := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  exact (measureReal_eq_zero_iff).1 (le_antisymm hle measureReal_nonneg)

end PLaplace.Capacity

end EP4Helpers

open MeasureTheory Filter Topology
open scoped ContDiff NNReal

namespace PLaplace.Capacity

/-- On a bounded open `D`, a finite positive measure on `D` whose smooth-test action is bounded
by a multiple of the `W^{1,p}` norm charges no Borel set with polar image. -/
theorem diffuse_of_testBound {n : ℕ} (hn : 0 < n) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (D : TopologicalSpace.Opens (Fin n → ℝ)) (hD : Bornology.IsBounded (D : Set (Fin n → ℝ)))
    (μ : Measure D) [IsFiniteMeasure μ] (A : ℝ≥0)
    (hA : ∀ (φ : (Fin n → ℝ) → ℝ) (w : zeroTraceSubspace D p),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ (D : Set (Fin n → ℝ)) →
      (w : SobolevSpace D p).value =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] φ →
      (fun x => WithLp.ofLp ((w : SobolevSpace D p).grad x))
        =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] (fun x i => fderiv ℝ φ x (Pi.single i 1)) →
      |∫ y, φ y ∂μ| ≤ (A : ℝ) * ‖w‖) :
    ∀ E : Set D, MeasurableSet E → IsPolar p (Subtype.val '' E) → μ E = 0 := by
  intro E hE hpol
  have : PolishSpace D := D.isOpen.polishSpace
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  rw [zero_add]
  obtain ⟨K, hKE, hK, hlt⟩ := hE.exists_isCompact_lt_add (measure_ne_top μ E)
    (ENNReal.coe_ne_zero.2 hε.ne')
  have hKpol : IsPolar p (Subtype.val '' K) :=
    le_antisymm ((wholeCap_mono hp (Set.image_mono hKE)).trans (le_of_eq hpol)) bot_le
  rw [EP4_measure_compact_eq_zero hn hp D hD μ A hA hK hKpol, zero_add] at hlt
  exact hlt.le

end PLaplace.Capacity

end
