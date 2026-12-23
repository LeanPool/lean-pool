/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Common.WeakGradient
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph

/-!
# Graph elements and weak gradient uniqueness
-/

public section

namespace PLaplace

section

open MeasureTheory Filter Topology
variable {n : ℕ}

/-- A graph element is a local Sobolev jet. -/
theorem memSobolevLoc_of_sobolevSpace {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1
    ≤ r)]
    (hr : 1 ≤ r) (w : SobolevSpace Ω r) :
    MemSobolevLoc Ω r hr (⇑w.value) (fun x i => w.grad x i) := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hw : MemSobolev Ω r hr (⇑w.value) (fun x i => w.grad x i) :=
    ⟨Lp.memLp _, e.toContinuousLinearMap.comp_memLp w.grad, w.2⟩
  exact ⟨fun V _ hV => hw.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
    fun V _ hV => hw.2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
    hw.2.2⟩

end

section

open MeasureTheory Filter Topology
open scoped ContDiff
open scoped NNReal

/-- A global Sobolev jet is, a.e., the value and the gradient of a graph element. -/
theorem exists_sobolev_of_memSobolev {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    [Fact (1 ≤ r)] (hr : 1 ≤ r) {f : (Fin n → ℝ) → ℝ} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : MemSobolev Ω r hr f F) :
    ∃ z : SobolevSpace Ω r, ⇑z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] f ∧
      (fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] F := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hgE : MemLp (fun x => e.symm (F x)) (ENNReal.ofReal r)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    e.symm.toContinuousLinearMap.comp_memLp' h.2.1
  have hmem : HasWeakGradient Ω (⇑(h.1.toLp _)) (fun x i => (hgE.toLp _) x i) := by
    refine hasWeakGradient_congr_of_aeEq h.2.2 h.1.coeFn_toLp.symm ?_
    filter_upwards [hgE.coeFn_toLp] with x hx
    funext i
    rw [hx]
    rfl
  refine ⟨⟨WithLp.toLp _ (h.1.toLp _, hgE.toLp _), hmem⟩, h.1.coeFn_toLp, ?_⟩
  filter_upwards [hgE.coeFn_toLp] with x hx
  change WithLp.ofLp ((hgE.toLp _) x) = F x
  rw [hx]
  rfl

end

section

open MeasureTheory Filter Topology
open scoped ContDiff

/-- A `MemSobolev` jet is represented by a Sobolev element. -/
theorem exists_sobolev_of_memSobolev_fact {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] {f : (Fin n → ℝ) → ℝ} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : MemSobolev D p Fact.out f F) :
    ∃ z : SobolevSpace D p, z.value =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] f ∧
      (fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] F :=
  exists_sobolev_of_memSobolev Fact.out h

/-- A Sobolev element as a `MemSobolev` jet. -/
theorem memSobolev_of_sobolevSpace {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)]
    (w : SobolevSpace Ω p) :
    MemSobolev Ω p Fact.out (⇑w.value) (fun x => WithLp.ofLp (w.grad x)) := by
  refine ⟨Lp.memLp _, ?_, w.2⟩
  have hL : MemLp (fun x => w.grad x) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := Lp.memLp _
  exact (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp' hL

/-- Equal values determine the same weak gradient. -/
theorem sobolev_ofLp_grad_ae_eq {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact
    (1 ≤ p)]
    {v w : SobolevSpace Ω p}
    (h : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value) :
    (fun x => WithLp.ofLp (v.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => WithLp.ofLp (w.grad x) := by
  have hp1 : (1 : ENNReal) ≤ ENNReal.ofReal p := by
    have h1 : (1 : ℝ) ≤ p := Fact.out
    simpa using ENNReal.ofReal_le_ofReal h1
  have hloc : ∀ (z : SobolevSpace Ω p) (i : Fin n),
      LocallyIntegrableOn (fun x => WithLp.ofLp (z.grad x) i) (Ω : Set (Fin n → ℝ)) volume := by
    intro z i
    refine locallyIntegrableOn_of_locallyIntegrable_restrict ?_
    have hm : MemLp (fun x => WithLp.ofLp (z.grad x) i) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (Lp.memLp z.grad)
    exact hm.locallyIntegrable hp1
  refine weakGradient_ae_eq (G := fun x => WithLp.ofLp (v.grad x))
    (H := fun x => WithLp.ofLp (w.grad x)) (hloc v) (hloc w) ?_
  intro i φ hφ hc hs
  obtain ⟨-, -, h3⟩ := v.2 i φ hφ hc hs
  obtain ⟨-, -, h3'⟩ := w.2 i φ hφ hc hs
  have e : ∫ x in (Ω : Set (Fin n → ℝ)), v.value x * fderiv ℝ φ x (Pi.single i 1) =
      ∫ x in (Ω : Set (Fin n → ℝ)), w.value x * fderiv ℝ φ x (Pi.single i 1) :=
    integral_congr_ae (by filter_upwards [h] with x hx; rw [hx])
  have e' := (h3.symm.trans e).trans h3'
  exact neg_inj.1 e'

end

section

open MeasureTheory Filter Topology

/-- Two elements of `W^{1,p}(Ω)` with the same value have the same gradient a.e. on `Ω`. -/
theorem sobolev_grad_ae_eq {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    {v w : SobolevSpace Ω p}
    (h : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value) :
    v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.grad :=
  (sobolev_ofLp_grad_ae_eq h).mono fun _ hx => WithLp.ofLp_injective _ hx

end

section

open MeasureTheory Filter Topology
open scoped ContDiff

/-- Two Sobolev elements on a bounded `Ω` with a.e. equal values have a.e. equal gradients. -/
theorem sobolev_grad_ae_eq_of_isBounded {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (_hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)]
    (v v' : SobolevSpace Ω p)
    (h : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v'.value) :
    v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v'.grad :=
  sobolev_grad_ae_eq h

end

section

open MeasureTheory Filter Topology

/-- On a bounded open `Ω`, a constant lies in `W^{1,r}(Ω)` with gradient zero. -/
theorem memSobolev_const {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {r : ℝ} (hr : 1 ≤ r) (c : ℝ) :
    MemSobolev Ω r hr (fun _ => c) (fun _ => 0) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  refine ⟨memLp_const c, memLp_const 0, fun i φ hφ hc hs => ?_⟩
  have hφ' : Continuous fun x => fderiv ℝ φ x (Pi.single i 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 : Integrable (fun x => c * fderiv ℝ φ x (Pi.single i 1)) :=
    (continuous_const.mul hφ').integrable_of_hasCompactSupport (hc.fderiv_apply ℝ _).mul_left
  refine ⟨i1.restrict, by simp, ?_⟩
  have hzero : ∫ x, c * fderiv ℝ φ x (Pi.single i 1) = 0 := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := fun _ => c) (g := φ)
      (v := Pi.single i 1) (μ := volume) (by simp) i1
      ((continuous_const.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
      (fun x _ => differentiableAt_const _) (fun x _ => hφ.differentiable (by simp) x)
    simpa using h
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_), hzero]
  · simp
  · have hx' : x ∉ tsupport (fun x => fderiv ℝ φ x (Pi.single i 1)) := fun h =>
      hx (hs (tsupport_fderiv_apply_subset ℝ _ h))
    rw [image_eq_zero_of_notMem_tsupport hx', mul_zero]

end

section

open MeasureTheory Filter Topology
open scoped ContDiff
open scoped NNReal

/-- On a bounded open `Ω`, a smooth function with bounded values and bounded derivative is a
`W^{1,r}(Ω)` jet with its classical gradient. -/
theorem memSobolev_of_bounded_smooth {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {r : ℝ} (hr : 1 ≤ r)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) {C : ℝ} (hfC : ∀ x, |f x| ≤ C)
    (hDC : ∀ x, ‖fderiv ℝ f x‖ ≤ C) :
    MemSobolev Ω r hr f (fun x i => fderiv ℝ f x (Pi.single i 1)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hfC 0)
  have hD : Continuous fun x => (fun i => fderiv ℝ f x (Pi.single i 1) : Fin n → ℝ) :=
    continuous_pi fun i => (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  refine ⟨MemLp.of_bound hf.continuous.aestronglyMeasurable C
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hfC x),
    MemLp.of_bound hD.aestronglyMeasurable C (Eventually.of_forall fun x => ?_),
    hasWeakGradient_of_contDiff hf⟩
  refine (pi_norm_le_iff_of_nonneg hC0).2 fun i => ?_
  calc ‖fderiv ℝ f x (Pi.single i 1)‖ ≤ ‖fderiv ℝ f x‖ * ‖(Pi.single i 1 : Fin n → ℝ)‖ :=
        (fderiv ℝ f x).le_opNorm _
    _ ≤ C * 1 := by
        gcongr
        · exact hDC x
        · rw [Pi.norm_single, norm_one]
    _ = C := mul_one C

end

end PLaplace

end
