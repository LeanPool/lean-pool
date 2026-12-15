/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ProductMeasureHilbertBasis
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativeCartesianSpatialAction
import Mathlib.Tactic.NormNum

/-! # Eq14 Native Flat Cartesian Hilbert Basis -/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace C181Broader

/-- Genuine measure-preserving pullback of the complete Cartesian product
basis to the actual flat aperture in dimension a+b. The product structure
is transported by the previously checked Euclidean block chart, not by a
replacement of the physical Hilbert space. -/
theorem eq14_native_flat_cartesian_hilbertBasis {a b : ℕ} {I J : Type*}
    (A : Set (PhysicalSpace a)) (B : Set (PhysicalSpace b))
    [IsFiniteMeasure (volume.restrict A)] [IsFiniteMeasure (volume.restrict B)]
    (u : HilbertBasis I ℂ (Lp ℂ 2 (volume.restrict A)))
    (v : HilbertBasis J ℂ (Lp ℂ 2 (volume.restrict B))) :
    let e := eq14NativePairCoordinates a b
    let H := e ⁻¹' (A ×ˢ B)
    ∃ d : HilbertBasis (I × J) ℂ (Lp ℂ 2 (volume.restrict H)),
      ∀ i j, ⇑(d (i, j)) =ᵐ[volume.restrict H] fun x => u i (e x).1 * v j (e x).2 := by
  classical
  intro e H
  let μ : Measure (PhysicalSpace (a + b)) := volume.restrict H
  let ν : Measure (PhysicalSpace a × PhysicalSpace b) := (volume.restrict A).prod
    (volume.restrict B)
  have hE : MeasurePreserving e μ ν := eq14_native_pair_restricted_measure A B
  have hEinv : MeasurePreserving e.symm ν μ := MeasurePreserving.symm e hE
  obtain ⟨d, hd⟩ := eq14_product_measure_hilbertBasis (volume.restrict A) (volume.restrict B) u v
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let pull : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ e hE
  have hSurj : Function.Surjective pull := by
    intro w
    let z := Lp.compMeasurePreserving e.symm hEinv w
    refine ⟨z, Lp.ext ?_⟩
    have hFirst : ⇑(pull z) =ᵐ[μ] fun x => z (e x) := Lp.coeFn_compMeasurePreserving z hE
    have hBack : ⇑z =ᵐ[ν] fun y => w (e.symm y) := Lp.coeFn_compMeasurePreserving w hEinv
    refine hFirst.trans ?_
    filter_upwards [hE.quasiMeasurePreserving.ae hBack] with x hx
    simpa only [e.symm_apply_apply] using hx
  let W := LinearIsometryEquiv.ofSurjective pull hSurj
  let dFlat := HilbertBasis.ofRepr (W.symm.trans d.repr)
  have hFlat (i : I) (j : J) : dFlat (i, j) = W (d (i, j)) := by
    rw [← dFlat.repr_symm_single, ← d.repr_symm_single]
    simp only [dFlat, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_symm]
  refine ⟨dFlat, ?_⟩
  intro i j
  have hW (g : Lp ℂ 2 ν) : W g = Lp.compMeasurePreserving e hE g :=
    congrFun (LinearIsometryEquiv.coe_ofSurjective pull hSurj) g
  rw [hFlat, hW]
  exact (Lp.coeFn_compMeasurePreserving (d (i, j)) hE).trans
    (hE.quasiMeasurePreserving.ae_eq_comp (hd i j))

end C181Broader
