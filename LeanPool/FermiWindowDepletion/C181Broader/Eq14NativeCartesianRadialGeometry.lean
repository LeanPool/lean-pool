/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativeAngularCartesianPair
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-! # Eq14 Native Cartesian Radial Geometry -/

public section
noncomputable section
open Set MeasureTheory
open scoped Pointwise

namespace C181Broader

/-- The same flattened native physical pair chart is linear, in the
ordinary product coordinates as well as the Euclidean WithLp norm. -/
theorem eq14_native_pair_coordinates_smul {a b : ℕ} (r : ℝ) (x : PhysicalSpace (a + b)) :
    eq14NativePairCoordinates a b (r • x) = r • eq14NativePairCoordinates a b x := by
  change (eq14NativePairIso a b (r • x)).ofLp = r • (eq14NativePairIso a b x).ofLp
  rw [map_smul, WithLp.ofLp_smul]

/-- The diagonal physical dilation by exactly R commutes with the original
flattened Cartesian aperture. There is no radial renormalization or extra
Jacobian: both sides refer to the very same set in dimension a+b. -/
theorem eq14_native_pair_dilate {a b : ℕ} (A : Set (PhysicalSpace a))
    (B : Set (PhysicalSpace b)) (R : ℝ) :
    R • ((eq14NativePairCoordinates a b) ⁻¹' (A ×ˢ B)) =
      (eq14NativePairCoordinates a b) ⁻¹' ((R • A) ×ˢ (R • B)) := by
  let e := eq14NativePairCoordinates a b
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_smul_set.mp hx
    have hy' : (e y).1 ∈ A ∧ (e y).2 ∈ B := hy
    change (e (R • y)).1 ∈ R • A ∧ (e (R • y)).2 ∈ R • B
    rw [show e (R • y) = R • e y from eq14_native_pair_coordinates_smul R y]
    exact ⟨mem_smul_set.mpr ⟨(e y).1, hy'.1, rfl⟩,
      mem_smul_set.mpr ⟨(e y).2, hy'.2, rfl⟩⟩
  · intro hx
    have hx' : (e x).1 ∈ R • A ∧ (e x).2 ∈ R • B := hx
    obtain ⟨u, hu, huEq⟩ := mem_smul_set.mp hx'.1
    obtain ⟨v, hv, hvEq⟩ := mem_smul_set.mp hx'.2
    refine mem_smul_set.mpr ⟨e.symm (u, v), ?_, e.injective ?_⟩
    · change e (e.symm (u, v)) ∈ A ×ˢ B
      rw [e.apply_symm_apply]
      exact ⟨hu, hv⟩
    · rw [show e (R • e.symm (u, v)) = R • e (e.symm (u, v)) from
        eq14_native_pair_coordinates_smul R (e.symm (u, v)), e.apply_symm_apply]
      exact Prod.ext huEq hvEq

/-- Convex bodies remain compact convex bodies with nonempty interior in the
same flattened Cartesian physical chart, so the accepted hard-action
existence theorem can be applied before the radius limit. -/
theorem eq14_native_pair_convex_body {a b : ℕ}
    (A : Set (PhysicalSpace a)) (B : Set (PhysicalSpace b))
    (ha : IsCompact A) (hb : IsCompact B) (ca : Convex ℝ A) (cb : Convex ℝ B)
    (ia : (interior A).Nonempty) (ib : (interior B).Nonempty) :
    let H := (eq14NativePairCoordinates a b) ⁻¹' (A ×ˢ B)
    IsCompact H ∧ Convex ℝ H ∧ (interior H).Nonempty := by
  intro H
  let e := (eq14NativePairIso a b).toHomeomorph.trans
    (WithLp.homeomorphProd 2 (PhysicalSpace a) (PhysicalSpace b))
  let h := (eq14NativePairIso a b).toLinearEquiv.trans
    (WithLp.linearEquiv 2 ℝ (PhysicalSpace a × PhysicalSpace b))
  have hH : H = e ⁻¹' (A ×ˢ B) := rfl
  have lH : H = h ⁻¹' (A ×ˢ B) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hH]
    exact e.isCompact_preimage.mpr (ha.prod hb)
  · rw [lH]
    exact (ca.prod cb).linear_preimage h.toLinearMap
  · rw [hH, ← e.preimage_interior, interior_prod_eq]
    obtain ⟨u, hu⟩ := ia
    obtain ⟨v, hv⟩ := ib
    refine ⟨e.symm (u, v), ?_⟩
    change e (e.symm (u, v)) ∈ interior A ×ˢ interior B
    rw [e.apply_symm_apply]
    exact ⟨hu, hv⟩

end C181Broader
