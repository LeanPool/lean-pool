/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativeFlatCartesianHilbertBasis
import Mathlib.MeasureTheory.Integral.Prod

/-! # Eq14 Native Cartesian Spatial Spectrum -/

public section
noncomputable section

open Filter Set MeasureTheory
open scoped InnerProductSpace

namespace C181Broader

private theorem eq14_complexLp_smul_readback {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (c : ℂ) (w : Lp ℂ 2 μ) :
    ⇑(c • w) =ᵐ[μ] fun x => c * w x := by
  filter_upwards [Lp.coeFn_smul c w] with x hx
  have hPoint : (c • (⇑w : X → ℂ)) x = c * w x := by
    rw [Pi.smul_apply, smul_eq_mul]
  exact hx.trans hPoint

private theorem eq14_native_factor_integral_of_eigen {d : ℕ}
    (A F : Set (PhysicalSpace d))
    [IsFiniteMeasure (volume.restrict A)] [IsFiniteMeasure (volume.restrict (eq10CycleBand F))]
    (w : Lp ℂ 2 (volume.restrict A)) (ell : ℝ) :
    let T := (eq10PhysicalSynthesis d).operator
      (volume.restrict (eq10CycleBand F)) (volume.restrict A)
    T (T.adjoint w) = (ell : ℂ) • w →
    (fun x => ∫ y in A, eq10AngularCountKernel F x y * w y)
      =ᵐ[volume.restrict A] fun x => (ell : ℂ) * w x := by
  intro T hEig
  have hRead : ⇑(T (T.adjoint w)) =ᵐ[volume.restrict A]
      (fun x => ∫ y in A, eq10AngularCountKernel F x y * w y) :=
    eq10True_spatial_angular_count_action F A w
  rw [hEig] at hRead
  exact hRead.symm.trans (eq14_complexLp_smul_readback (ell : ℂ) w)

/-- The exact two-factor eigenbasis on the true flattened Cartesian
aperture. The spectrum is indexed by the full product of the two spatial
basis index types, not a set of distinct values. Both source operators,
the left Gram, the band normalization, and all restrictions are the
original C181 objects. -/
theorem eq14_native_cartesian_spatial_spectrum {a b : ℕ} {I J : Type*}
    (A F : Set (PhysicalSpace a)) (B L : Set (PhysicalSpace b))
    [IsFiniteMeasure (volume.restrict A)] [IsFiniteMeasure (volume.restrict B)]
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))]
    [IsFiniteMeasure (volume.restrict (eq10CycleBand L))]
    [IsFiniteMeasure (volume.restrict
      (eq10CycleBand ((eq14NativePairCoordinates a b) ⁻¹' (F ×ˢ L))))]
    [IsFiniteMeasure (volume.restrict ((eq14NativePairCoordinates a b) ⁻¹' (A ×ˢ B)))]
    (u : HilbertBasis I ℂ (Lp ℂ 2 (volume.restrict A)))
    (v : HilbertBasis J ℂ (Lp ℂ 2 (volume.restrict B)))
    (ell : I → ℝ) (eta : J → ℝ) :
    let e := eq14NativePairCoordinates a b
    let H := e ⁻¹' (A ×ˢ B)
    let P := e ⁻¹' (F ×ˢ L)
    let GA := (eq10PhysicalSynthesis a).operator
      (volume.restrict (eq10CycleBand F)) (volume.restrict A)
    let GB := (eq10PhysicalSynthesis b).operator
      (volume.restrict (eq10CycleBand L)) (volume.restrict B)
    let G := (eq10PhysicalSynthesis (a + b)).operator
      (volume.restrict (eq10CycleBand P)) (volume.restrict H)
    (∀ i, GA (GA.adjoint (u i)) = (ell i : ℂ) • u i) →
    (∀ j, GB (GB.adjoint (v j)) = (eta j : ℂ) • v j) →
    ∃ d : HilbertBasis (I × J) ℂ (Lp ℂ 2 (volume.restrict H)),
      (∀ i j, ⇑(d (i, j)) =ᵐ[volume.restrict H] fun x => u i (e x).1 * v j (e x).2) ∧
      ∀ p, G (G.adjoint (d p)) = ((ell p.1 * eta p.2 : ℝ) : ℂ) • d p := by
  intro e H P GA GB G hU hV
  let μ : Measure (PhysicalSpace (a + b)) := volume.restrict H
  have hBasis : ∃ d : HilbertBasis (I × J) ℂ (Lp ℂ 2 μ),
      ∀ i j, ⇑(d (i, j)) =ᵐ[μ] fun x => u i (e x).1 * v j (e x).2 :=
    eq14_native_flat_cartesian_hilbertBasis A B u v
  obtain ⟨d, hd⟩ := hBasis
  refine ⟨d, hd, ?_⟩
  rintro ⟨i, j⟩
  have hPair : ∃ w : Lp ℂ 2 μ,
      (⇑w =ᵐ[μ] fun x => u i (e x).1 * v j (e x).2) ∧
      (⇑(G (G.adjoint w)) =ᵐ[μ] fun x =>
        (∫ y in A, eq10AngularCountKernel F (e x).1 y * u i y) *
          (∫ y in B, eq10AngularCountKernel L (e x).2 y * v j y)) :=
    eq14_native_cartesian_spatial_action_pair A F B L (u i) (v j)
  obtain ⟨w, hw, hW⟩ := hPair
  have hwEq : w = d (i, j) := Lp.ext (hw.trans (hd i j).symm)
  rw [hwEq] at hW
  have hpA := eq14_native_factor_integral_of_eigen A F (u i) (ell i) (hU i)
  have hpB := eq14_native_factor_integral_of_eigen B L (v j) (eta j) (hV j)
  have hM : MeasurePreserving e (volume.restrict H)
      ((volume.restrict A).prod (volume.restrict B)) := eq14_native_pair_restricted_measure A B
  have hFlatA := hM.quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_fst (μ := volume.restrict A) (ν := volume.restrict B)).ae hpA)
  have hFlatB := hM.quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_snd (μ := volume.restrict A) (ν := volume.restrict B)).ae hpB)
  apply Lp.ext
  filter_upwards [hW, hFlatA, hFlatB, hd i j,
    eq14_complexLp_smul_readback (((ell i * eta j : ℝ) : ℂ)) (d (i, j))] with x hx ha hb hvx hs
  rw [hx, ha, hb, hs, hvx, Complex.ofReal_mul]
  ac_rfl

/-- The nonzero product modes are *exactly* pairs of nonzero factor
modes. The equivalence forgets no multiplicities, even at ties. -/
def eq14NativeNonzeroPairIndex {I J : Type*} (ell : I → ℝ) (eta : J → ℝ) :
    {p : I × J // ell p.1 * eta p.2 ≠ 0} ≃
      ({i : I // ell i ≠ 0} × {j : J // eta j ≠ 0}) where
  toFun p :=
    (⟨p.val.1, fun h => p.property (by rw [h, zero_mul])⟩,
     ⟨p.val.2, fun h => p.property (by rw [h, mul_zero])⟩)
  invFun p := ⟨(p.1.val, p.2.val), mul_ne_zero p.1.property p.2.property⟩
  left_inv p := Subtype.ext rfl
  right_inv p := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

end C181Broader
