/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativeAngularCartesianPair
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! # Eq14 Native Cartesian Spatial Action -/

public section
noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace C181Broader

/-- Restrict the exact flat block chart to the actual two aperture factors.
No exceptional set or multiplicative density enters the restricted volume. -/
theorem eq14_native_pair_restricted_measure {a b : ℕ}
    (A : Set (PhysicalSpace a)) (B : Set (PhysicalSpace b)) :
    let e := eq14NativePairCoordinates a b
    MeasurePreserving e (volume.restrict (e ⁻¹' (A ×ˢ B)))
      ((volume.restrict A).prod (volume.restrict B)) := by
  intro e
  refine ⟨e.measurable, ?_⟩
  rw [← e.restrict_map, (eq14_native_pair_coordinates_measure a b).map_eq]
  exact (Measure.prod_restrict (μ := (volume : Measure (PhysicalSpace a)))
    (ν := (volume : Measure (PhysicalSpace b))) A B).symm

/-- The separated product of genuine aperture L² vectors pulls back to
the actual flat Cartesian aperture with its original Lebesgue measure. -/
theorem eq14_native_pair_restricted_memLp {a b : ℕ}
    (A : Set (PhysicalSpace a)) (B : Set (PhysicalSpace b))
    (u : Lp ℂ 2 (volume.restrict A)) (v : Lp ℂ 2 (volume.restrict B)) :
    let e := eq14NativePairCoordinates a b
    MemLp (fun x : PhysicalSpace (a + b) => u (e x).1 * v (e x).2)
      2 (volume.restrict (e ⁻¹' (A ×ˢ B))) := by
  intro e
  let T (z : PhysicalSpace a × PhysicalSpace b) := u z.1 * v z.2
  have hStrong : AEStronglyMeasurable T ((volume.restrict A).prod (volume.restrict B)) :=
    (Lp.aestronglyMeasurable u).comp_fst.mul (Lp.aestronglyMeasurable v).comp_snd
  have hu := (Lp.memLp u).integrable_norm_pow (p := 2) two_ne_zero
  have hv := (Lp.memLp v).integrable_norm_pow (p := 2) two_ne_zero
  have hPair : MemLp T 2 ((volume.restrict A).prod (volume.restrict B)) := by
    apply (memLp_two_iff_integrable_sq_norm hStrong).2
    simpa only [T, norm_mul, mul_pow] using hu.mul_prod hv
  exact hPair.comp_measurePreserving (eq14_native_pair_restricted_measure A B)

/-- Actual aperture-space `G G*` of C181 on a separated L² input for
the flattened Cartesian pair. Both factors use the authentic angular
kernels; the flat left side uses the original physical synthesis and
adjoint, with exactly the original band conversion and restricted Haar
measure. This proves true action on elementary products; completeness
of a product eigenbasis is not asserted. -/
theorem eq14_native_cartesian_spatial_action_pair {a b : ℕ}
    (A F : Set (PhysicalSpace a)) (B L : Set (PhysicalSpace b))
    [IsFiniteMeasure (volume.restrict
      (eq10CycleBand ((eq14NativePairCoordinates a b) ⁻¹' (F ×ˢ L))))]
    [IsFiniteMeasure (volume.restrict ((eq14NativePairCoordinates a b) ⁻¹' (A ×ˢ B)))]
    (u : Lp ℂ 2 (volume.restrict A)) (v : Lp ℂ 2 (volume.restrict B)) :
    let e := eq14NativePairCoordinates a b
    let H := e ⁻¹' (A ×ˢ B)
    let P := e ⁻¹' (F ×ˢ L)
    let G := (eq10PhysicalSynthesis (a + b)).operator
      (volume.restrict (eq10CycleBand P)) (volume.restrict H)
    ∃ w : Lp ℂ 2 (volume.restrict H),
      (⇑w =ᵐ[volume.restrict H] fun x => u (e x).1 * v (e x).2) ∧
      (⇑(G (G.adjoint w)) =ᵐ[volume.restrict H] fun x =>
        (∫ y in A, eq10AngularCountKernel F (e x).1 y * u y) *
          (∫ y in B, eq10AngularCountKernel L (e x).2 y * v y)) := by
  intro e H P G
  let T (x : PhysicalSpace (a + b)) := u (e x).1 * v (e x).2
  have hT : MemLp T 2 (volume.restrict H) :=
    eq14_native_pair_restricted_memLp A B u v
  let w := hT.toLp T
  have hw : ⇑w =ᵐ[volume.restrict H] T := hT.coeFn_toLp
  refine ⟨w, hw, ?_⟩
  have hG : ⇑(G (G.adjoint w)) =ᵐ[volume.restrict H]
      (fun x => ∫ y in H, eq10AngularCountKernel P x y * w y) :=
    eq10True_spatial_angular_count_action P H w
  have hM : MeasurePreserving e (volume.restrict H)
      ((volume.restrict A).prod (volume.restrict B)) := eq14_native_pair_restricted_measure A B
  filter_upwards [hG] with x hx
  let f (y : PhysicalSpace a) := eq10AngularCountKernel F (e x).1 y * u y
  let g (y : PhysicalSpace b) := eq10AngularCountKernel L (e x).2 y * v y
  calc
    _ = ∫ y in H, eq10AngularCountKernel P x y * w y := hx
    _ = ∫ y in H, f (e y).1 * g (e y).2 := by
      apply integral_congr_ae
      filter_upwards [hw] with y hy
      have hk : eq10AngularCountKernel P x y =
          eq10AngularCountKernel F (e x).1 (e y).1 *
            eq10AngularCountKernel L (e x).2 (e y).2 :=
        eq14_native_angular_count_kernel_pair F L x y
      rw [hk, hy]
      dsimp only [T, f, g]
      ring
    _ = ∫ z : PhysicalSpace a × PhysicalSpace b, f z.1 * g z.2
        ∂((volume.restrict A).prod (volume.restrict B)) :=
      hM.integral_comp' (fun z : PhysicalSpace a × PhysicalSpace b => f z.1 * g z.2)
    _ = _ := integral_prod_mul f g

end C181Broader
