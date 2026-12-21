/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.C202AlgebraicModel
public import LeanPool.NoisyCubicShell.C202ThermalBinding
public import LeanPool.NoisyCubicShell.U1.CubicPhysicalCylinderLimit

/-! # Physical Binding -/

public section

namespace C202
open Finset Filter
open scoped Topology

theorem gibbsCylinder_eq_native (N : ℕ) [NeZero N] (J β : ℝ) (O : Finset Site)
    (v : ↥O → Bit) : gibbsCylinder N J β O v = U1.Chi.torusGibbsCylinder N J β O v :=
  rfl

theorem selectedSpinCylinder_eq_native (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (O : Finset Site) (v : ↥O → Bit) :
    selectedSpinCylinder u O v =
      ∑ g : U1.Chi.CubicGroundDual O,
        U1.Chi.cubicHaarMass O g *
          U1.Chi.selectedThermalAtom u hu hs Subtype.val (v - U1.Chi.haarGroundRead O g) :=
  by
  unfold selectedSpinCylinder
  apply Finset.sum_congr rfl
  intro g _
  rw [heat_eq_native u hu hs]
  have hk : (fun i : ↥O => extendGround O g (label i.val)) = U1.Chi.haarGroundRead O g :=
    funext fun i => U1.Chi.cubicHaarExtend_observation O g i
  rw [hk]
  rfl

/-- The finite heat cylinders converge and the unconditioned periodic Gibbs spin cylinders
have the selected ground-plus-thermal local law for the actual Hamiltonian. -/
theorem selectedPhysicalLaw {W : Type*} [Fintype W] (J β : ℝ)
    (hs : 629856 * Real.exp (-2 * β * J) < 1) (q : W → Site) (v : W → Bit) (O : Finset Site)
    (b : ↥O → Bit) :
    let u := Real.exp (-2 * β * J)
    Tendsto (thermalExpectation u q fun y => if y = v then 1 else 0) atTop (𝓝 (heat u q v)) ∧
      Tendsto (fun j => gibbsCylinder (period j) J β O b) atTop
        (𝓝 (selectedSpinCylinder u O b)) :=
  by
  let u := Real.exp (-2 * β * J)
  have hu : 0 ≤ u := Real.exp_nonneg _
  constructor
  · exact heat_tendsto u hu hs q v
  · change
      Tendsto (fun j => gibbsCylinder (period j) J β O b) atTop
        (𝓝 (selectedSpinCylinder u O b))
    rw [selectedSpinCylinder_eq_native u hu hs O b]
    exact
      (U1.Chi.torusGibbsCylinder_tendsto J β hs O b).congr fun j =>
        (gibbsCylinder_eq_native (period j) J β O b).symm

end C202
