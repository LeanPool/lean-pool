/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSelectedThermalLimit

/-! # Cubic Selected Thermal Law -/

@[expose] public section

namespace U1.Chi
open Finset Filter U1.OpenFace
open scoped Topology
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Exact atom of a finite observed correction vector in the selected local state. -/
def selectedThermalAtom {W : Type*} [Fintype W] (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (q : W → Site) (v : W → Bit) : ℝ :=
  (selectedThermal_local_limit u hu hs q (fun y => if y = v then 1 else 0)
      (fun y => by split <;> norm_num) (fun y => by split <;> norm_num)).choose

theorem selectedThermalAtom_tendsto {W : Type*} [Fintype W] (u : ℝ) (hu : 0 ≤ u)
    (hs : 629856 * u < 1) (q : W → Site) (v : W → Bit) :
    Tendsto (selectedThermalExpect u q (fun y => if y = v then 1 else 0)) atTop
      (𝓝 (selectedThermalAtom u hu hs q v)) :=
  (selectedThermal_local_limit u hu hs q (fun y => if y = v then 1 else 0)
      (fun y => by split <;> norm_num) (fun y => by split <;> norm_num)).choose_spec

theorem selectedThermalExpect_nonneg {W : Type*} (u : ℝ) (hu : 0 ≤ u) (q : W → Site)
    (f : (W → Bit) → ℝ) (hf : ∀ v, 0 ≤ f v) (j : ℕ) : 0 ≤ selectedThermalExpect u q f j :=
  by
  unfold selectedThermalExpect torusThermalExpectation
  exact
    sum_nonneg
      (fun G _ =>
        mul_nonneg (torusNativeGasMass_nonneg (cubicSelectedPeriod j) _ u hu G) (hf _))

theorem selectedThermalAtom_nonneg {W : Type*} [Fintype W] (u : ℝ) (hu : 0 ≤ u)
    (hs : 629856 * u < 1) (q : W → Site) (v : W → Bit) :
    0 ≤ selectedThermalAtom u hu hs q v :=
  le_of_tendsto_of_tendsto tendsto_const_nhds (selectedThermalAtom_tendsto u hu hs q v)
    (Eventually.of_forall fun j =>
      selectedThermalExpect_nonneg u hu q (fun y => if y = v then 1 else 0)
        (fun y => by split <;> norm_num) j)

theorem selectedThermalExpect_one {W : Type*} (u : ℝ) (hu : 0 ≤ u) (q : W → Site) (j : ℕ) :
    selectedThermalExpect u q (fun _ => 1) j = 1 :=
  by
  unfold selectedThermalExpect torusThermalExpectation
  simpa only [mul_one] using torusNativeGasMass_total (cubicSelectedPeriod j) _ u hu

/-- Any real-valued finite observable has the ordinary finite atom expansion,
so limit-passing is not restricted to indicator observables. -/
theorem selectedThermalExpect_atom_expand {W : Type*} [Fintype W] (u : ℝ) (q : W → Site)
    (f : (W → Bit) → ℝ) (j : ℕ) :
    selectedThermalExpect u q f j =
      ∑ v, selectedThermalExpect u q (fun y => if y = v then 1 else 0) j * f v :=
  by
  unfold selectedThermalExpect torusThermalExpectation
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro G _
  simp_rw [mul_assoc]
  rw [← mul_sum]
  congr 1
  let v₀ := fun w =>
    torusGasFill (cubicSelectedPeriod j) (cubicWrapCutoff (cubicSelectedPeriod j))
      (cubicWrapCutoff_legal (cubicSelectedPeriod_large j)) G
      (torusProject (cubicSelectedPeriod j) (q w))
  change f v₀ = ∑ v, (if v₀ = v then (1 : ℝ) else 0) * f v
  rw [sum_eq_single v₀]
  · simp
  · intro v _ h
    simp [Ne.symm h]
  · simp

theorem selectedThermalExpect_tendsto {W : Type*} [Fintype W] (u : ℝ) (hu : 0 ≤ u)
    (hs : 629856 * u < 1) (q : W → Site) (f : (W → Bit) → ℝ) :
    Tendsto (selectedThermalExpect u q f) atTop
      (𝓝 (∑ v, selectedThermalAtom u hu hs q v * f v)) :=
  by
  rw [show selectedThermalExpect u q f = _ from
      funext (selectedThermalExpect_atom_expand u q f)]
  have h (S : Finset (W → Bit)) :
    Tendsto
      (fun j => ∑ v ∈ S, selectedThermalExpect u q (fun y => if y = v then 1 else 0) j * f v)
      atTop (𝓝 (∑ v ∈ S, selectedThermalAtom u hu hs q v * f v)) :=
    by
    induction S using Finset.induction_on with
    | empty =>
      simpa only [sum_empty] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    | @insert v S hv ih =>
      simpa only [sum_insert hv] using
        ((selectedThermalAtom_tendsto u hu hs q v).mul_const (f v)).add ih
  exact h univ

theorem selectedThermalAtom_total {W : Type*} [Fintype W] (u : ℝ) (hu : 0 ≤ u)
    (hs : 629856 * u < 1) (q : W → Site) : ∑ v, selectedThermalAtom u hu hs q v = 1 :=
  by
  have h₁ := selectedThermalExpect_tendsto u hu hs q (fun _ => 1)
  have h₂ : Tendsto (selectedThermalExpect u q (fun _ => 1)) atTop (𝓝 1) :=
    by
    rw [show selectedThermalExpect u q (fun _ => 1) = (fun _ => 1) from
        funext (selectedThermalExpect_one u hu q)]
    exact tendsto_const_nhds
  simpa only [mul_one] using tendsto_nhds_unique h₁ h₂

theorem selectedThermalExpect_pullback {V W : Type*} (u : ℝ) (q : W → Site) (a : V → W)
    (f : (V → Bit) → ℝ) (j : ℕ) :
    selectedThermalExpect u (q ∘ a) f j = selectedThermalExpect u q (fun t => f (t ∘ a)) j :=
  rfl

/-- All selected finite thermal laws are consistent under actual coordinate
restriction, reordering and repeated coordinate readout. -/
theorem selectedThermalAtom_pullback {V W : Type*} [Fintype V] [Fintype W] (u : ℝ)
    (hu : 0 ≤ u) (hs : 629856 * u < 1) (q : W → Site) (a : V → W) (f : (V → Bit) → ℝ) :
    (∑ v, selectedThermalAtom u hu hs (q ∘ a) v * f v) =
      ∑ w, selectedThermalAtom u hu hs q w * f (w ∘ a) :=
  by
  apply tendsto_nhds_unique (selectedThermalExpect_tendsto u hu hs (q ∘ a) f)
  exact selectedThermalExpect_tendsto u hu hs q (fun w => f (w ∘ a))

end
end U1.Chi
