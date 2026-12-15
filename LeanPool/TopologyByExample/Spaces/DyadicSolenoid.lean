/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.IndecomposableInverseLimits
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
/-!
# The dyadic solenoid

The carrier is the inverse limit of complex unit circles under squaring, also
realized as a closed subgroup of the product. The circle bonding criterion
proves indecomposability; group translations prove homogeneity.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set
open TopologyByExample.SequentialInverseLimit

namespace TopologyByExample.DyadicSolenoid

/-- The degree-two bonding map of the circle. -/
def square : C(Circle, Circle) where
  toFun z := z ^ 2
  continuous_toFun := by fun_prop

/-- Every circle point has a square root on the circle. -/
theorem surjective_square : Function.Surjective square := by
  intro z
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  refine ⟨Circle.exp (t / 2), ?_⟩
  change Circle.exp (t / 2) ^ 2 = Circle.exp t
  rw [← Circle.exp_natCast_mul]
  congr 1
  ring

/-- Negating a point preserves its square. -/
theorem square_neg (z : Circle) : square (-z) = square z := by
  apply Circle.ext
  simp [square]

/-- A circle point with zero imaginary part is one of the two real endpoints. -/
theorem eq_one_or_neg_one_of_im_zero {z : Circle} (hz : (z : ℂ).im = 0) :
    z = 1 ∨ z = -1 := by
  have hn := Circle.normSq_coe z
  rw [Complex.normSq_apply, hz] at hn
  have hp : ((z : ℂ).re - 1) * ((z : ℂ).re + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hp with h | h
  · left
    apply Circle.ext
    apply Complex.ext <;> simp_all
    linarith
  · right
    apply Circle.ext
    apply Complex.ext <;> simp_all
    linarith

/-- Rotation relative to a circle point, followed by the imaginary coordinate. -/
def sideCoordinate (u z : Circle) : ℝ := ((z / u : Circle) : ℂ).im

/-- The side coordinate is continuous. -/
theorem continuous_sideCoordinate (u : Circle) : Continuous (sideCoordinate u) := by
  unfold sideCoordinate
  fun_prop

/-- Negation exchanges the two sides of a diameter. -/
theorem sideCoordinate_neg (u z : Circle) : sideCoordinate u (-z) = -sideCoordinate u z := by
  simp [sideCoordinate, neg_div]

/-- Missing a square value excludes the two endpoints of the corresponding diameter. -/
theorem sideCoordinate_ne_zero {u z : Circle} (hz : square z ≠ square u) :
    sideCoordinate u z ≠ 0 := by
  intro he
  have h : (z / u) ^ 2 = 1 := by
    rcases eq_one_or_neg_one_of_im_zero he with h | h <;> simp [h]
  rw [div_pow, div_eq_one] at h
  exact hz h

/-- Every square fiber has representatives on both closed sides of any diameter. -/
theorem square_fiber_both_sides (u y : Circle) :
    ∃ r s : Circle, square r = y ∧ square s = y ∧
      sideCoordinate u r ≤ 0 ∧ 0 ≤ sideCoordinate u s := by
  obtain ⟨z, hz⟩ := surjective_square y
  by_cases h : sideCoordinate u z ≤ 0
  · exact ⟨z, -z, hz, (square_neg z).trans hz, h, by rw [sideCoordinate_neg]; linarith⟩
  · exact ⟨-z, z, (square_neg z).trans hz, hz, by rw [sideCoordinate_neg]; linarith,
      (not_le.mp h).le⟩

/-- In a two-connected-set cover of the circle, one square image is the whole circle. -/
theorem square_cover {A B : Set Circle} (hA : IsPreconnected A)
    (hcover : A ∪ B = univ) : square '' A = univ ∨ square '' B = univ := by
  classical
  by_cases hfull : square '' A = univ
  · exact Or.inl hfull
  right
  obtain ⟨a, ha⟩ := (ne_univ_iff_exists_notMem _).mp hfull
  obtain ⟨u, hu⟩ := surjective_square a
  have hnonzero (z : Circle) (hz : z ∈ A) : sideCoordinate u z ≠ 0 := by
    apply sideCoordinate_ne_zero
    intro he
    exact ha ⟨z, hz, he.trans hu⟩
  have hsides : A ⊆ {z | 0 < sideCoordinate u z} ∨ A ⊆ {z | sideCoordinate u z < 0} :=
    hA.mapsTo_Ioi_or_Iio (continuous_sideCoordinate u).continuousOn hnonzero
  apply eq_univ_of_forall
  intro y
  obtain ⟨r, s, hr, hs, hrl, hsr⟩ := square_fiber_both_sides u y
  rcases hsides with hpos | hneg
  · refine ⟨r, ?_, hr⟩
    have hc : r ∈ A ∪ B := hcover ▸ mem_univ r
    exact hc.resolve_left fun hA ↦ (not_lt_of_ge hrl) (hpos hA)
  · refine ⟨s, ?_, hs⟩
    have hc : s ∈ A ∪ B := hcover ▸ mem_univ s
    exact hc.resolve_left fun hA ↦ (not_lt_of_ge hsr) (hneg hA)

/-- The compatible sequences form a subgroup of the product of circles. -/
def subgroup : Subgroup (ℕ → Circle) where
  carrier := SequentialInverseLimit.carrier (X := fun _ ↦ Circle) (fun _ ↦ square)
  one_mem' n := by simp [square]
  mul_mem' {x y} hx hy n := by
    have hx' : x (n + 1) ^ 2 = x n := hx n
    have hy' : y (n + 1) ^ 2 = y n := hy n
    change (x (n + 1) * y (n + 1)) ^ 2 = x n * y n
    rw [mul_pow, hx', hy']
  inv_mem' {x} hx n := by
    have hx' : x (n + 1) ^ 2 = x n := hx n
    change (x (n + 1))⁻¹ ^ 2 = (x n)⁻¹
    rw [inv_pow, hx']

/-- The dyadic solenoid as the actual subgroup of compatible circle coordinates. -/
abbrev Space : Type := subgroup

instance : CompactSpace Space :=
  inferInstanceAs (CompactSpace (Limit (X := fun _ ↦ Circle) (fun _ : ℕ ↦ square)))

instance : ConnectedSpace Space :=
  inferInstanceAs (ConnectedSpace (Limit (X := fun _ ↦ Circle) (fun _ : ℕ ↦ square)))

instance : TopologicalSpace.MetrizableSpace Space :=
  inferInstanceAs
    (TopologicalSpace.MetrizableSpace (Limit (X := fun _ ↦ Circle) (fun _ : ℕ ↦ square)))

instance : SecondCountableTopology Space :=
  inferInstanceAs
    (SecondCountableTopology (Limit (X := fun _ ↦ Circle) (fun _ : ℕ ↦ square)))

/-- Every solenoid coordinate projection is onto. -/
theorem surjective_projection (n : ℕ) :
    Function.Surjective
      (SequentialInverseLimit.projection (X := fun _ ↦ Circle) (fun _ ↦ square) n) :=
  SequentialInverseLimit.surjective_projection (X := fun _ ↦ Circle) _
    (fun _ ↦ surjective_square) n

instance : Nontrivial Space := by
  obtain ⟨x, hx⟩ := surjective_projection 0 (Circle.exp Real.pi)
  obtain ⟨y, hy⟩ := surjective_projection 0 1
  refine ⟨⟨x, y, ?_⟩⟩
  intro h
  have he := hx.symm.trans ((congrArg
    (SequentialInverseLimit.projection (X := fun _ ↦ Circle) (fun _ ↦ square) 0) h).trans hy)
  exact Circle.exp_pi_ne_one he

/-- The degree-two circle inverse limit is indecomposable. -/
theorem indecomposable : IndecomposableSpace Space :=
  SequentialInverseLimit.indecomposableSpace (X := fun _ ↦ Circle) (fun _ ↦ square)
    (fun _ ↦ surjective_square) (fun _ _ _ _ hA _ _ hcover ↦ square_cover hA hcover)

/-- Group translations carry any chosen solenoid point to any other. -/
theorem homogeneous (x y : Space) : ∃ h : Space ≃ₜ Space, h x = y := by
  refine ⟨Homeomorph.mulLeft (y * x⁻¹), ?_⟩
  simp

end TopologyByExample.DyadicSolenoid
