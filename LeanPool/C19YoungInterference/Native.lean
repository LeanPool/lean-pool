/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Port of the MIT-licensed upstream proof by G. D. Partin. -/
module

public import LeanPool.C19Core.Extensions.InfiniteDynamics
public import Mathlib.Data.ZMod.Basic

/-! # Exact periodic χ evolution and its weak-launch tangent -/
@[expose] public section

namespace YoungInterference

noncomputable section
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate
open Stage1Native Stage1Native.SharedAction
open scoped BigOperators
namespace Native
open LeanEinstein.Stage1.InfiniteDynamics

/-- The three-dimensional periodic lattice of the given side length. -/
abbrev Torus (N : ℕ) := Fin 3 → ZMod N
/-- A real three-component field on the periodic lattice at one time layer. -/
abbrev Layer (N : ℕ) := Torus N → Fin 3 → ℝ

/-- Reduce integer coordinates modulo the periodic side length. -/
def wrap {N : ℕ} (x : CubicSite) : Torus N := fun j => x j

/-- Move a periodic site by a single native C19 displacement. -/
def shift {N : ℕ} (x : Torus N) (d : C19Neighbor) : Torus N :=
  fun j => x j + c19Coord j d

theorem wrap_neighbor {N : ℕ} (x : CubicSite) (d : C19Neighbor) :
    wrap (N := N) (infiniteGeometry.neighbor x d) = shift (wrap x) d := by
  ext j
  simp [infiniteGeometry, wrap, shift]

/-- Weighted C19 difference operator on one real field component. -/
def laplace {N : ℕ} (u : Layer N) (x : Torus N) (j : Fin 3) : ℝ :=
  ∑ d : C19Neighbor, c19Weight d * (u x j - u (shift x d) j)

/-- Squared Euclidean amplitude of the real three-component field at one site. -/
def radiusSq (v : Fin 3 → ℝ) : ℝ := ∑ j, (v j) ^ 2

/-- Radial restoring coefficient on the real zero-matter slice. -/
def well (v : Fin 3 → ℝ) : ℝ := 3 * (radiusSq v - 19 ^ 2) ^ 5 / 19 ^ 8

/-- Next real layer in the exact centered zero-matter recurrence. -/
def layerStep {N : ℕ} (h : ℝ) (p q : Layer N) : Layer N :=
  fun x j => 2 * q x j - p x j - h ^ 2 * (well (q x) * q x j + 2 * laplace q x j)

/-- Embed a real periodic layer into the complex infinite native fields. -/
def lift {N : ℕ} (u : Layer N) : Field :=
  ⟨0, fun x j => (u (wrap x) j : ℂ)⟩

private theorem lap_lift {N : ℕ} (u : Layer N) (x : CubicSite) (j : Fin 3) :
    lap (lift u).chi x j = (laplace u (wrap x) j : ℂ) := by
  simp only [lap, scalarC19Laplacian, laplace, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_sub, lift, wrap_neighbor]

private theorem area_zero {N : ℕ} (u : Layer N) (x : CubicSite) :
    areaLap (lift u) x = 0 := by
  funext j
  have hw (y : CubicSite) : W (lift u) y = 0 := by
    funext k
    fin_cases k <;> simp [lift, wedge]
  simp [areaLap, lap, scalarC19Laplacian, hw]

private theorem lift_density {N : ℕ} (u : Layer N) (x : CubicSite) :
    density ((lift u).chi x) = radiusSq (u (wrap x)) := by
  simp [density, radiusSq, lift, Complex.normSq_apply, pow_two]

/-- The periodic real slice is an invariant preparation of the full
complex two-field action. χ is updated, including the nonlinear well. -/
theorem lift_next {N : ℕ} (h : ℝ) (p q : Layer N) :
    next h (lift p) (lift q) = lift (layerStep h p q) := by
  have hp : (next h (lift p) (lift q)).psi = (lift (layerStep h p q)).psi := by
    funext x j
    have ha (u : C3) : adj u 0 j = 0 := by fin_cases j <;> simp [adj]
    simp only [next, advance, gradP, area_zero, matterGradient,
      LeanDirac.c3Add, LeanDirac.c3ScaleReal]
    simp [ha, lift]
  have hc : (next h (lift p) (lift q)).chi = (lift (layerStep h p q)).chi := by
    funext x j
    simp only [next, advance, gradC, regulatorGradient, area_zero, lift_density]
    simp only [LeanDirac.c3Add, LeanDirac.c3ScaleReal, lap_lift]
    have hz : (lift q).psi x = 0 := rfl
    rw [hz]
    have ha : adj (0 : C3) 0 j = 0 := by fin_cases j <;> simp [adj]
    simp [ha, layerStep, well, lift, density]
  cases h₁ : next h (lift p) (lift q)
  cases h₂ : lift (layerStep h p q)
  rw [h₁, h₂] at hp hc
  cases hp
  cases hc
  rfl

/-- Evolve the real periodic slices from two initial time layers. -/
def layers {N : ℕ} (h : ℝ) (p q : Layer N) : ℕ → Layer N
  | 0 => p
  | 1 => q
  | n + 2 => layerStep h (layers h p q n) (layers h p q (n + 1))

theorem history_lift {N : ℕ} (h : ℝ) (p q : Layer N) (n : ℕ) :
    evolve h (lift p) (lift q) n = lift (layers h p q n) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h₀ h₁ =>
    rw [evolve, layers, h₀, h₁, lift_next]

/-- Every layer comes from the variational C19Core action with B = 1. -/
theorem variational_history {N : ℕ} (h : ℝ) (p q : Layer N) :
    FreelyEvolves h (fun n => lift (layers h p q n)) := by
  have he : evolve h (lift p) (lift q) = fun n => lift (layers h p q n) :=
    funext (history_lift h p q)
  rw [← he]
  exact free h (lift p) (lift q)

/-- Homogeneous norm-19 radial reference with zero transverse components. -/
def reference {N : ℕ} : Layer N := fun _ j => if j = 0 then 19 else 0

@[simp] theorem reference_radiusSq {N : ℕ} (x : Torus N) :
    radiusSq (reference x) = 19 ^ 2 := by
  simp [radiusSq, reference]

theorem fixed_reference {N : ℕ} (h : ℝ) :
    layerStep h (reference : Layer N) reference = reference := by
  funext x j
  simp [layerStep, well, laplace, reference]
  split <;> ring

/-- Centered spring step in the linearized transverse dynamics. -/
def linearStep {N : ℕ} (h : ℝ) (p q : Layer N) : Layer N :=
  fun x j => 2 * q x j - p x j - h ^ 2 * (2 * laplace q x j)

/-- First-variation history with the specified two initial perturbations. -/
def tangent {N : ℕ} (h : ℝ) (p q : Layer N) : ℕ → Layer N
  | 0 => p
  | 1 => q
  | n + 2 => linearStep h (tangent h p q n) (tangent h p q (n + 1))

/-- Add an amplitude-scaled disturbance to the homogeneous reference. -/
def prepare {N : ℕ} (a : ℝ) (p : Layer N) : Layer N :=
  reference + a • p

/-- Exact periodic history prepared with the given perturbation amplitude. -/
def launched {N : ℕ} (h : ℝ) (p q : Layer N) (a : ℝ) (n : ℕ) : Layer N :=
  layers h (prepare a p) (prepare a q) n

@[simp] theorem launched_zero {N : ℕ} (h : ℝ) (p q : Layer N) (n : ℕ) :
    launched h p q 0 n = reference := by
  induction n using Nat.twoStepInduction with
  | zero => simp [launched, layers, prepare]
  | one => simp [launched, layers, prepare]
  | more n h₀ h₁ =>
    change layerStep h (launched h p q 0 n) (launched h p q 0 (n + 1)) = _
    rw [h₀, h₁, fixed_reference]

private theorem well_derivative {f : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ}
    (hd : ∀ j, HasDerivAt (fun a => f a j) (v j) 0)
    (hb : radiusSq (f 0) = 19 ^ 2) : HasDerivAt (fun a => well (f a)) 0 0 := by
  have hs := HasDerivAt.sum (u := Finset.univ) (fun j _ => (hd j).pow 2)
  have hg := ((hs.sub_const ((19 : ℝ) ^ 2)).pow 5).const_mul 3 |>.div_const ((19 : ℝ) ^ 8)
  convert hg using 1
  · funext a
    simp [well, radiusSq, Finset.sum_apply]
  · simp only [radiusSq] at hb
    simp [Finset.sum_apply, hb]

private theorem laplace_derivative {N : ℕ} {f : ℝ → Layer N} {v : Layer N}
    (hd : ∀ x j, HasDerivAt (fun a => f a x j) (v x j) 0) (x : Torus N) (j : Fin 3) :
    HasDerivAt (fun a => laplace (f a) x j) (laplace v x j) 0 := by
  exact HasDerivAt.sum (u := Finset.univ) (fun d _ =>
    ((hd x j).sub (hd (shift x d) j)).const_mul (c19Weight d))

/-- At each fixed time layer, differentiate the actual nonlinear history.
The homogeneous χ well makes no first-order contribution. -/
theorem launched_derivative {N : ℕ} (h : ℝ) (p q : Layer N) (n : ℕ)
    (x : Torus N) (j : Fin 3) :
    HasDerivAt (fun a => launched h p q a n x j) (tangent h p q n x j) 0 := by
  induction n using Nat.twoStepInduction generalizing x j with
  | zero =>
    simpa [launched, layers, tangent, prepare] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (p x j)).const_add (reference x j))
  | one =>
    simpa [launched, layers, tangent, prepare] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (q x j)).const_add (reference x j))
  | more n h₀ h₁ =>
    have hw := well_derivative (h₁ x)
      (show radiusSq (launched h p q 0 (n + 1) x) = 19 ^ 2 by simp)
    have hw₀ : well (reference x) = 0 := by simp [well]
    have hg := ((hw.mul (h₁ x j)).add
      ((laplace_derivative h₁ x j).const_mul 2)).const_mul (h ^ 2)
    have he := (((h₁ x j).const_mul 2).sub (h₀ x j)).sub hg
    have he₀ : HasDerivAt (fun a => layerStep h (launched h p q a n)
        (launched h p q a (n + 1)) x j)
        (linearStep h (tangent h p q n) (tangent h p q (n + 1)) x j) 0 := by
      convert he using 1
      · funext a
        rfl
      · simp [linearStep, hw₀]
    exact he₀

end Native
end
end YoungInterference
