/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Action
public import LeanPool.EffectiveBGT.Growth
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Tactic.Positivity.Finset

/-! # Kernel in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local
open Matrix
variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}


variable (h : L.Covered K A)
include h

open Classical in
theorem finite_window : (L.power A 72).Finite := by
  obtain ⟨B, sub, _⟩ := growth h 71 (by decide)
  exact B.finite_toSet.subset sub

open Classical in
theorem window_size [Fintype (Window L A)] :
    (Fintype.card (Window L A) : ℝ) ≤ (param K : ℝ) ^ 71 * A.card := by
  obtain ⟨B, sub, size⟩ := growth h 71 (by decide)
  simp only [multiplier, show ¬ 71 = 0 by decide, show ¬ 71 = 1 by decide,
    show ¬ 71 ≤ 6 by decide, show ¬ 71 ≤ 23 by decide, show ¬ 71 ≤ 57 by decide,
    ite_false, Nat.cast_pow] at size
  let f : Window L A → ↥B := fun x => ⟨x.val, sub x.property⟩
  have inj : Function.Injective f := fun x y eq => Subtype.ext (congrArg (fun t : ↥B => (t.val :
      G)) eq)
  have b := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe] at b
  exact (Nat.cast_le.mpr b).trans size

open Classical in
theorem reverse_edge {x y : Window L A} (e : L.Edge A x y) : L.Edge A y x := by
  obtain ⟨a, ha, m⟩ := e
  obtain ⟨z, _, p⟩ := join h y.property (letter (h.1.2 a ha) h) (by decide)
  exact ⟨_, h.1.2 a ha, (L.assoc m (L.rightInv a) p (L.right x.val)) ▸ p⟩

open Classical in
omit h in
/-- The uniform transition matrix for generator edges inside the local window. -/
def kernel (L : Local G) (A : Finset G) : Matrix (Window L A) (Window L A) ℝ :=
  Matrix.of fun x y => if L.Edge A x y then (A.card : ℝ)⁻¹ else 0

open Classical in
omit h in
/-- The transition matrix multiplied by the cutoff weights at both endpoints. -/
def weighted (u : Window L A → ℝ) : Matrix (Window L A) (Window L A) ℝ :=
  Matrix.of fun x y => u x * L.kernel A x y * u y

open Classical in
theorem hermitian (u : Window L A → ℝ) : (weighted u).IsHermitian := by
  ext x y
  have e : L.Edge A y x ↔ L.Edge A x y :=
    ⟨fun p => reverse_edge h (x := y) (y := x) p, fun p => reverse_edge h (x := x) (y := y) p⟩
  simp only [conjTranspose_apply, star_trivial, weighted, kernel, of_apply, e]
  ring

open Classical in
omit h in
theorem row_card [Fintype (Window L A)] (x : Window L A) :
    (Finset.univ.filter (fun y : Window L A => L.Edge A x y)).card ≤ A.card := by
  let f : Window L A → G := Subtype.val
  let S := Finset.univ.filter (fun y : Window L A => L.Edge A x y)
  have sub : S.image f ⊆ A.image (L.total x) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨a, ha, m⟩ := (Finset.mem_filter.mp hy).2
    exact Finset.mem_image.mpr ⟨a, ha, L.total_eq m⟩
  have t := Finset.card_le_card sub
  rw [Finset.card_image_of_injective S (show Function.Injective f from Subtype.val_injective)] at t
  exact t.trans Finset.card_image_le

open Classical in
theorem card_pos : 0 < (A.card : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨L.e, h.1.1⟩)

open Classical in
theorem row_energy [Fintype (Window L A)] (u : Window L A → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) (x : Window L A) :
    ∑ y, weighted u x y ^ 2 ≤ (A.card : ℝ)⁻¹ := by
  have pos := card_pos h
  calc
    _ ≤ ∑ y : Window L A, if L.Edge A x y then ((A.card : ℝ)⁻¹) ^ 2 else 0 := by
      apply Finset.sum_le_sum
      intro y _
      simp only [weighted, kernel, Matrix.of_apply]
      split
      · have hx := hu x
        have hy := hu y
        have nonneg : 0 ≤ u x * (A.card : ℝ)⁻¹ := mul_nonneg hx.1 (by positivity)
        apply pow_le_pow_left₀ (mul_nonneg nonneg hy.1)
        calc
          _ ≤ 1 * (A.card : ℝ)⁻¹ * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hx.2 (by
              positivity)) hy.2 hy.1 (by positivity)
          _ = _ := by ring
      · simp
    _ = ((Finset.univ.filter (fun y : Window L A => L.Edge A x y)).card : ℝ) *
        ((A.card : ℝ)⁻¹) ^ 2 := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (A.card : ℝ) * ((A.card : ℝ)⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (row_card x)) (by positivity)
    _ = _ := by field_simp

open Classical in
theorem energy [Fintype (Window L A)] (u : Window L A → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ x, ∑ y, weighted u x y ^ 2 ≤ (param K : ℝ) ^ 71 := by
  have pos := card_pos h
  calc
    _ ≤ ∑ _x : Window L A, (A.card : ℝ)⁻¹ :=
      Finset.sum_le_sum (fun i _ => row_energy h u hu i)
    _ = (Fintype.card (Window L A) : ℝ) * (A.card : ℝ)⁻¹ := by simp
    _ ≤ (param K : ℝ) ^ 71 * A.card * (A.card : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right (window_size h) (by positivity)
    _ = _ := by field_simp
end BGT.Local
