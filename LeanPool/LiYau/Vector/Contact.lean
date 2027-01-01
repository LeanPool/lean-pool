/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Cost
public import LeanPool.LiYau.Compact.Penalty

/-! # Viscosity bound and the error on active quadratic branches -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable {y z : X} {r : ℝ} {a : ι → ℝ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {φ : X → F}

open LiYau.Envelope

/-- Smooth upper tests satisfy the subunit differential inequality. -/
def Contact (V : ι → Field I X) (f : X → ℝ) : Prop :=
  ∀ (x : X) (g : X → ℝ), CMDiff ∞ g → IsLocalMax (f - g) x →
    ∀ a : ι → ℝ, (∑ i, a i^2) ≤ 1 → (∑ i, a i * horizontal (V i) g x) ≤ 1

theorem unit_of_direction (b : ∀ a : ι → ℝ, (∑ i, a i^2) ≤ 1 →
    (∑ i, a i * horizontal (V i) f x) ≤ 1) : horizontalPair V f f x ≤ 1 := by
  let g := fun i => horizontal (V i) f x
  let M := ∑ i, g i ^ 2
  unfold horizontalPair
  simp only [← sq]
  change M ≤ 1
  by_contra! p
  have u : 0 < M := zero_lt_one.trans p
  have k : (∑ i, (g i / √M)^2) ≤ 1 := by
    simp only [div_pow,← Finset.sum_div,Real.sq_sqrt u.le]
    exact (div_self u.ne').le
  have y : (∑ i, g i / √M * g i) ≤ 1 := b _ k
  simp only [div_mul_eq_mul_div,← sq,← Finset.sum_div] at y
  have z : M ≤ √M := by simpa only [one_mul] using! (div_le_iff₀ (sqrt_pos.mpr u)).mp y
  nlinarith [sq_sqrt u.le]

theorem branch_diff (c : CMDiff ∞ φ) (v : Field I X) (f : X → ℝ) (n : ℕ) (x y : X) :
    horizontal v (fun z => branch f (cost φ) n z y) x =
      -(n:ℝ) * horizontal v (fun z => cost φ z y) x := by
  change horizontal v ((fun _ => f y) - ((fun _ => (n:ℝ)) * fun z => cost φ z y)) x = _
  have j := cost_smooth c y
  unfold horizontal
  rw [mvfderiv_sub mdifferentiableAt_const
    (((contMDiff_const (c:=(n:ℝ))).mul j).mdifferentiableAt (by simp)),mvfderiv_const]
  rw [mvfderiv_mul mdifferentiableAt_const ((j x).mdifferentiableAt (by simp))]
  simp [mvfderiv_const]

theorem active_bound {K : Set X} {L : ι → ℝ} (c : CMDiff ∞ φ)
    (l : ∀ i, ‖push φ (V i) x - push φ (V i) y‖ ≤ L i * ‖φ x - φ y‖)
    (p : Contact V f) {n : ℕ} (m : IsMaxOn (branch f (cost φ) n x) K y)
    (hy : y ∈ interior K) (j : (∑ i, a i ^ 2) ≤ 1) :
    (∑ i, a i * horizontal (V i) (fun z => branch f (cost φ) n z y) x)
      ≤ 1 + (∑ i, 2 * L i) * (n * cost φ x y) := by
  let g := (n:ℝ) • fun z => cost φ z x
  have d : CMDiff ∞ g := contMDiff_const.mul (cost_smooth c x)
  have e : IsLocalMax (f-g) y := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hy] with z hz
    simpa only [branch,cost_comm φ x,g,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] using
      (show branch f (cost φ) n x z ≤ branch f (cost φ) n x y from m hz)
  refine le_trans ?_ (add_le_add_left (p y g d e a j) _)
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h : |a i| ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs,one_pow]
    exact (Finset.single_le_sum (f:=fun i => a i^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans j
  have w := cost_error c (V i) (l i)
  have z := (mul_le_of_le_one_left (abs_nonneg _) h).trans w
  rw [← abs_mul] at z
  have r := mul_le_mul_of_nonneg_left (abs_le.mp z).1 (Nat.cast_nonneg (α:=ℝ) n)
  have b : horizontal (V i) g y = n * horizontal (V i) (fun z => cost φ z x) y := by
    change horizontal (V i) ((fun _ => (n:ℝ)) * fun z => cost φ z x) y = _
    rw [horizontal_mul _ contMDiff_const (cost_smooth c x)]
    simp [horizontal,mvfderiv_const]
  rw [branch_diff c,b]
  linarith

end VectorForm
end
end LiYau
