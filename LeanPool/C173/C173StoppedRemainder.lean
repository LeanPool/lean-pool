/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173PhysicalStoppedLog

/-! # Stopped logarithmic remainder bounds for the native path likelihood -/

@[expose] public section

open Filter MeasureTheory Set Finset
open scoped Topology

namespace C173

noncomputable section

/-- The error left after extracting the predictable weighted Brownian square. -/
def gridRemainderRow (u σ x : ℝ) (s : Call02.Step ℝ) : ℝ :=
  let d := Call02.dx s σ
  6*u*x^2 * (s.forceIntegral^2 - 2*(σ*s.dw)*s.forceIntegral) +
    4*u*x*d^3 + u*d^4

theorem errorRow_eq_centered_add (u σ x : ℝ) (s : Call02.Step ℝ) :
    Call13.errorRow u σ x s =
      (6*u*σ^2) * (x^2 * (s.dw^2-s.dt)) + gridRemainderRow u σ x s := by
  simp only [Call13.errorRow, gridRemainderRow]
  ring

/-- Squared physical displacements are controlled by raw driving energy and
integrated-force energy. -/
theorem grid_displacement_energy_bound (s : Finset ℕ) (cell : ℕ → Call02.Step ℝ) (σ : ℝ) :
    (∑ j ∈ s, Call02.dx (cell j) σ ^ 2) ≤
      2*σ^2 * (∑ j ∈ s, (cell j).dw^2) + 2 * (∑ j ∈ s, (cell j).forceIntegral^2) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  unfold Call02.dx
  nlinarith only [sq_nonneg (σ*(cell j).dw + (cell j).forceIntegral)]

/-- The stopped deterministic residual uses only force energy, driving
energy and the maximum one-cell physical displacement. -/
theorem grid_remainder_bound (s : Finset ℕ) (cell : ℕ → Call02.Step ℝ) (x : ℕ → ℝ)
    (u σ M D : ℝ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hx : ∀ j ∈ s, |x j| ≤ M) (hd : ∀ j ∈ s, |Call02.dx (cell j) σ| ≤ D) :
    ‖∑ j ∈ s, gridRemainderRow u σ (x j) (cell j)‖ ≤
      6*|u| *M^2 * ((∑ j ∈ s, (cell j).forceIntegral^2) +
        2*|σ| *Real.sqrt (∑ j ∈ s, (cell j).dw^2) *
          Real.sqrt (∑ j ∈ s, (cell j).forceIntegral^2)) +
      (4*|u| *M*D + |u| *D^2) *
        (2*σ^2 * (∑ j ∈ s, (cell j).dw^2) + 2 * (∑ j ∈ s, (cell j).forceIntegral^2)) := by
  let W (j : ℕ) := (cell j).dw
  let A (j : ℕ) := (cell j).forceIntegral
  let d (j : ℕ) := Call02.dx (cell j) σ
  have hcs : (∑ j ∈ s, |W j| * |A j|) ≤
      Real.sqrt (∑ j ∈ s, W j ^ 2) * Real.sqrt (∑ j ∈ s, A j ^ 2) := by
    simpa only [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt s (fun j ↦ |W j|) (fun j ↦ |A j|)
  have hrow (j : ℕ) (hj : j ∈ s) :
      ‖gridRemainderRow u σ (x j) (cell j)‖ ≤
        6*|u| *M^2 * (A j^2 + 2*|σ| *(|W j| *|A j|)) +
        (4*|u| *M*D + |u| *D^2) * d j^2 := by
    have hx2 : |x j| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hx j hj) _
    have hd1 := hd j hj
    have hd2 : |d j| ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd1 _
    have hforce : |A j^2 - 2*(σ*W j)*A j| ≤ A j^2 + 2*|σ| *(|W j| *|A j|) := by
      calc
        _ ≤ |A j^2| + |2*(σ*W j)*A j| := abs_sub _ _
        _ = _ := by
          rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          ring
    have hcubic :
        4 * |u| * |x j| * |d j| ^ 3 ≤ 4 * |u| * M * D * d j ^ 2 := by
      rw [show |d j| ^ 3 = |d j| * d j ^ 2 by rw [pow_succ', sq_abs], ← mul_assoc]
      gcongr
      exact hx j hj
    have hquartic : |u| * |d j| ^ 4 ≤ |u| * D ^ 2 * d j ^ 2 := by
      rw [show |d j| ^ 4 = |d j|^2 * d j ^ 2 by rw [← sq_abs (d j), ← pow_add]]
      rw [← mul_assoc]
      gcongr
    have hquad : 6*|u| * |x j|^2 * |A j^2 - 2*(σ*W j)*A j| ≤
        6*|u| *M^2 * (A j^2 + 2*|σ| *(|W j| *|A j|)) := by gcongr
    change |6*u*x j^2 * (A j^2 - 2*(σ*W j)*A j) + 4*u*x j*d j^3 + u*d j^4| ≤ _
    apply (abs_add_le _ _).trans
    have hh := abs_add_le
      (6*u*x j^2 * (A j^2 - 2*(σ*W j)*A j)) (4*u*x j*d j^3)
    simp only [abs_mul, abs_pow, Nat.abs_ofNat] at hh ⊢
    linarith only [hh, hquad, hcubic, hquartic]
  calc
    _ ≤ ∑ j ∈ s, ‖gridRemainderRow u σ (x j) (cell j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ s, (6*|u| *M^2 * (A j^2 + 2*|σ| *(|W j| *|A j|)) +
        (4*|u| *M*D + |u| *D^2) * d j^2) := Finset.sum_le_sum hrow
    _ = 6*|u| *M^2 * ((∑ j ∈ s, A j^2) + 2*|σ| *(∑ j ∈ s, |W j| *|A j|)) +
        (4*|u| *M*D + |u| *D^2) * (∑ j ∈ s, d j^2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := by
      have he := grid_displacement_energy_bound s cell σ
      change (∑ j ∈ s, d j^2) ≤ 2*σ^2 * (∑ j ∈ s, W j^2) + 2*(∑ j ∈ s, A j^2) at he
      have hs := mul_le_mul_of_nonneg_left hcs (show 0 ≤ 2*|σ| by positivity)
      have hf := mul_le_mul_of_nonneg_left (add_le_add (le_refl (∑ j ∈ s, A j^2)) hs)
        (show 0 ≤ 6*|u| *M^2 by positivity)
      have hr := mul_le_mul_of_nonneg_left he (show 0 ≤ 4*|u| *M*D + |u| *D^2 by positivity)
      simpa only [mul_assoc] using add_le_add hf hr

end
end C173
