/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.WEmissions

/-! Arbitrary real noisy A-emission weights: finite disintegration over the
revealed words upgrades integer fiber counting to the joint density identity. -/

@[expose] public section
noncomputable section
namespace A62U12
theorem pull_fiber_weights {X C : Type*} [Fintype X] [Fintype C] [DecidableEq C]
    (v : X → C) (g : C → ℝ) (P : X → ℝ) :
    ∑ z, g (v z)*P z = ∑ b, g b*(∑ z, (if v z=b then (1:ℝ) else 0)*P z) := by
  simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro z _
  simp [ite_mul,mul_ite]

theorem noisy_word_emissions {k : ℕ} (S A : Finset ℤ) (hA : A.card < 2 * k)
    (D : Finset (ℤ × Fin k))
    (hd : ∀ r ∈ S, ∀ j : Fin k, (leftSite r j,j) ∈ D ∧ (rightSite r j,j) ∈ D)
    {C : Type*} [Finite C] (v : (D → Bool) → C) (g : C → ℝ)
    (hv : ∀ z z', (∀ q : D, q.val.1 ∈ A → z q = z' q) → v z = v z')
    (f : Bool → ℝ → ℝ) (pool : ∀ t, (∑ e, f e t) = 2*Real.exp (-t))
    (t : S → ℝ) :
    (∑ z, g (v z) * ∏ i : S, f (rowBit D z i) (t i)) =
    (∑ z, g (v z)) * ∏ i : S, Real.exp (-(t i)) := by
  classical
  let := Fintype.ofFinite C
  have h (c : C) := stencil_exp_emissions S A hA D hd (fun z => if v z=c then (1:ℤ) else 0)
    (fun z z' hz => by rw [hv z z' hz]) f pool t
  simp only [Int.cast_ite,Int.cast_one,Int.cast_zero] at h
  rw [pull_fiber_weights v g,Finset.sum_mul]
  simp_rw [h]
  have hz := pull_fiber_weights v g (fun _ => 1)
  simp only [mul_one] at hz
  rw [← Finset.sum_mul, hz,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro c _; ring
end A62U12
