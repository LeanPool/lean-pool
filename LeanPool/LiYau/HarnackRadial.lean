/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.PoincareA

/-! # Harnack chains staying inside a fixed ball -/

@[expose] public section

open Set Metric
namespace LiYau
noncomputable section

variable {X : Type*} [MetricSpace X] [GeodesicSpace X] {z x y : X}
  {a b s t r ρ C : ℝ} {n : ℕ} {v : ℝ → X → ℝ}

theorem harnack_radial (hc : 0 ≤ C) (hρ : 0 < ρ)
    (step : ∀ u w : ℝ, a ≤ u → w ≤ b → ρ^2 ≤ w-u → w-u ≤ 3*ρ^2 →
      ∀ o ∈ ball z r, ∀ p ∈ ball z r, dist p o ≤ ρ → v u o ≤ C*v w p)
    (hs : a ≤ s) (ht : t ≤ b) (l : n*ρ^2 ≤ t-s) (u : t-s ≤ n*(3*ρ^2))
    (i : x ∈ ball z r) (j : dist x z ≤ n*ρ) :
    v s x ≤ C^n * v t z ∧ v s z ≤ C^n * v t x := by
  induction n generalizing s t x with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at l u j
    have e : s = t := by linarith
    have d := dist_eq_zero.mp (j.antisymm dist_nonneg)
    simp [e,d]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at l u j
    let d := min (3*ρ^2) (t-s-n*ρ^2)
    have d₀ : ρ^2 ≤ d := le_min (by nlinarith) (by linarith)
    have d₁ : d ≤ 3*ρ^2 := min_le_left _ _
    have d₂ : n*ρ^2 ≤ t-s-d := by linarith [show d ≤ t-s-n*ρ^2 from min_le_right _ _]
    have d₃ : t-s-d ≤ n*(3*ρ^2) := by
      have nonnegative : 0 ≤ n * ρ^2 := by positivity
      have p : t - s - n * (3 * ρ^2) ≤ d := le_min (by linarith) (by nlinarith)
      linarith
    obtain ⟨w,e,g⟩ := geo_step x z ρ hρ.le
    have i' : w ∈ ball z r := mem_ball.mpr (g.trans_lt (max_lt
      (by linarith [mem_ball.mp i]) (by linarith [mem_ball.mp i,dist_nonneg (x:=x) (y:=z)])))
    have j' : dist w z ≤ n*ρ := g.trans (max_le (by linarith) (by positivity))
    have L := (ih (s:=s+d) (t:=t) (by nlinarith) ht (by linarith) (by linarith) i' j').1
    have U := (ih (s:=s) (t:=t-d) hs (by nlinarith) (by linarith) (by linarith) i' j').2
    constructor
    · rw [pow_succ',mul_assoc]
      exact (step s (s+d) hs (by linarith [show 0 ≤ n*ρ^2 by positivity])
        (by linarith) (by linarith) x i w i' (by rwa [dist_comm])).trans
        (mul_le_mul_of_nonneg_left L hc)
    rw [pow_succ,mul_assoc]
    exact U.trans (mul_le_mul_of_nonneg_left
      (step (t-d) t (by linarith [show 0 ≤ n*ρ^2 by positivity]) ht (by linarith)
        (by linarith) w i' x i e) (pow_nonneg hc _))

theorem harnack_chain (hc : 0 ≤ C) (hρ : 0 < ρ)
    (step : ∀ u w : ℝ, a ≤ u → w ≤ b → ρ^2 ≤ w-u → w-u ≤ 3*ρ^2 →
      ∀ o ∈ ball z r, ∀ p ∈ ball z r, dist p o ≤ ρ → v u o ≤ C*v w p)
    (i : x ∈ ball z r) (j : y ∈ ball z r) (d : r ≤ n*ρ)
    (l : 2*n*ρ^2 ≤ b-a) (u : b-a ≤ 2*n*(3*ρ^2)) :
    v a x ≤ C^n * C^n * v b y := by
  rw [mul_assoc]
  have L := (harnack_radial hc hρ step (s:=a) (t:=(a+b)/2) le_rfl
    (by nlinarith [show 0 ≤ 2*n*ρ^2 by positivity]) (by linarith) (by linarith)
    i ((mem_ball.mp i).le.trans d)).1
  have U := (harnack_radial hc hρ step (s:=(a+b)/2) (t:=b)
    (by nlinarith [show 0 ≤ 2*n*ρ^2 by positivity]) le_rfl (by linarith) (by linarith)
    j ((mem_ball.mp j).le.trans d)).2
  exact L.trans (mul_le_mul_of_nonneg_left U (pow_nonneg hc _))

end
end LiYau
