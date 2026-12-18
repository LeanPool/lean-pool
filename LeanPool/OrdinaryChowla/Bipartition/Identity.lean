/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Bipartition.Integer

/-! # Group calculation for the horizontal normalization -/

@[expose] public section
noncomputable section

namespace Chowla.Lift.Poly
open PrimeTwist.Spectrum

variable {ι : Type*} [Fintype ι]

theorem sub_left (B : Bracket ι) (a b c : ι → ℝ) :
    B.apply (a - b) c = B.apply a c - B.apply b c := by
  simp only [Bracket.apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_mul]

theorem sub_right (B : Bracket ι) (a b c : ι → ℝ) :
    B.apply a (b - c) = B.apply a b - B.apply a c := by
  simp only [Bracket.apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- The right factor changes by Rx and Ry. The left factor only
undergoes the homogeneous dilation (u,g) ↦ (au,a²g). -/
theorem normalized_central (B : Bracket ι) (a : ℝ)
    {x y u c Rx Ry : ι → ℝ} {z w D g : ℝ}
    (h : x = u + y + c)
    (hz : z - w = D + g + B.apply u y + B.apply (u + y) c) :
    (a ^ 2 * z - B.apply (a • x) Rx) - (a ^ 2 * w - B.apply (a • y) Ry) =
      (a ^ 2 * D + B.apply Ry (a • c) - B.apply Ry Rx - B.apply (a • c) Rx) +
      a ^ 2 * g + B.apply (a • u) (a • y - Ry) +
      B.apply (a • u + (a • y - Ry)) (a • c + Ry - Rx) := by
  rw [h]
  simp only [sub_right, sub_left, Bracket.add_right, Bracket.add_left, Bracket.smul_left,
    Bracket.smul_right, Bracket.self] at hz ⊢
  linear_combination a ^ 2 * hz

open Polynomial

variable {B : Bracket ι} {d b₀ b p q : ℕ} {vx vy : ℕ → ι → ℝ} {zx zy : ℕ → ℝ}
    {c : ℕ → ι → ℤ} {D : ℕ → ℤ} {K m r : ℝ}

theorem RawEdge.normalize (e : RawEdge B d b₀ vx vy zx zy p q c D K m r)
    (hb₀ : 0 < b₀) (hb : 0 < b) (hd : b₀ ∣ b) (_hK : 0 ≤ K)
    (Rx Ry : ℕ → ι → ℤ) (C : ι → ℤ)
    (hc : ∀ t : ℝ, (b : ℝ) • rightVector d b₀ c t + rightVector d 1 Ry (p * t) -
      rightVector d 1 Rx (q * t) = fun i => (C i : ℝ)) :
    ∃ D', Nonempty (PolynomialEdge B (2 * d)
      (normalVector d b vx Rx) (normalVector d b vy Ry)
      (normalCenter B d b vx zx Rx) (normalCenter B d b vy zy Ry)
      p q C D' ((b : ℝ) ^ 2 * K) m r) := by
  refine ⟨clearedCenter B d b b₀ p q c D Rx Ry,
    ⟨fun i => Polynomial.C (b : ℝ) * e.e i, Polynomial.C ((b : ℝ) ^ 2) * e.g,
      ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    exact (natDegree_C_mul_le _ _).trans ((e.edeg i).trans (by omega))
  · exact (natDegree_C_mul_le _ _).trans (e.gdeg.trans (by omega))
  · intro t ht i
    rw [eval_mul, eval_C, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (le_self_pow₀ (by exact_mod_cast hb : (1 : ℝ) ≤ b)
      (by decide : 2 ≠ 0)) (e.esmall t ht i) (abs_nonneg _) (sq_nonneg _)
  · intro t ht
    rw [eval_mul, eval_C, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (e.gsmall t ht) (sq_nonneg _)
  · intro t
    rw [normalVector_eval, normalVector_eval, e.horizontal, ← hc t]
    simp only [eval_mul, eval_C, smul_add]
    have hs : (fun i => (b : ℝ) * (e.e i).eval t) =
        (b : ℝ) • (fun i => (e.e i).eval t) := rfl
    rw [hs]
    abel
  · intro t
    rw [normalCenter_eval, normalCenter_eval, normalVector_eval, ← hc t,
      clearedCenter_eval hb₀ hd]
    simp only [eval_mul, eval_C]
    exact normalized_central B (b : ℝ) (e.horizontal t) (e.central t)

end Chowla.Lift.Poly
