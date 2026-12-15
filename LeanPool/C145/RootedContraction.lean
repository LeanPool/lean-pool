/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C145.C145PhysicalTraceResidue
public import LeanPool.C145.C145SignedGroundPulseCalibration

/-! Contraction identities for a normalized signed coordinate port. -/

@[expose] public section
noncomputable section

namespace C145.RootedSix

open C145PhysicalFrame
open scoped BigOperators

variable {n : ℕ}

theorem modalOverlap_of_root
    (Q : Fin (n + 1) → Fin (n + 1) → ℝ) (b : Fin (n + 1) → ℝ)
    (σ : ℝ) (r : Fin (n + 1)) (hb : ∀ v, b v = if v = r then σ else 0)
    (i : Fin (n + 1)) :
    C145.Pulse.modalOverlap Q b i = σ * Q r i := by
  classical
  unfold C145.Pulse.modalOverlap
  simp only [hb, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem weighted_sum_at_root (Q : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hQ : ColumnOrthonormal Q) (a : Fin (n + 1) → ℝ)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (r : Fin (n + 1))
    (ha : ∀ k, a k = σ * Q r k) (i j : Fin (n + 1)) :
    (∑ k, T Q a i j k) = σ * (a i * a j)^2 := by
  have hRow := columnOrthonormal_rowComplete Q hQ
  have hContraction : (∑ k, a k * C Q i j k) = σ * (Q r i * Q r j) := by
    calc
      (∑ k, a k * C Q i j k) =
          ∑ k, ∑ v, σ * (Q v i * Q v j) * (Q v k * Q r k) := by
        simp only [ha, C, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro v _
        ring
      _ = ∑ v, σ * (Q v i * Q v j) * (if v = r then 1 else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v _
        rw [← Finset.mul_sum, hRow v r]
      _ = _ := by simp [mul_ite]
  simp only [T, mul_assoc (a i * a j), ← Finset.mul_sum, hContraction]
  rw [ha i, ha j]
  rcases hσ with hσ | hσ <;> rw [hσ] <;> ring

theorem residue_root_contraction
    (Q0 Q1 : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hQ0 : ColumnOrthonormal Q0) (hQ1 : ColumnOrthonormal Q1)
    (a : Fin (n + 1) → ℝ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (r0 r1 : Fin (n + 1))
    (ha0 : ∀ k, a k = σ * Q0 r0 k) (ha1 : ∀ k, a k = σ * Q1 r1 k)
    (E : C145.H2.Tensor n)
    (hDiff : T Q1 a - T Q0 a = C145.H2.groundZero E)
    (i j : Fin n) : ∑ k, E i j k = 0 := by
  have hSum :
      (∑ k, C145.H2.groundZero E i.succ j.succ k) = 0 := by
    rw [← hDiff]
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    rw [weighted_sum_at_root Q1 hQ1 a σ hσ r1 ha1,
      weighted_sum_at_root Q0 hQ0 a σ hσ r0 ha0, sub_self]
  simpa only [Fin.sum_univ_succ, C145.H2.groundZero_ground_output,
    C145.H2.groundZero_succ, zero_add] using hSum

end C145.RootedSix

end
