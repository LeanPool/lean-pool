/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.RealNormality
public import LeanPool.FiniteStateNormality.Agafonov.StreamBlockCounts
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Window Averages
-/

@[expose] public section

namespace Agafonov
open Filter Topology
open scoped BigOperators

/-- Reindexing sliding-window observations by the finite word observed. -/
theorem windowSum_eq_blockCounts {b : ℕ} (x : ℕ → Fin b) (k n : ℕ)
    (F : List (Fin b) → ℝ) :
    (∑ i ∈ Finset.range n, F (prefixList (fun j => x (i + j)) k)) =
      ∑ w : Fin k → Fin b, (blockCount x (List.ofFn w) n : ℝ) * F (List.ofFn w) := by
  classical
  induction n generalizing x with
  | zero => simp [blockCount]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have htail : (∑ i ∈ Finset.range n, F (prefixList (fun j => x (i + 1 + j)) k)) =
        ∑ w : Fin k → Fin b, (blockCount (fun i => x (i + 1)) (List.ofFn w) n : ℝ) *
          F (List.ofFn w) := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (fun i => x (i + 1))
    rw [htail]
    simp_rw [blockCount_succ_head, List.length_ofFn, Nat.cast_add, add_mul]
    rw [Finset.sum_add_distrib]
    have hhead :
        (∑ w : Fin k → Fin b,
          ((if prefixList x k == List.ofFn w then 1 else 0 : ℕ) : ℝ) *
            F (List.ofFn w)) = F (prefixList x k) := by
      simp [prefixList]
    rw [hhead]
    simp [add_comm]

/-- Uniform block frequencies determine every fixed-length finite-word average. -/
theorem IsNormal.windowAverage_tendsto {b : ℕ} (hb : 0 < b) {x : ℕ → Fin b}
    (hx : IsNormal x) (k : ℕ) (F : List (Fin b) → ℝ) :
    Tendsto
      (fun n : ℕ => (∑ i ∈ Finset.range n, F (prefixList (fun j => x (i + j)) k)) / n)
      atTop (𝓝 (((b : ℝ) ^ k)⁻¹ * ∑ w : Fin k → Fin b, F (List.ofFn w))) := by
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin k → Fin b))
    (fun w _ => Filter.Tendsto.mul_const (F (List.ofFn w))
      (hx.blockFrequency_tendsto hb (List.ofFn w)))
  simp only [List.length_ofFn, ← Finset.mul_sum] at h
  convert h using 1
  funext n
  rw [windowSum_eq_blockCounts]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  ring

end Agafonov
