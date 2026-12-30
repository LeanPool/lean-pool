/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UniformSpace.Real

/-!
# Krawczyk

(section `Kraw` of the figure-eight soundness proof)
-/

@[expose] public section


open Set Metric

namespace Fig8C

/-- Krawczyk / Newton–Kantorovich in sup norm, via Banach's fixed point theorem. -/
theorem kraw_real {F : (Fin 4 → ℝ) → Fin 4 → ℝ} {zc : Fin 4 → ℝ} {r q : ℝ} (hr : 0 ≤ r)
    (hq0 : 0 ≤ q) (hq : q < 1) (C D : Fin 4 → Fin 4 → ℝ)
    (hDC : ∀ i j, ∑ k, D i k * C k j = if i = j then 1 else 0)
    (Rb : Fin 4 → Fin 4 → ℝ) (Mset : Fin 4 → Fin 4 → Set ℝ)
    (hM : ∀ z ∈ closedBall zc r, ∀ z' ∈ closedBall zc r, ∃ m : Fin 4 → Fin 4 → ℝ,
      (∀ k j, m k j ∈ Mset k j) ∧ ∀ k, F z k - F z' k = ∑ j, m k j * (z j - z' j))
    (hR : ∀ m : Fin 4 → Fin 4 → ℝ, (∀ k j, m k j ∈ Mset k j) →
      ∀ i j, |(if i = j then (1 : ℝ) else 0) - ∑ k, C i k * m k j| ≤ Rb i j)
    (hRq : ∀ i, ∑ j, Rb i j ≤ q)
    (cf : Fin 4 → ℝ) (hcf : ∀ i, |∑ k, C i k * F zc k| ≤ cf i)
    (hself : ∀ i, cf i + q * r ≤ r) :
    ∃ z ∈ closedBall zc r, F z = 0 := by
  set Φ : (Fin 4 → ℝ) → Fin 4 → ℝ := fun z i => z i - ∑ k, C i k * F z k
  set B := closedBall zc r
  have key : ∀ z ∈ B, ∀ z' ∈ B, ∀ i, |Φ z i - Φ z' i| ≤ q * dist z z' := by
    intro z hz z' hz' i
    obtain ⟨m, hm, he⟩ := hM z hz z' hz'
    have e : Φ z i - Φ z' i = ∑ j, ((if i = j then (1 : ℝ) else 0) - ∑ k,
        C i k * m k j) * (z j - z' j) := by
      simp only [Φ]
      have h1 : z i - z' i = ∑ j, (if i = j then (1 : ℝ) else 0) * (z j - z' j) := by
        simp [Finset.sum_ite_eq]
      have h2 : ∑ k, C i k * F z k - ∑ k, C i k * F z' k =
          ∑ j, (∑ k, C i k * m k j) * (z j - z' j) := by
        rw [← Finset.sum_sub_distrib]
        simp_rw [← mul_sub, he, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      calc z i - ∑ k, C i k * F z k - (z' i - ∑ k, C i k * F z' k)
          = (z i - z' i) - (∑ k, C i k * F z k - ∑ k, C i k * F z' k) := by ring
        _ = _ := by rw [h1, h2, ← Finset.sum_sub_distrib]; simp_rw [sub_mul]
    rw [e]
    have hb : ∀ j, |z j - z' j| ≤ dist z z' := fun j => by
      rw [← Real.dist_eq]; exact dist_le_pi_dist z z' j
    calc |∑ j, ((if i = j then (1 : ℝ) else 0) - ∑ k, C i k * m k j) * (z j - z' j)|
        ≤ ∑ j, |((if i = j then (1 : ℝ) else 0) - ∑ k, C i k * m k j) * (z j - z' j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, Rb i j * dist z z' := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hR m hm i j) (hb j) (abs_nonneg _) ((abs_nonneg _).trans (hR m hm i j))
      _ = (∑ j, Rb i j) * dist z z' := by rw [Finset.sum_mul]
      _ ≤ q * dist z z' := mul_le_mul_of_nonneg_right (hRq i) dist_nonneg
  have hzc : zc ∈ B := mem_closedBall_self hr
  have hmaps : MapsTo Φ B B := by
    intro z hz
    rw [mem_closedBall, dist_pi_le_iff hr]
    intro i
    rw [Real.dist_eq]
    have h1 := key z hz zc hzc i
    have h2 : Φ zc i - zc i = -∑ k, C i k * F zc k := by simp [Φ]
    have hd : dist z zc ≤ r := hz
    calc |Φ z i - zc i| = |(Φ z i - Φ zc i) + (Φ zc i - zc i)| := by ring_nf
      _ ≤ |Φ z i - Φ zc i| + |Φ zc i - zc i| := abs_add_le _ _
      _ ≤ q * r + cf i := by
          rw [h2, abs_neg]
          exact add_le_add (h1.trans (mul_le_mul_of_nonneg_left hd hq0)) (hcf i)
      _ ≤ r := by linarith [hself i]
  have hlip : ∀ x y : B, dist (hmaps.restrict Φ B B x) (hmaps.restrict Φ B B y) ≤ q * dist x y := by
    intro x y
    rw [Subtype.dist_eq, Subtype.dist_eq]
    simp only [MapsTo.val_restrict_apply]
    exact (dist_pi_le_iff (mul_nonneg hq0 dist_nonneg)).mpr fun i => by
      rw [Real.dist_eq]; exact key x x.property y y.property i
  have hcon : ContractingWith ⟨q, hq0⟩ (hmaps.restrict Φ B B) :=
    ⟨by exact_mod_cast hq, LipschitzWith.of_dist_le_mul fun x y => hlip x y⟩
  obtain ⟨y, hy, hfix, -⟩ := ContractingWith.exists_fixedPoint' (isClosed_closedBall.isComplete)
    hmaps hcon hzc (edist_ne_top _ _)
  refine ⟨y, hy, ?_⟩
  have hc : ∀ i, ∑ k, C i k * F y k = 0 := by
    intro i
    have := congrFun hfix i
    simp only [Φ] at this
    linarith
  funext k
  have : F y k = ∑ i, D k i * ∑ j, C i j * F y j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, hDC]
    simp
  rw [this]; simp [hc]

end Fig8C
