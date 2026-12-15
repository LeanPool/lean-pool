/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Inputs.L1Norm
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card

/-! Chart inversion, unit steps, and coordinate bounds for chart boxes and physical distances. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

theorem corVertex_ext {x y : Vertex 1} (h₁ : x.1 = y.1) (h₂ : x.2 0 = y.2 0) : x = y := by
  refine Prod.ext h₁ (funext fun j => ?_)
  rw [Subsingleton.elim j 0]
  exact h₂

@[simp] theorem corVtx_fst (k l j : ℤ) : (corVtx k l j).1 = l - k * j := rfl

@[simp] theorem corVtx_height (k l j : ℤ) : (corVtx k l j).2 0 = j := rfl

@[simp] theorem corColumn_corVtx (k l j : ℤ) : corColumn k (corVtx k l j) = l := by
  change l - k * j + k * j = l
  exact sub_add_cancel _ _

@[simp] theorem corVtx_corColumn (k : ℤ) (x : Vertex 1) :
    corVtx k (corColumn k x) (x.2 0) = x := by
  apply corVertex_ext
  · exact add_sub_cancel_right _ _
  · rfl

theorem corColumn_sub (k : ℤ) (x y : Vertex 1) :
    corColumn k (x - y) = corColumn k x - corColumn k y := by
  simp only [corColumn, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
  ring

theorem corRadius_pos (k : ℤ) {z : Vertex 1} (hz : z ≠ 0) : 0 < corRadius k z := by
  by_contra! h
  have hc := (le_max_left (corColumn k z).natAbs (z.2 0).natAbs).trans h
  have hj := (le_max_right (corColumn k z).natAbs (z.2 0).natAbs).trans h
  have hj' : z.2 0 = 0 := by omega
  have hc' : corColumn k z = 0 := by omega
  have hf : z.1 = 0 := by simpa only [corColumn, hj', mul_zero, add_zero] using hc'
  exact hz (corVertex_ext hf hj')

theorem cor_adj_iff {u v : Vertex 1} :
    (latticeGraph 1).Adj u v ↔
      (|v.1 - u.1| = 1 ∧ v.2 0 = u.2 0) ∨
      (v.1 = u.1 ∧ |v.2 0 - u.2 0| = 1) := by
  rw [latticeGraph_adj_iff_sub]
  constructor
  · rintro (h | h | ⟨j, h | h⟩)
    · left
      have hf := congrArg Prod.fst h
      have hj := congrArg (fun z : Vertex 1 => z.2 0) h
      change v.1 - u.1 = 1 at hf
      change v.2 0 - u.2 0 = 0 at hj
      exact ⟨by rw [hf, abs_one], by omega⟩
    · left
      have hf := congrArg Prod.fst h
      have hj := congrArg (fun z : Vertex 1 => z.2 0) h
      change v.1 - u.1 = -1 at hf
      change v.2 0 - u.2 0 = 0 at hj
      exact ⟨by rw [hf, abs_neg, abs_one], by omega⟩
    · right
      rw [Subsingleton.elim j 0] at h
      have hf := congrArg Prod.fst h
      have hj := congrArg (fun z : Vertex 1 => z.2 0) h
      change v.1 - u.1 = 0 at hf
      change v.2 0 - u.2 0 = (Pi.single (0 : Fin 1) (1 : ℤ) : Fin 1 → ℤ) 0 at hj
      rw [Pi.single_eq_same] at hj
      exact ⟨by omega, by rw [hj, abs_one]⟩
    · right
      rw [Subsingleton.elim j 0] at h
      have hf := congrArg Prod.fst h
      have hj := congrArg (fun z : Vertex 1 => z.2 0) h
      change v.1 - u.1 = 0 at hf
      change v.2 0 - u.2 0 = -((Pi.single (0 : Fin 1) (1 : ℤ) : Fin 1 → ℤ) 0) at hj
      rw [Pi.single_eq_same] at hj
      exact ⟨by omega, by rw [hj, abs_neg, abs_one]⟩
  · rintro (⟨hf, hj⟩ | ⟨hf, hj⟩)
    · rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hf with h | h
      · exact Or.inl (corVertex_ext h (show v.2 0 - u.2 0 = 0 by omega))
      · exact Or.inr (Or.inl (corVertex_ext h (show v.2 0 - u.2 0 = 0 by omega)))
    · rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hj with h | h
      · refine Or.inr (Or.inr ⟨0, Or.inl (corVertex_ext (sub_eq_zero.mpr hf) ?_)⟩)
        simpa only [Prod.snd_sub, Pi.sub_apply, Pi.single_eq_same] using h
      · refine Or.inr (Or.inr ⟨0, Or.inr (corVertex_ext (sub_eq_zero.mpr hf) ?_)⟩)
        simpa only [Prod.snd_sub, Pi.sub_apply, Prod.snd_neg, Pi.neg_apply, Pi.single_eq_same]
          using h

theorem corRadius_eq_one_of_adj {k : ℤ} (hk : |k| ≤ 1) {u v : Vertex 1}
    (h : (latticeGraph 1).Adj u v) : corRadius k (v - u) = 1 := by
  simp only [corRadius, corColumn, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
  rcases cor_adj_iff.mp h with ⟨hf, hj⟩ | ⟨hf, hj⟩
  · have hh : v.2 0 - u.2 0 = 0 := sub_eq_zero.mpr hj
    rw [hh, mul_zero, add_zero, Int.natAbs_zero, max_zero]
    rw [← Int.natCast_natAbs] at hf
    omega
  · have hh : (v.2 0 - u.2 0).natAbs = 1 := by
      rw [← Int.natCast_natAbs] at hj
      omega
    rw [hf, sub_self, zero_add, Int.natAbs_mul, hh, mul_one, max_eq_right]
    rw [← Int.natCast_natAbs] at hk
    omega

theorem mem_corBox_iff (k : ℤ) (x y : Vertex 1) (r : ℕ) :
    y ∈ corBox k x r ↔
      corColumn k x - r ≤ corColumn k y ∧ corColumn k y ≤ corColumn k x + r ∧
      x.2 0 - r ≤ y.2 0 ∧ y.2 0 ≤ x.2 0 + r := by
  simp only [corBox, mem_ofPred_eq, corRadius, max_le_iff, corColumn_sub, Prod.snd_sub,
    Pi.sub_apply]
  omega

theorem corBox_finite (k : ℤ) (x : Vertex 1) (r : ℕ) : (corBox k x r).Finite := by
  let f (y : Vertex 1) := (corColumn k y, y.2 0)
  have hinj : Function.Injective f := by
    intro u v huv
    rw [← corVtx_corColumn k u, ← corVtx_corColumn k v]
    exact congrArg (fun z : ℤ × ℤ => corVtx k z.1 z.2) huv
  refine ((finite_Icc (corColumn k x - (r : ℤ)) (corColumn k x + r)).prod
    (finite_Icc (x.2 0 - (r : ℤ)) (x.2 0 + r))).preimage hinj.injOn |>.subset ?_
  intro y hy
  obtain ⟨hl, hu, hj, hj'⟩ := (mem_corBox_iff k x y r).mp hy
  exact ⟨⟨hl, hu⟩, ⟨hj, hj'⟩⟩

theorem corBox_ncard_le (k : ℤ) (x : Vertex 1) (r : ℕ) :
    (corBox k x r).ncard ≤ (2 * r + 1)^2 := by
  let f (y : Vertex 1) := (corColumn k y, y.2 0)
  have hinj : Function.Injective f := by
    intro u v huv
    rw [← corVtx_corColumn k u, ← corVtx_corColumn k v]
    exact congrArg (fun z : ℤ × ℤ => corVtx k z.1 z.2) huv
  let S := (Finset.Icc (corColumn k x - (r : ℤ)) (corColumn k x + r)).product
    (Finset.Icc (x.2 0 - (r : ℤ)) (x.2 0 + r))
  have hcard : S.card = (2 * r + 1)^2 := by
    dsimp only [S]
    rw [Finset.product_eq_sprod, Finset.card_product, Int.card_Icc, Int.card_Icc, sq]
    congr 1 <;> omega
  rw [← hcard, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn f (fun y hy => ?_) hinj.injOn S.finite_toSet
  obtain ⟨hl, hu, hj, hj'⟩ := (mem_corBox_iff k x y r).mp hy
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hl, hu⟩, Finset.mem_Icc.mpr ⟨hj, hj'⟩⟩

theorem cor_l1Norm_le {k : ℤ} (hk : |k| ≤ 1) (x : Vertex 1) :
    l1Norm x ≤ 3 * corRadius k x := by
  have h₁ : |corColumn k x| ≤ (corRadius k x : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast le_max_left (corColumn k x).natAbs (x.2 0).natAbs
  have h₂ : |x.2 0| ≤ (corRadius k x : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast le_max_right (corColumn k x).natAbs (x.2 0).natAbs
  have hf : |x.1| ≤ |corColumn k x| + |x.2 0| := by
    calc
      |x.1| = |corColumn k x - k * x.2 0| := by rw [corColumn, add_sub_cancel_right]
      _ ≤ |corColumn k x| + |k * x.2 0| := abs_sub _ _
      _ ≤ |corColumn k x| + |x.2 0| := by
        rw [abs_mul]
        exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) hk) _
  have hn : (l1Norm x : ℤ) = |x.1| + |x.2 0| := by
    simp only [l1Norm, Nat.cast_add, Int.natCast_natAbs, Fin.sum_univ_one]
  exact_mod_cast (show (l1Norm x : ℤ) ≤ 3 * corRadius k x by omega)

theorem corPointRadius_point (k : ℤ) (x : Vertex 1) :
    corPointRadius k (point x) = corRadius k x := by
  change max |(x.1 : ℝ) + (k : ℝ) * (x.2 0 : ℝ)| |(x.2 0 : ℝ)| = _
  have hcast (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [corRadius, Nat.cast_max, hcast, hcast, corColumn, Int.cast_add, Int.cast_mul]

end FPPLattice
