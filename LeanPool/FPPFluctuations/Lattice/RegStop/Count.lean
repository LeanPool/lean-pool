/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegStop.Partition
import LeanPool.FPPFluctuations.Lattice.RegLocal.Geometry
import Mathlib.Algebra.BigOperators.Fin

/-! # Counting the pieces of the ordered stopping partition

The good transverse and backward exits pay for the loss on other pieces.
Only the terminal piece can fail the stopping tests (regularity.tex, lines
300–305).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

variable {μ : PtNorm 1} {t b D W A : ℝ} {ω : Config 1} {m : ℕ}
  {x y : Vertex 1} {p : (latticeGraph 1).Walk x y}

/-- Bad pieces either hit the negative cost threshold or make a cheap side exit. -/
@[expose] def regStopBad (T : RegStopPartition μ t b ω m D W A p) (l : Fin T.size) : Prop :=
  regStopCost μ t b ω (T.piece l) ≤ -A ∨
    (regStopSide t W D m (T.site l.castSucc) (T.site l.succ) ∧
      regStopCost μ t b ω (T.piece l) < 10 * A)

/-- A side exit whose cost pays the higher threshold. -/
@[expose] def regStopGood (T : RegStopPartition μ t b ω m D W A p) (l : Fin T.size) : Prop :=
  regStopSide t W D m (T.site l.castSucc) (T.site l.succ) ∧
    10 * A ≤ regStopCost μ t b ω (T.piece l)

/-- The set of bad indices in traversal order. -/
@[expose] noncomputable def regStopBadIndices (T : RegStopPartition μ t b ω m D W A p) :
    Finset (Fin T.size) := by
  classical
  exact Finset.univ.filter (regStopBad T)

theorem regStop_mem_badIndices (T : RegStopPartition μ t b ω m D W A p) (l : Fin T.size) :
    l ∈ regStopBadIndices T ↔ regStopBad T l := by
  unfold regStopBadIndices
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem regStop_sum_displacement (f : Vertex 1 → Vertex 1 → ℝ)
    (hf : ∀ a c d, f a d = f a c + f c d) (j : ℕ) (s : Fin (j + 1) → Vertex 1) :
    (∑ l : Fin j, f (s l.castSucc) (s l.succ)) = f (s 0) (s (Fin.last j)) := by
  induction j with
  | zero =>
    rw [Fin.sum_univ_zero]
    have he : Fin.last 0 = 0 := Fin.ext rfl
    rw [he]
    have hadd := hf (s 0) (s 0) (s 0)
    linarith only [hadd]
  | succ j ih =>
    rw [Fin.sum_univ_succ]
    have htail := ih (fun i => s i.succ)
    simp only [← Fin.castSucc_succ, Fin.succ_last] at htail
    rw [htail, Fin.castSucc_zero]
    exact (hf (s 0) (s (0 : Fin (j + 1)).succ) (s (Fin.last (j + 1)))).symm

private theorem regStop_sum_indicator {ι : Type*} [Fintype ι] (P : ι → Prop)
    [DecidablePred P] (r : ℝ) :
    (∑ l, if P l then r else 0) = ((Finset.univ.filter P).card : ℝ) * r := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private theorem regStop_last_card (j : ℕ) :
    (Finset.univ.filter (fun l : Fin j => l.val + 1 = j)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact Fin.ext (by omega)

/-- Longitudinal balance, cost balance, and transverse displacement for the cuts. -/
theorem regStop_partition_bounds (T : RegStopPartition μ t b ω m D W A p)
    (hm : 0 < (m : ℝ)) :
    ∃ g : ℕ,
      (T.size : ℝ) * m ≤ regStopDx x y + (2 * g + 2 * (regStopBadIndices T).card + 2) * m ∧
      10 * A * g - 2 * A * ((T.size : ℝ) - (g : ℝ)) ≤ regStopCost μ t b ω p ∧
      |regTransverse t x y| ≤ (T.size : ℝ) * (D + 1) * W := by
  classical
  let G := Finset.univ.filter (regStopGood T)
  let J := regStopBadIndices T
  have hgood (l : Fin T.size) : regStopSide t W D m (T.site l.castSucc) (T.site l.succ) →
      regStopBad T l ∨ regStopGood T l := by
    intro hs
    by_cases h : regStopCost μ t b ω (T.piece l) < 10 * A
    · exact Or.inl (Or.inr ⟨hs, h⟩)
    · exact Or.inr ⟨hs, le_of_not_gt h⟩
  have hpart (l : Fin T.size) (hl : l.val + 1 < T.size) :
      regStopDx (T.site l.castSucc) (T.site l.succ) = m ∨ regStopBad T l ∨ regStopGood T l := by
    rcases T.exit l hl with h | h | h
    · exact Or.inl h
    · exact Or.inr (hgood l h)
    · exact Or.inr (Or.inl (Or.inl h))
  have hdx : (∑ l : Fin T.size, regStopDx (T.site l.castSucc) (T.site l.succ)) =
      regStopDx x y := by
    rw [regStop_sum_displacement regStopDx regStop_dx_add, T.first, T.last]
  have htr : (∑ l : Fin T.size, regTransverse t (T.site l.castSucc) (T.site l.succ)) =
      regTransverse t x y := by
    rw [regStop_sum_displacement _ (regLocal_transverse_add t), T.first, T.last]
  refine ⟨G.card, ?_, ?_, ?_⟩
  · have hstep (l : Fin T.size) :
        (m : ℝ) ≤ regStopDx (T.site l.castSucc) (T.site l.succ) +
          (if regStopGood T l then 2 * (m : ℝ) else 0) +
          (if regStopBad T l then 2 * (m : ℝ) else 0) +
          (if l.val + 1 = T.size then 2 * (m : ℝ) else 0) := by
      have h := (abs_le.mp (T.longitudinal l)).1
      split_ifs with hg hb hl <;> try linarith only [h, hm]
      have hlt : l.val + 1 < T.size := by have := l.isLt; omega
      rcases hpart l hlt with ht | hbad | hgood
      · rw [ht]; linarith only []
      · contradiction
      · contradiction
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun l _ => hstep l)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hdx,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      regStop_sum_indicator, regStop_sum_indicator, regStop_sum_indicator] at hsum
    change (T.size : ℝ) * m ≤ regStopDx x y +
      (G.card : ℝ) * (2 * m) + (J.card : ℝ) * (2 * m) +
      ((Finset.univ.filter (fun l : Fin T.size => l.val + 1 = T.size)).card : ℝ) * (2 * m) at hsum
    have hlast : ((Finset.univ.filter (fun l : Fin T.size => l.val + 1 = T.size)).card : ℝ) ≤ 1 :=
      by
      exact_mod_cast regStop_last_card T.size
    nlinarith only [hsum, mul_le_mul_of_nonneg_right hlast (by positivity : 0 ≤ 2 * (m : ℝ))]
  · have hstep (l : Fin T.size) : -2 * A + (if regStopGood T l then 12 * A else 0) ≤
        regStopCost μ t b ω (T.piece l) := by
      by_cases hg : regStopGood T l
      · rw [ite_eq_left hg]
        linarith only [hg.2]
      · rw [ite_eq_right hg, add_zero]
        exact T.loss l
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun l _ => hstep l)
    rw [Finset.sum_add_distrib, T.cost_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, regStop_sum_indicator] at hsum
    change (T.size : ℝ) * (-2 * A) + (G.card : ℝ) * (12 * A) ≤ regStopCost μ t b ω p at hsum
    nlinarith only [hsum]
  · rw [← htr]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun l _ => T.transverse l)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      using hsum

/-- A small number of bad pieces forces a lower bound increasing with the number of cuts. -/
theorem regStop_cost_lower_of_few_bad {j g B k : ℕ} {A v : ℝ} (hA : 0 < A) (hk : 0 < k)
    (hj : j ≤ 2 * k + 2 * g + 2 * B + 1)
    (hv : 10 * A * g - 2 * A * ((j : ℝ) - (g : ℝ)) ≤ v)
    (hB : 100 * B ≤ j + k) :
    A * j - 20 * A * k ≤ v := by
  have hj' : (j : ℝ) ≤ 2 * k + 2 * g + 2 * B + 1 := by exact_mod_cast hj
  have hB' : 100 * (B : ℝ) ≤ j + k := by exact_mod_cast hB
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hj₀ : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hcount : (j : ℝ) - 20 * k ≤ 12 * g - 2 * j := by
    linarith only [hj', hB', hk', hj₀]
  nlinarith only [mul_le_mul_of_nonneg_left hcount hA.le, hv]

end FPPLattice
