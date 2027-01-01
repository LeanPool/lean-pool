/-
Copyright (c) 2026 Lorenzo Coacci. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lorenzo Coacci
-/
module

public import LeanPool.CakeCutting.CutAndChoose
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-
Upstream: https://github.com/lollococce/lean-envy-free-cake-cutting
Commit: fa71822dfe0b6d3df6096e31ae36388138dd1975
Originally released under MIT.

MIT License

Copyright (c) 2026 Lorenzo Coacci

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/-!
# Theorem 3: Dubins–Spanier moving knife (n agents, proportional)

A knife moves from left to right across the cake. The first agent to shout "stop", that is,
the one whose 1/m-point comes first, takes the piece to the left of the knife and leaves.
The remaining m-1 agents recursively share the rest. Every agent gets at least 1/n of the
cake by her own measure.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Cake

/-- The arithmetic of one Dubins–Spanier step: if a = (k+2)c and a ≤ c + (k+1)b
then a ≤ (k+2)b. -/
lemma ds_arith (a b c : ℝ≥0∞) (k : ℕ) (ha : a ≠ ⊤) (hc : ((k : ℝ≥0∞) + 2) * c = a)
    (h : a ≤ c + ((k : ℝ≥0∞) + 1) * b) : a ≤ ((k : ℝ≥0∞) + 2) * b := by
  by_cases hb : b = ⊤
  · simp [hb]
  have hcT : c ≠ ⊤ := by
    intro hcT; rw [hcT] at hc; simp at hc; exact ha hc.symm
  lift a to NNReal using ha
  lift b to NNReal using hb
  lift c to NNReal using hcT
  have hc' : ((k : ℝ) + 2) * c = a := by exact_mod_cast hc
  have h' : (a : ℝ) ≤ c + ((k : ℝ) + 1) * b := by exact_mod_cast h
  have : (a : ℝ) ≤ ((k : ℝ) + 2) * b := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hb0 : (0 : ℝ) ≤ b := b.val_nonneg
    nlinarith
  exact_mod_cast this

/-- A one-agent partition: agent i0 gets the whole set, everybody else nothing. -/
lemma isPartition_single {n : ℕ} (S : Set ℝ) (hS : MeasurableSet S) (i0 : Fin n) :
    IsPartition S (fun i => if i = i0 then S else ∅) := by
  refine ⟨fun i => by dsimp only; split_ifs <;> simp [hS], ?_, ?_⟩
  · intro i j hij
    simp only [Function.onFun]
    split_ifs with h1 h2 <;> simp_all
  · ext z; simp

/-- The recursive Dubins–Spanier step, on a general measurable part S of the cake and a
nonempty group s of agents with |s| = k+1: the agents of s share S so that each gets at least
1/|s| of her value of S; agents outside s get nothing. -/
lemma dubins_spanier_aux {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    [∀ i, NullSingletonClass (μ i)] (k : ℕ) :
    ∀ (s : Finset (Fin n)) (S : Set ℝ), s.card = k + 1 → MeasurableSet S → S ⊆ cake →
      ∃ P : Fin n → Set ℝ, IsPartition S P ∧ (∀ i, i ∉ s → P i = ∅) ∧
        ∀ i ∈ s, μ i S ≤ ((k : ℝ≥0∞) + 1) * μ i (P i) := by
  induction k with
  | zero =>
    intro s S hs hS _
    obtain ⟨i0, rfl⟩ := Finset.card_eq_one.1 hs
    refine ⟨fun i => if i = i0 then S else ∅, isPartition_single S hS i0, ?_, ?_⟩
    · intro i hi; simp only [Finset.mem_singleton] at hi; simp [hi]
    · intro i hi; simp only [Finset.mem_singleton] at hi; simp [hi]
  | succ k ih =>
    intro s S hs hS hSc
    have hk2 : ((k + 1 : ℕ) : ℝ≥0∞) + 1 = (k : ℝ≥0∞) + 2 := by push_cast; ring
    rw [hk2]
    -- everybody marks her 1/(k+2) point
    have hcut : ∀ i, ∃ x ∈ cake, μ i (S ∩ Iic x) = μ i S / ((k : ℝ≥0∞) + 2) := fun i =>
      exists_cut (μ i) hSc (ENNReal.div_le_of_le_mul
        (le_mul_of_one_le_right' (le_add_left (by norm_num))))
    choose x _ hx using hcut
    -- the leftmost mark i0 wins the left piece
    have hne : s.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨i0, hi0, hmin⟩ := s.exists_min_image x hne
    set S' := S \ Iic (x i0)
    obtain ⟨P', hP', hP'out, hP'val⟩ := ih (s.erase i0) S'
      (by rw [Finset.card_erase_of_mem hi0, hs]; rfl) (hS.diff measurableSet_Iic)
      (sdiff_subset.trans hSc)
    have hQ := isPartition_single (S ∩ Iic (x i0)) (hS.inter measurableSet_Iic) i0
    have hP := hQ.union hP' (disjoint_sdiff_inter.symm.mono_right (by rfl))
    rw [inter_union_sdiff] at hP
    refine ⟨_, hP, ?_, ?_⟩
    · intro i hi
      have hii0 : i ≠ i0 := fun h => hi (h ▸ hi0)
      simp [hii0, hP'out i (fun h => hi (Finset.mem_of_mem_erase h))]
    · intro i hi
      by_cases hii0 : i = i0
      · subst hii0
        calc μ i S = ((k : ℝ≥0∞) + 2) * (μ i S / ((k : ℝ≥0∞) + 2)) :=
              (ENNReal.mul_div_cancel (by positivity) (by simp)).symm
          _ = ((k : ℝ≥0∞) + 2) * μ i (S ∩ Iic (x i)) := by rw [hx]
          _ ≤ _ := by gcongr; simp
      · have hi' : i ∈ s.erase i0 := Finset.mem_erase.2 ⟨hii0, hi⟩
        apply ds_arith (μ i S) _ (μ i S / ((k : ℝ≥0∞) + 2)) k (measure_ne_top _ _)
          (ENNReal.mul_div_cancel (by positivity) (by simp))
        calc μ i S = μ i (S ∩ Iic (x i0)) + μ i S' := (measure_split (μ i) S (x i0)).symm
          _ ≤ μ i (S ∩ Iic (x i)) + ((k : ℝ≥0∞) + 1) * μ i (P' i) := by
              gcongr
              · exact hmin i hi
              · exact hP'val i hi'
          _ ≤ _ := by
              rw [hx]; gcongr; simp

/-- **Theorem 3 (Dubins–Spanier).** For any n ≥ 1 valuations there is a proportional
allocation: every agent gets at least 1/n of the cake by her own measure. -/
theorem dubins_spanier {n : ℕ} (hn : 0 < n) (v : Fin n → Valuation) :
    ∃ A : Allocation n, Proportional v A := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨P, hP, -, hval⟩ := dubins_spanier_aux (fun i => (v i).μ) k Finset.univ cake
    (by simp) measurableSet_cake subset_rfl
  refine ⟨⟨P, hP⟩, fun i => ?_⟩
  have h := hval i (Finset.mem_univ i)
  rw [(v i).cake_eq_one] at h
  rw [ENNReal.inv_le_iff_le_mul (by simp) (by simp)]
  simpa using h

end Cake
