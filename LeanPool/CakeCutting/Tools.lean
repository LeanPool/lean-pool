/-
Copyright (c) 2026 Lorenzo Coacci. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lorenzo Coacci
-/
module

public import LeanPool.CakeCutting.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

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
# Tools: partitions, splitting a piece, choosing favourite pieces
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Cake

variable {ι : Type*}

lemma IsPartition.subset {S : Set ℝ} {P : ι → Set ℝ} (h : IsPartition S P) (i : ι) :
    P i ⊆ S := by
  rw [← h.2.2]; exact subset_iUnion _ i

/-- Pieces of a partition of a measurable set are measured additively: the pieces of two
partitions of disjoint sets can be merged index-wise. -/
lemma IsPartition.union {S T : Set ℝ} {P Q : ι → Set ℝ} (hP : IsPartition S P)
    (hQ : IsPartition T Q) (hST : Disjoint S T) :
    IsPartition (S ∪ T) (fun i => P i ∪ Q i) := by
  refine ⟨fun i => (hP.1 i).union (hQ.1 i), ?_, ?_⟩
  · intro i j hij
    simp only [Function.onFun]
    refine Disjoint.union_left (Disjoint.union_right (hP.2.1 hij) ?_)
      (Disjoint.union_right ?_ (hQ.2.1 hij))
    · exact hST.mono (hP.subset i) (hQ.subset j)
    · exact hST.symm.mono (hQ.subset i) (hP.subset j)
  · rw [iUnion_union_distrib, hP.2.2, hQ.2.2]

/-- Relabelling the pieces of a partition by a permutation gives a partition. -/
lemma IsPartition.comp_perm {S : Set ℝ} {P : ι → Set ℝ} (h : IsPartition S P)
    (σ : Equiv.Perm ι) : IsPartition S (P ∘ σ) := by
  refine ⟨fun i => h.1 (σ i), fun i j hij => h.2.1 (σ.injective.ne hij), ?_⟩
  rw [← h.2.2]
  exact σ.surjective.iUnion_comp P

/-- A measurable set split by a knife at x. -/
lemma isPartition_split (S : Set ℝ) (hS : MeasurableSet S) (x : ℝ) :
    IsPartition S ![S ∩ Iic x, S \ Iic x] := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact hS.inter measurableSet_Iic
    · exact hS.diff measurableSet_Iic
  · have separated : Disjoint (S ∩ Iic x) (S \ Iic x) :=
      Set.disjoint_left.2 fun _ hleft hright => hright.2 hleft.2
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact separated
    · exact separated.symm
    · exact (hij rfl).elim
  · ext y
    simp only [mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mem_inter_iff, mem_sdiff, mem_Iic]
    tauto

lemma IsPartition.swap {S A B : Set ℝ} (h : IsPartition S ![A, B]) : IsPartition S ![B, A] := by
  have := h.comp_perm (Equiv.swap 0 1)
  convert this using 1
  funext i; fin_cases i <;> rfl

/-- Additivity of a measure over the two parts of a knife cut. -/
lemma measure_split (μ : Measure ℝ) (S : Set ℝ) (x : ℝ) :
    μ (S ∩ Iic x) + μ (S \ Iic x) = μ S :=
  measure_inter_add_sdiff S measurableSet_Iic

/-- Any atomless finite measure can split a measurable piece of the cake into three parts of
equal value (two knife cuts). -/
lemma exists_thirds (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] {S : Set ℝ}
    (hS : MeasurableSet S) (hSc : S ⊆ cake) :
    ∃ X : Fin 3 → Set ℝ, IsPartition S X ∧ ∀ k, μ (X k) = μ S / 3 := by
  set a := μ S
  have haT : a ≠ ⊤ := measure_ne_top μ S
  have h3T : a / 3 ≠ ⊤ := ENNReal.div_ne_top haT (by norm_num)
  have hthirds : a / 3 + a / 3 + a / 3 = a := ENNReal.add_thirds a
  obtain ⟨x, -, hx⟩ := exists_cut μ hSc (c := a / 3) (le_add_self.trans_eq hthirds)
  set S' := S \ Iic x
  have hS' : μ S' = a / 3 + a / 3 := by
    have := measure_split μ S x
    rw [hx] at this
    have h2 : a / 3 + (a / 3 + a / 3) = a := by rw [← add_assoc]; exact hthirds
    exact (ENNReal.add_right_inj h3T).1 (this.trans h2.symm)
  obtain ⟨y, -, hy⟩ := exists_cut μ (S := S') (sdiff_subset.trans hSc) (c := a / 3)
    (by rw [hS']; exact le_add_self)
  have hz : μ (S' \ Iic y) = a / 3 := by
    have := measure_split μ S' y
    rw [hy, hS'] at this
    exact (ENNReal.add_right_inj h3T).1 this
  refine ⟨![S ∩ Iic x, S' ∩ Iic y, S' \ Iic y], ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i; fin_cases i
    · exact hS.inter measurableSet_Iic
    · exact (hS.diff measurableSet_Iic).inter measurableSet_Iic
    · exact (hS.diff measurableSet_Iic).diff measurableSet_Iic
  · have firstSecond : Disjoint (S ∩ Iic x) (S' ∩ Iic y) :=
      Set.disjoint_left.2 fun _ hleft hright => hright.1.2 hleft.2
    have firstThird : Disjoint (S ∩ Iic x) (S' \ Iic y) :=
      Set.disjoint_left.2 fun _ hleft hright => hright.1.2 hleft.2
    have secondThird : Disjoint (S' ∩ Iic y) (S' \ Iic y) :=
      Set.disjoint_left.2 fun _ hleft hright => hright.2 hleft.2
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact firstSecond
    · exact firstThird
    · exact firstSecond.symm
    · exact (hij rfl).elim
    · exact secondThird
    · exact firstThird.symm
    · exact secondThird.symm
    · exact (hij rfl).elim
  · ext z
    simp only [S', mem_iUnion, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false]
    by_cases h1 : z ≤ x <;> by_cases h2 : z ≤ y <;> by_cases hz : z ∈ S <;> simp [h1, h2, hz]
  · intro k; fin_cases k
    · exact hx
    · exact hy
    · exact hz

/-- Two prescribed agents can be sent to two prescribed (distinct) pieces by a permutation. -/
lemma exists_perm_fin3 : ∀ a b p q : Fin 3, a ≠ b → p ≠ q →
    ∃ σ : Equiv.Perm (Fin 3), σ a = p ∧ σ b = q := by
  intro a b p q hab hpq
  let first := Equiv.swap a p
  have hfirst : first a = p := Equiv.swap_apply_left a p
  have hsecond : p ≠ first b := by
    intro heq
    exact hab (first.injective (hfirst.trans heq))
  refine ⟨first.trans (Equiv.swap (first b) q), ?_, ?_⟩
  · rw [Equiv.trans_apply, hfirst, Equiv.swap_apply_of_ne_of_ne hsecond hpq]
  · exact Equiv.swap_apply_left (first b) q

lemma fin3_cases_of_ne {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (i : Fin 3) :
    i = a ∨ i = b ∨ i = c := by
  revert a b c i; decide

/-- Some piece is a favourite. -/
lemma exists_max_fin3 (f : Fin 3 → ℝ≥0∞) : ∃ p, ∀ k, f k ≤ f p := by
  obtain ⟨p, hp⟩ := Finite.exists_max f
  exact ⟨p, hp⟩

/-- Among the pieces other than p, some piece is a favourite. -/
lemma exists_max_ne_fin3 (f : Fin 3 → ℝ≥0∞) (p : Fin 3) : ∃ q, q ≠ p ∧ ∀ k, k ≠ p → f k ≤ f q := by
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image (Finset.univ.erase p) f
    ⟨p + 1, by simp⟩
  exact ⟨q, (Finset.mem_erase.1 hq).1, fun k hk => hmax k (by simp [hk])⟩

/-- The values of all pieces of an allocation add up to 1, for every agent. -/
lemma sum_piece_eq_one {n : ℕ} (w : Valuation) (A : Allocation n) :
    ∑ j, w.μ (A.piece j) = 1 := by
  rw [← w.cake_eq_one, ← A.isPartition.2.2, measure_iUnion A.isPartition.2.1 A.isPartition.1,
    tsum_fintype]

end Cake
