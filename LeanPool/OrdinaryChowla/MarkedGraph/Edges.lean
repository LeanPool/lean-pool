/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedGraph.Location
public import LeanPool.OrdinaryChowla.MarkedGraph.Expansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Counting significant labelled overlaps and excluding the diagonal -/

@[expose] public section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

open Chowla.Lift

variable {ι : Type*} {P U : Finset ℕ} {Q δ : ℝ}
  {X h M p q : ℕ} {z : ι → ℕ} {f : ι → ℕ → ℂ} {i l : ι}

/-- Live edges with distinct labels whose overlap reaches the threshold. -/
def strong (M : ℕ) (U : Finset ℕ) (f : ι → ℕ → ℂ) (δ : ℝ) : Edges ι :=
  fun i l => (live M U f i l).filter fun pq =>
    pq.1 ≠ pq.2 ∧ δ ≤ ‖overlap M (f i) (f l) pq.1 pq.2‖

/-- Edges on which the two prime labels coincide. -/
def loops (E : Edges ι) : Edges ι :=
  fun i l => (E i l).filter fun pq => pq.1 = pq.2

theorem mem_strong : (p, q) ∈ strong M U f δ i l ↔
    (p, q) ∈ live M U f i l ∧ p ≠ q ∧ δ ≤ ‖overlap M (f i) (f l) p q‖ := by
  simp [strong]

theorem strong_sub : strong M U f δ ≤ live M U f :=
  fun _ _ => filter_subset ..

theorem overlap_symm (A B : ℕ → ℂ) (p q M : ℕ) :
    overlap M B A q p = conj (overlap M A B p q) := by
  simp only [overlap, pair, map_sum, map_mul, starRingEnd_self_apply]
  exact sum_congr rfl fun _ _ => mul_comm ..

theorem strong_balanced : Balanced (strong M U f δ) := by
  intro i l p q h
  obtain ⟨he, hpq, ht⟩ := mem_strong.mp h
  obtain ⟨hp, hq, hn⟩ := mem_live.mp he
  rw [mem_strong, mem_live, overlap_symm, RCLike.norm_conj]
  exact ⟨⟨hq, hp, by simpa using hn⟩, hpq.symm, ht⟩

variable [Fintype ι]

theorem count_max {E : Edges ι} {T : ι → ℝ} {Y : ℝ} (a : Positions E T U Y Q) :
    countEdges E univ univ ≤ 2 * Y * (U.card : ℝ) ^ 2 := by
  classical
  rw [count_rows]
  apply le_trans (b := ∑ _i : ι, (U.card : ℝ) ^ 2)
  · exact sum_le_sum fun i _ => by exact_mod_cast a.labelling.row_le univ i
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (a.card_bound univ) (by positivity)

theorem loops_max {E : Edges ι} {T : ι → ℝ} {Y : ℝ} (a : Positions E T U Y Q) :
    countEdges (loops E) univ univ ≤ 2 * Y * U.card := by
  classical
  rw [count_rows]
  have hr (i : ι) : (row (loops E) univ i).card ≤ U.card := by
    have hs : row (loops E) univ i ⊆ row E univ i := by
      rintro ⟨l, p, q⟩ h
      exact mem_row.mpr ⟨mem_univ _, (mem_filter.mp (mem_row.mp h).2).1⟩
    apply le_trans _ (card_image_le (s := U) (f := fun p => (p, p)))
    apply card_le_card_of_injOn Prod.snd _ ((a.labelling.row_inj _ _).mono hs)
    rintro ⟨l, p, q⟩ h
    obtain ⟨he, hpq⟩ := mem_filter.mp (mem_row.mp h).2
    exact mem_image.mpr ⟨p, (a.labels he).1, Prod.ext rfl hpq⟩
  apply le_trans (b := ∑ _i : ι, (U.card : ℝ))
  · exact sum_le_sum fun i _ => Nat.cast_le.mpr (hr i)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (a.card_bound univ) (by positivity)

theorem overlapSum_eq (M : ℕ) (U : Finset ℕ) (f : ι → ℕ → ℂ) :
    overlapSum M U f =
      ∑ i, ∑ l, ∑ pq ∈ live M U f i l, ‖overlap M (f i) (f l) pq.1 pq.2‖ := by
  unfold overlapSum
  rw [← sum_product']
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  symm
  apply sum_subset (filter_subset _ _)
  intro pq hp he
  have hn : overlap M (f i) (f l) pq.1 pq.2 = 0 := by
    by_contra h
    exact he (mem_filter.mpr ⟨hp, h⟩)
  simp [hn]

omit [Fintype ι] in theorem pair_sum_le (a : Scale X h Q)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) (hu : ∀ i, UnitTest (f i))
    (hδ : 0 ≤ δ) (i l : ι) (M : ℕ) :
    (∑ pq ∈ live M U f i l, ‖overlap M (f i) (f l) pq.1 pq.2‖) ≤
      (live M U f i l).card * δ +
        (loops (live M U f) i l).card * (2 * width h Q) +
        (strong M U f δ i l).card * (2 * width h Q) := by
  let r := 2 * width h Q
  have hr : 0 ≤ r := by unfold r; linarith only [a.wide]
  let L := live M U f i l
  let H (pq : ℕ × ℕ) := pq.1 ≠ pq.2 ∧ δ ≤ ‖overlap M (f i) (f l) pq.1 pq.2‖
  apply le_trans (b := ∑ pq ∈ L, (δ + (if pq.1 = pq.2 then r else 0) +
      if H pq then r else 0))
  · refine sum_le_sum ?_
    rintro ⟨p, q⟩ hpq
    have hq := (mem_live.mp hpq).2.1
    have h₁ := overlap_le (M := M) (p := p) a (hf i) (hu i) (hu l) (g.band q hq).1
    change ‖overlap M (f i) (f l) p q‖ ≤ δ + (if p = q then r else 0) +
      if H (p, q) then r else 0
    by_cases ht : H (p, q)
    · rw [ite_eq_left ht]
      exact le_add_of_nonneg_of_le (add_nonneg hδ (by split <;> positivity)) h₁
    rw [ite_eq_right ht, add_zero]
    by_cases he : p = q
    · rw [ite_eq_left he]
      exact le_add_of_nonneg_of_le hδ h₁
    rw [ite_eq_right he, add_zero]
    exact (lt_of_not_ge fun h => ht ⟨he, h⟩).le
  · rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter]
    simp only [sum_const, nsmul_eq_mul]
    exact le_rfl

theorem overlapSum_le (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) (hu : ∀ i, UnitTest (f i))
    (hδ : 0 ≤ δ) (M : ℕ) :
    overlapSum M U f ≤ 2 * height X h * (U.card : ℝ) ^ 2 * δ +
      2 * height X h * U.card * (2 * width h Q) +
      countEdges (strong M U f δ) univ univ * (2 * width h Q) := by
  have hs := b.positions a g hf M
  rw [overlapSum_eq]
  have ht := sum_le_sum (s := (univ : Finset ι)) fun i _ =>
    sum_le_sum (s := (univ : Finset ι)) fun l _ => pair_sum_le a g hf hu hδ i l M
  apply ht.trans
  have hw : 0 ≤ width h Q := zero_le_one.trans a.wide
  have h₁ := mul_le_mul_of_nonneg_right (count_max hs) hδ
  have h₂ := mul_le_mul_of_nonneg_right (loops_max hs) (show 0 ≤ 2 * width h Q by positivity)
  simp only [sum_add_distrib, ← sum_mul]
  simp only [countEdges, Nat.cast_sum] at h₁ h₂ ⊢
  exact add_le_add (add_le_add h₁ h₂) le_rfl

end Chowla.MarkedGraph
