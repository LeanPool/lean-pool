/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ThinSquareComparisonAuxBasic

/-!
# Helper lemmas for `thin_square_comparison`: the pointwise comparison

For a field `y` agreeing with `z` at the images `e k` of the sites of the groups, the sum of the
group maxima of `z` along a weakly
increasing chain of distinct indices is at most the collection functional of `y` (a site attaining
each group maximum gives a
list with index increments `≥ 2` inside the square of radius `1 + S b (4 (I + 2 J) + 1)` about `c`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ThinSquareComparisonAux

/-- The maximum of a finite family over a finite group is attained at a site of the group, or the
group is empty and the
maximum is `0`: it is the sum over a list with at most one site of the group. -/
theorem exists_pick (s : Set (ℤ × ℤ)) (hs : s.Finite) (z : ℤ × ℤ → ℝ≥0) :
    ∃ p : List (ℤ × ℤ), (∀ k ∈ p, k ∈ s) ∧ p.length ≤ 1 ∧
      (p.map fun k => (z k : ℝ≥0∞)).sum = ⨆ k ∈ s, (z k : ℝ≥0∞) := by
  classical
  by_cases hne : s.Nonempty
  · obtain ⟨a, ha, hmax⟩ := Set.exists_max_image s (fun k => (z k : ℝ≥0∞)) hs hne
    refine ⟨[a], by simpa using ha, by simp, ?_⟩
    refine le_antisymm ?_ (iSup₂_le fun k hk => ?_)
    · simpa using le_iSup₂ (f := fun k (_ : k ∈ s) => (z k : ℝ≥0∞)) a ha
    · simpa using hmax k hk
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨[], by simp, by simp, by simp⟩

/-- A site of the plane whose images are within the box: its image lies in the square about `c`. -/
theorem abs_sub_le_of_abs_le {S : ℝ} (hS : 0 < S) (b : ℕ) (I J : ℕ) (cc : ℝ) (m : ℤ)
    (hm : |m| ≤ (b : ℤ) * (4 * ((I : ℤ) + 2 * J) + 1)) :
    |cc + S * (m : ℝ) - cc| ≤ 1 + S * b * (4 * ((I : ℝ) + 2 * J) + 1) := by
  have h1 : |(m : ℝ)| ≤ (b : ℝ) * (4 * ((I : ℝ) + 2 * J) + 1) := by exact_mod_cast hm
  have h2 : cc + S * (m : ℝ) - cc = S * (m : ℝ) := by ring
  rw [h2, abs_mul, abs_of_pos hS]
  have h3 : S * |(m : ℝ)| ≤ S * ((b : ℝ) * (4 * ((I : ℝ) + 2 * J) + 1)) :=
    mul_le_mul_of_nonneg_left h1 hS.le
  linarith

/-- The pointwise comparison of the sum of the group maxima with the collection functional of a
field `y` that agrees with `z`
at the images of the group sites. -/
theorem sum_maxima_le_collect (S : ℝ) (hS : 0 < S) (c : Fin 2 → ℝ) (b : ℕ) (G : ℤ × ℤ → Set (ℤ × ℤ))
    (hfin : ∀ idx, (G idx).Finite) (e : ℤ × ℤ → ℤ × ℤ)
    (hchain : ∀ idx idx', idx ≠ idx' → idx.1 ≤ idx'.1 → idx.2 ≤ idx'.2 →
      ∀ k ∈ G idx, ∀ k' ∈ G idx', 2 ≤ (e k').1 - (e k).1 ∧ 2 ≤ (e k').2 - (e k).2)
    (hbd : ∀ I J : ℕ, ∀ idx, |idx.1| ≤ (I : ℤ) → |idx.2| ≤ (J : ℤ) → ∀ k ∈ G idx,
      |(e k).1| ≤ (b : ℤ) * (4 * ((I : ℤ) + 2 * J) + 1) ∧ |(e k).2| ≤ (b : ℤ) * (4 * ((I : ℤ) + 2 *
      J) + 1))
    (z y : ℤ × ℤ → ℝ≥0) (hzy : ∀ idx, ∀ k ∈ G idx, y (e k) = z k) (I J : ℕ) (ch : List (ℤ × ℤ))
    (hnd : ch.Nodup) (hmono : ch.Pairwise (fun u v => u.1 ≤ v.1 ∧ u.2 ≤ v.2))
    (hbox : ∀ idx ∈ ch, |idx.1| ≤ (I : ℤ) ∧ |idx.2| ≤ (J : ℤ)) :
    (ch.map fun idx => ⨆ k ∈ G idx, (z k : ℝ≥0∞)).sum ≤
      collect S c c (1 + S * b * (4 * ((I : ℝ) + 2 * J) + 1)) y := by
  classical
  choose pick hpickmem hpicklen hpicksum using fun idx => exists_pick (G idx) (hfin idx) z
  -- the list of all picked sites
  set l : List (ℤ × ℤ) := ch.flatMap pick with hl
  have hsum : (ch.map fun idx => ⨆ k ∈ G idx, (z k : ℝ≥0∞)).sum =
      (l.map fun k => (z k : ℝ≥0∞)).sum := by
    rw [hl]
    clear hnd hmono hbox
    induction ch with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
    List.sum_append,
        hpicksum a, ih]
  have hmem : ∀ k ∈ l, ∃ idx ∈ ch, k ∈ G idx := by
    intro k hk
    rw [hl, List.mem_flatMap] at hk
    obtain ⟨idx, hidx, hk⟩ := hk
    exact ⟨idx, hidx, hpickmem idx k hk⟩
  have hsum' : (l.map fun k => (z k : ℝ≥0∞)).sum = ((l.map e).map fun k => (y k : ℝ≥0∞)).sum := by
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun k hk => ?_
    obtain ⟨idx, _, hkG⟩ := hmem k hk
    simp [hzy idx k hkG]
  have hpair : (l.map e).Pairwise (fun u v => 2 ≤ v.1 - u.1 ∧ 2 ≤ v.2 - u.2) := by
    rw [List.pairwise_map, hl, List.pairwise_flatMap]
    refine ⟨fun a _ => ?_, ?_⟩
    · have := hpicklen a
      match h : pick a, this with
      | [], _ => simp
      | [_], _ => simp
    · have hne : ch.Pairwise (fun u v => u ≠ v ∧ u.1 ≤ v.1 ∧ u.2 ≤ v.2) := hnd.and hmono
      refine hne.imp ?_
      intro a a' ⟨hne, h1, h2⟩ k hk k' hk'
      exact hchain a a' hne h1 h2 k (hpickmem a k hk) k' (hpickmem a' k' hk')
  have hin : ∀ k ∈ l.map e, |c 0 + S * (k.1 : ℝ) - c 0| ≤ 1 + S * b * (4 * ((I : ℝ) + 2 * J) + 1) ∧
      |c 1 + S * (k.2 : ℝ) - c 1| ≤ 1 + S * b * (4 * ((I : ℝ) + 2 * J) + 1) := by
    intro k hk
    obtain ⟨k₀, hk₀, rfl⟩ := List.mem_map.1 hk
    obtain ⟨idx, hidx, hkG⟩ := hmem k₀ hk₀
    obtain ⟨h1, h2⟩ := hbd I J idx (hbox idx hidx).1 (hbox idx hidx).2 k₀ hkG
    exact ⟨abs_sub_le_of_abs_le hS b I J (c 0) _ h1, abs_sub_le_of_abs_le hS b I J (c 1) _ h2⟩
  rw [hsum, hsum']
  exact le_iSup₂_of_le (l.map e) ⟨hpair, hin⟩ le_rfl

end AhlbergHoffman.Strict.Improvement.ThinSquareComparisonAux
