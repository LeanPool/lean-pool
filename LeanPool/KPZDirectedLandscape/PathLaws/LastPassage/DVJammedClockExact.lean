/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVComponentJammedCount

/-! # DV jammed clock exact -/

@[expose] public section

namespace PathLaws.DL

open PathLaws.LastPassage.AiryBridgeGraph
open PathLaws.LastPassage.AiryBridgeComponents
open PathLaws.LastPassage.AiryBridgeRepresentationLaw
open PathLaws.LastPassage.AiryBridgeRepresentativeAssignment

/-- The half-block consequence is asserted in Dauvergne–Virág Proposition 5.9,
lines 1586–1593, but its counting derivation is omitted there. This exact
two-clock cut count is the Lean derivation: it selects a clock covering at
least half the cuts and counts the left endpoints together with the right
endpoint of the greatest selected cut. -/
theorem jammed_clock_of_cuts_exact {k : ℕ} (hk : 0 < k)
    (x : Fin (k + 1) → Fin 2 → ℝ) (δ : ℝ)
    (hcut : ∀ i : Fin k, ∃ t : Fin 2, |x i.castSucc t - x i.succ t| ≤ δ) :
    ∃ t : Fin 2, k + 1 ≤ 2 * coordinateJammed (fun i => x i t) δ := by
  classical
  -- Cover the cuts by the two clocks.
  let S : Fin 2 → Finset (Fin k) := fun t =>
    Finset.univ.filter (fun i => |x i.castSucc t - x i.succ t| ≤ δ)
  have hmem (i : Fin k) (t : Fin 2) :
      i ∈ S t ↔ |x i.castSucc t - x i.succ t| ≤ δ := by simp [S]
  have hunion : S 0 ∪ S 1 = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    obtain ⟨t, ht⟩ := hcut i
    fin_cases t
    · exact Or.inl ((hmem i 0).2 ht)
    · exact Or.inr ((hmem i 1).2 ht)
  have hcards : k ≤ (S 0).card + (S 1).card := by
    calc
      k = (Finset.univ : Finset (Fin k)).card := by simp
      _ = (S 0 ∪ S 1).card := by rw [hunion]
      _ ≤ (S 0).card + (S 1).card := Finset.card_union_le _ _
  obtain ⟨t, ht⟩ : ∃ t : Fin 2, k ≤ 2 * (S t).card := by
    by_cases h : k ≤ 2 * (S 0).card
    · exact ⟨0, h⟩
    · exact ⟨1, by omega⟩
  have hs : (S t).Nonempty := Finset.card_pos.mp (by omega)
  let top := (S t).max' hs
  let J : Finset (Fin (k + 1)) := Finset.univ.filter (fun i =>
    ∃ j, j ≠ i ∧ |x i t - x j t| ≤ δ)
  -- Left endpoints and the right endpoint of the greatest cut are jammed.
  have hleft : (S t).image Fin.castSucc ⊆ J := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨i.succ, (Fin.castSucc_lt_succ (i := i)).ne', (hmem i t).1 hi⟩⟩
  have htop : top.succ ∈ J := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, top.castSucc, (Fin.castSucc_lt_succ (i := top)).ne, ?_⟩
    rw [abs_sub_comm]
    exact (hmem top t).1 (Finset.max'_mem (S t) hs)
  have hnot : top.succ ∉ (S t).image Fin.castSucc := by
    intro h
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
    have hle := Finset.le_max' (S t) i hi
    have hv := congrArg Fin.val he
    have hvle := Fin.le_def.mp hle
    simp only [Fin.val_castSucc, Fin.val_succ] at hv
    omega
  have hcount : (S t).card + 1 ≤ J.card := by
    calc
      (S t).card + 1 = (insert top.succ ((S t).image Fin.castSucc)).card := by
        rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _
          (Fin.castSucc_injective _)]
      _ ≤ J.card := Finset.card_le_card (Finset.insert_subset htop hleft)
  have heq : coordinateJammed (fun i => x i t) δ = J.card := by
    simp [coordinateJammed, Finset.sum_boole, J]
  exact ⟨t, by rw [heq]; omega⟩

/-- Dauvergne–Virág Proposition 5.9, lines 1586–1593, asserts the half-block
consequence without deriving it. This Lean derivation constructs the block
from component-row extrema, using `componentRows_nonempty` and
`componentRowEnumeration_range_eq_Icc`; its extremal walk uses
`leastComponentRow_walk`, `mem_componentRows_iff_walk`, and
`walk_iff_all_cuts` to obtain every adjacent cut. It then applies
`jammed_clock_of_cuts_exact` while retaining the common block and endpoint
witnesses. -/
theorem component_has_jammed_block_exact {n ℓ m : ℕ} {δ : ℝ}
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a)
    (v : Vertex n ℓ) (hm : 6 ≤ m) (hcard : m ≤ (componentRows a v).card) :
    ∃ (b : ℕ) (hb : b + m ≤ n) (r : Fin (ℓ + 1)),
      (r.val = v.2.val ∨ r.val = v.2.val + 1) ∧
      (∀ i : Fin m, (⟨b + i.val, by omega⟩ : Fin n) ∈ componentRows a v) ∧
      m ≤ 2 * coordinateJammed (fun i : Fin m => x.val ⟨b + i.val, by omega⟩ r) δ := by
  classical
  let s := componentRows a v
  let hs := componentRows_nonempty a x v
  let lo := s.min' hs
  let hi := s.max' hs
  -- Count the component inside its extremal rank interval.
  have hsub : s ⊆ Finset.Icc lo hi := by
    intro i h
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le s i h, Finset.le_max' s i h⟩
  have hspan : m ≤ hi.val + 1 - lo.val := by
    have hc := Finset.card_le_card hsub
    change m ≤ s.card at hcard
    rw [Fin.card_Icc] at hc
    omega
  have hlohi : lo ≤ hi := Finset.min'_le s hi (Finset.max'_mem s hs)
  have hb : lo.val + m ≤ n := by have := hi.isLt; omega
  -- The component interval supplies all rows of the initial block.
  have hrows (i : Fin m) : (⟨lo.val + i.val, by omega⟩ : Fin n) ∈ s := by
    have hrange := componentRowEnumeration_range_eq_Icc a x v
    change Set.range (componentRowEnumeration a v) = Set.Icc lo hi at hrange
    have hset : (⟨lo.val + i.val, by omega⟩ : Fin n) ∈ Set.Icc lo hi := by
      constructor <;> apply Fin.le_def.mpr <;> simp only <;> omega
    rw [← hrange, componentRowEnumeration_range] at hset
    exact hset
  -- The extremal walk crosses every adjacent cut in the block.
  have hwalk : Walk δ x.val (lo, v.2) (hi, v.2) := by
    exact (walk_symm δ x.val (leastComponentRow_walk a x v)).trans
      ((mem_componentRows_iff_walk a v x hi).1 (Finset.max'_mem s hs))
  have hcuts := (walk_iff_all_cuts δ x.val v.2 hlohi).1 hwalk
  cases m with
  | zero => omega
  | succ k =>
    let y : Fin (k + 1) → Fin 2 → ℝ := fun i t =>
      x.val ⟨lo.val + i.val, by omega⟩ ⟨v.2.val + t.val, by omega⟩
    have hy : ∀ i : Fin k, ∃ t : Fin 2, |y i.castSucc t - y i.succ t| ≤ δ := by
      intro i
      have he := hcuts (lo.val + i.val) (by omega) (by omega)
      simp only [adjacency, decide_eq_true_eq, true_and] at he
      rcases he with hgap | ⟨hbad, _⟩
      · rcases hgap with hgap | hgap
        · exact ⟨0, by simpa [y, Nat.add_assoc] using hgap⟩
        · exact ⟨1, by simpa [y, Nat.add_assoc] using hgap⟩
      · omega
    obtain ⟨t, ht⟩ := jammed_clock_of_cuts_exact (by omega) y δ hy
    refine ⟨lo.val, hb, ⟨v.2.val + t.val, by omega⟩, ?_, hrows, ?_⟩
    · fin_cases t <;> simp
    · simpa [y] using ht

end PathLaws.DL
