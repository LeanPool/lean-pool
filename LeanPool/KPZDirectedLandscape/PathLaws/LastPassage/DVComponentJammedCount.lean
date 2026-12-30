/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeRepresentativeAssignment
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CloseGapFactorialMoment

/-! # DV component jammed count -/

@[expose] public section

namespace PathLaws.DL

open PathLaws.LastPassage.AiryBridgeGraph
open PathLaws.LastPassage.AiryBridgeComponents
open PathLaws.LastPassage.AiryBridgeRepresentationLaw
open PathLaws.LastPassage.AiryBridgeRepresentativeAssignment

/-- The two-clock counting argument of DV Proposition 5.9, adapted from the
OPEN-MATH-OS-PRODUCTION `dv-component-jammed-clock` candidate. -/
theorem jammed_clock_of_cuts {k : ℕ} (x : Fin (k + 1) → Fin 2 → ℝ) (δ : ℝ)
    (hcut : ∀ i : Fin k, ∃ t : Fin 2, |x i.castSucc t - x i.succ t| ≤ δ) :
    ∃ t : Fin 2, (k + 1) / 2 ≤ coordinateJammed (fun i => x i t) δ := by
  classical
  -- Assign every cut to one of the clocks where its gap is small.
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
  -- One clock carries at least half the cuts.
  have hcards : k ≤ (S 0).card + (S 1).card := by
    calc
      k = (Finset.univ : Finset (Fin k)).card := by simp
      _ = (S 0 ∪ S 1).card := by rw [hunion]
      _ ≤ (S 0).card + (S 1).card := Finset.card_union_le _ _
  obtain ⟨t, ht⟩ : ∃ t : Fin 2, (k + 1) / 2 ≤ (S t).card := by
    by_cases h : (k + 1) / 2 ≤ (S 0).card
    · exact ⟨0, h⟩
    · exact ⟨1, by omega⟩
  -- Map each selected cut injectively to its lower endpoint, a jammed point.
  refine ⟨t, ht.trans ?_⟩
  have heq : coordinateJammed (fun i => x i t) δ =
      (Finset.univ.filter (fun i : Fin (k + 1) =>
        ∃ j, j ≠ i ∧ |x i t - x j t| ≤ δ)).card := by
    simp [coordinateJammed, Finset.sum_boole]
  rw [heq]
  apply Finset.card_le_card_of_injOn (fun i : Fin k => i.castSucc)
  · intro i hi
    change i.castSucc ∈ (Finset.univ.filter (fun i : Fin (k + 1) =>
      ∃ j, j ≠ i ∧ |x i t - x j t| ≤ δ))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨i.succ, (Fin.castSucc_lt_succ (i := i)).ne', (hmem i t).1 hi⟩⟩
  · intro a _ b _ hab
    exact Fin.castSucc_injective _ hab

/-- A component with at least `m` rows supplies a consecutive block and a literal
cell endpoint with at least `m / 2` jammed coordinates (DV Proposition 5.9). -/
theorem component_has_jammed_block {n ℓ m : ℕ} {δ : ℝ}
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a)
    (v : Vertex n ℓ) (hm : 6 ≤ m) (hcard : m ≤ (componentRows a v).card) :
    ∃ (b : ℕ) (hb : b + m ≤ n) (r : Fin (ℓ + 1)),
      (r.val = v.2.val ∨ r.val = v.2.val + 1) ∧
      (∀ i : Fin m, (⟨b + i.val, by omega⟩ : Fin n) ∈ componentRows a v) ∧
      m / 2 ≤ coordinateJammed (fun i : Fin m => x.val ⟨b + i.val, by omega⟩ r) δ := by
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
    obtain ⟨t, ht⟩ := jammed_clock_of_cuts y δ hy
    refine ⟨lo.val, hb, ⟨v.2.val + t.val, by omega⟩, ?_, hrows, ?_⟩
    · fin_cases t <;> simp
    · simpa [y] using ht

end PathLaws.DL
