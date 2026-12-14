/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.List.Pairwise
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ThinRectangleChainsAux

/-!
# Ordered chains of rectangle indices

Source: Part V, Lemma 6.3, (6.5) and Section 6.2. Deterministic. A list `z₁, z₂, …` of sites
(indices `k ∈ ℤ²`, position
`pos k = c + S k`) with `E⁻¹ (z_j - z_i) ≥ -H (1,1)` for `i < j` and `E⁻¹ z_i ∈ [-H, aN+H] × [-H,
δN+H]`.
Cut the plane, in the coordinates `E⁻¹ z`, into half-open rectangles of side lengths `ℓ F²`, `ℓ`, `ℓ
= H + 2`, indexed
by floors (`rect`). Then the visited rectangle indices are covered by four lists (the four parity
classes of the two
indices, each recorded once) that are coordinatewise nondecreasing and without repetition
("coordinatewise increasing
list in the weak sense, with distinct index pairs"), with indices in a deterministic range of length
`O(N/F² + 1)` horizontally and `O(δN + 1)` vertically, and at distance `≤ 1` below zero (the paper's
"distance of
their indices from zero"). The multiplicity hypothesis of the lemma is not needed here.
-/

@[expose] public section

open Set Matrix

namespace AhlbergHoffman.Strict.Improvement

/-- The visited rectangles of a list in approximate order are covered by four weakly increasing
chains of distinct
indices in a box of side lengths `O(N/F²+1) × O(δN+1)` (Part V, Section 6.2). -/
theorem thin_rectangle_chains (S H a : ℝ) (_hS : 0 < S) (hH : 0 ≤ H) (ha : 0 < a)
    (c : Fin 2 → ℝ) (E : Matrix (Fin 2) (Fin 2) ℝ) (_hE : E.det ≠ 0) (F N : ℕ) (hF : 1 ≤ F)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    let pos : ℤ × ℤ → Fin 2 → ℝ := fun k => ![c 0 + S * (k.1 : ℝ), c 1 + S * (k.2 : ℝ)]
    let rect : ℤ × ℤ → ℤ × ℤ := fun k =>
      (⌊(E⁻¹ *ᵥ pos k) 0 / ((H + 2) * (F : ℝ) ^ 2)⌋, ⌊(E⁻¹ *ᵥ pos k) 1 / (H + 2)⌋)
    ∀ l : List (ℤ × ℤ),
      l.Pairwise (fun u v => ∀ i : Fin 2, -H ≤ (E⁻¹ *ᵥ (pos v - pos u)) i) →
      (∀ k ∈ l, -H ≤ (E⁻¹ *ᵥ pos k) 0 ∧ (E⁻¹ *ᵥ pos k) 0 ≤ a * N + H ∧
        -H ≤ (E⁻¹ *ᵥ pos k) 1 ∧ (E⁻¹ *ᵥ pos k) 1 ≤ δ * N + H) →
      ∃ ch : Fin 4 → List (ℤ × ℤ),
        (∀ i, (ch i).Nodup ∧ (ch i).Pairwise (fun u v => u.1 ≤ v.1 ∧ u.2 ≤ v.2) ∧
          ∀ idx ∈ ch i, -1 ≤ idx.1 ∧ (idx.1 : ℝ) ≤ a * N / (F : ℝ) ^ 2 + 1 ∧
            -1 ≤ idx.2 ∧ (idx.2 : ℝ) ≤ δ * N + 1) ∧
        ∀ k ∈ l, ∃ i, rect k ∈ ch i := by
  intro pos rect l hl hrange
  classical
  have hℓ : (0 : ℝ) < H + 2 := by linarith
  have hF1 : (1 : ℝ) ≤ (F : ℝ) := by exact_mod_cast hF
  have hF2 : (1 : ℝ) ≤ (F : ℝ) ^ 2 := by nlinarith
  have hFpos : (0 : ℝ) < (F : ℝ) ^ 2 := by linarith
  have hL0 : (F : ℝ) ^ 2 ≤ (H + 2) * (F : ℝ) ^ 2 := by nlinarith
  have hL0H : H ≤ (H + 2) * (F : ℝ) ^ 2 := by nlinarith
  have hL0pos : (0 : ℝ) < (H + 2) * (F : ℝ) ^ 2 := by positivity
  have hL1H : H ≤ H + 2 := by linarith
  have happ : (l.map rect).Pairwise ThinRectangleChainsAux.Approx := by
    rw [List.pairwise_map]
    refine hl.imp ?_
    intro u v h
    have h0 := h 0
    have h1 := h 1
    rw [Matrix.mulVec_sub] at h0 h1
    simp only [Pi.sub_apply] at h0 h1
    exact ⟨ThinRectangleChainsAux.floor_div_sub_one_le hL0pos hL0H h0,
      ThinRectangleChainsAux.floor_div_sub_one_le hℓ hL1H h1⟩
  refine ⟨fun q => ((l.map rect).filter
    (fun idx => decide (ThinRectangleChainsAux.cls idx = q))).dedup, ?_, ?_⟩
  · intro q
    obtain ⟨hnd, hpw⟩ := ThinRectangleChainsAux.chain_of_approx_pairwise happ q
    refine ⟨hnd, hpw, ?_⟩
    intro idx hidx
    rw [List.mem_dedup, List.mem_filter] at hidx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hidx.1
    obtain ⟨hx0, hx0', hx1, hx1'⟩ := hrange k hk
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    refine ⟨ThinRectangleChainsAux.neg_one_le_floor_div hL0pos hL0H hx0, ?_,
      ThinRectangleChainsAux.neg_one_le_floor_div hℓ hL1H hx1, ?_⟩
    · exact ThinRectangleChainsAux.floor_div_le hFpos hL0 hL0H (by positivity) hx0'
    · have := ThinRectangleChainsAux.floor_div_le (m := 1) one_pos (by linarith) hL1H
        (by positivity) hx1'
      simpa using this
  · intro k hk
    refine ⟨ThinRectangleChainsAux.cls (rect k), ?_⟩
    rw [List.mem_dedup, List.mem_filter]
    exact ⟨List.mem_map_of_mem hk, by simp⟩

end AhlbergHoffman.Strict.Improvement
