/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorCover.Interpolant
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanPool.FPPFluctuations.Lattice.CorCover.Assignment
import LeanPool.FPPFluctuations.Lattice.CorCover.Scale

/-! Deterministic covers of short lattice walks in a corridor chart, from
corridors.tex, lines 181–203 and 566–569. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- On each step interval the interpolant traverses the corresponding physical edge. -/
theorem corPathInterpolant_on_step {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v)
    (n : ℕ+) {i : ℕ} (hi : i < γ.length) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    corPathInterpolant γ n ((n.val : ℝ) * ((i : ℝ) + t) / γ.length) =
      point (γ.getVert i) + t • (point (γ.getVert (i + 1)) - point (γ.getVert i)) := by
  let D (j : ℕ) := point (γ.getVert (j + 1)) - point (γ.getVert j)
  let c (j : ℕ) := max 0 (min 1 ((i : ℝ) + t - j))
  have hs : (γ.length : ℝ) * ((n.val : ℝ) * ((i : ℝ) + t) / γ.length) / n.val = i + t := by
    have hn : (n.val : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
    have hm : (γ.length : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hi).ne'
    field_simp
  rw [corPathInterpolant, hs]
  change point u + (∑ j ∈ Finset.range γ.length, c j • D j) = _
  have htrim : ∑ j ∈ Finset.range γ.length, c j • D j =
      ∑ j ∈ Finset.range (i + 1), c j • D j := by
    symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hi))
    intro j _ hj
    have hji : (i : ℝ) + 1 ≤ j := by
      exact_mod_cast (Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h)))
    have hc : (i : ℝ) + t - j ≤ 0 := by linarith only [hji, ht.2]
    simp only [c, max_eq_left ((min_le_right _ _).trans hc), zero_smul]
  have hprefix : ∑ j ∈ Finset.range i, c j • D j = ∑ j ∈ Finset.range i, D j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : (j : ℝ) + 1 ≤ i := by exact_mod_cast (Finset.mem_range.mp hj : j + 1 ≤ i)
    simp only [c, min_eq_left (show 1 ≤ (i : ℝ) + t - j by linarith only [hji, ht.1]),
      max_eq_right zero_le_one, one_smul]
  have hcurrent : c i = t := by simp only [c, add_sub_cancel_left, min_eq_right ht.2,
    max_eq_right ht.1]
  rw [htrim, Finset.sum_range_succ, hprefix, hcurrent]
  dsimp only [D]
  rw [Finset.sum_range_sub (fun j => point (γ.getVert j)), γ.getVert_zero]
  abel

theorem exists_corPathCover (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (k : ℤ), |k| ≤ 1 →
      ∀ (η : ℝ) (n : ℕ+), 0 < η → η < 1 / 10 →
        C * η ^ (-(2 : ℝ)) ≤ Real.log n.val →
        ∃ cover : ℕ → Finset (Finset (Edge 1)),
          (∀ j, let s : ℝ := n.val / (2 : ℝ) ^ j
            (n.val : ℝ) ^ (1 / 10 : ℝ) ≤ s → s ≤ (n.val : ℝ) ^ (1 / 5 : ℝ) →
            ((cover j).card : ℝ) ≤ Real.exp (C * (n.val / s) * Real.log (C / η)) ∧
              ∀ A ∈ cover j, (A.card : ℝ) ≤ C * n.val * η * s) ∧
          ∀ (z : Vertex 1) (γ : (latticeGraph 1).Walk 0 z),
            (γ.length : ℝ) ≤ C₀ * n.val →
            ∃ j, let s : ℝ := n.val / (2 : ℝ) ^ j
              (n.val : ℝ) ^ (1 / 10 : ℝ) ≤ s ∧ s ≤ (n.val : ℝ) ^ (1 / 5 : ℝ) ∧
                ∃ A ∈ cover j, corWalkIn (↑A) γ := by
  let C := 300 * (C₀ ^ 2 + 1) + 500 * (5 * C₀ + 11) + 2 * C₀ + 20
  have hC₁ : 10 ≤ C := by dsimp [C]; linarith only [hC₀, sq_nonneg C₀]
  have hC₂ : 2 * C₀ + 7 ≤ C := by dsimp [C]; linarith only [hC₀, sq_nonneg C₀]
  have hC₃ : 300 * (C₀ ^ 2 + 1) ≤ C := by dsimp [C]; linarith only [hC₀]
  have hC₄ : 500 * (5 * C₀ + 11) ≤ C := by dsimp [C]; linarith only [hC₀, sq_nonneg C₀]
  refine ⟨C, by linarith only [hC₁], ?_⟩
  intro k hk η n hη hη₁ hlog
  have hn : (0 : ℝ) < n.val := by exact_mod_cast n.pos
  have hη' : η < 1 := by linarith only [hη₁]
  let s := corDyadicScale n.val
  have hscale (j : ℕ) : (2 : ℝ) ^ j * s j = n.val := by
    change (2 : ℝ) ^ j * ((n.val : ℝ) / (2 : ℝ) ^ j) = n.val
    field_simp
  have hs (j : ℕ) : 0 < s j := corDyadicScale_pos hn j
  refine ⟨fun j => corCoverFamily k C₀ η (s j) (2 ^ j), ?_, ?_⟩
  · intro j
    dsimp only
    intro hlow _
    change (n.val : ℝ) ^ (1 / 10 : ℝ) ≤ s j at hlow
    have hmesh := cor_cover_mesh_one_le hn hη hη' hC₁ hlog hlow
    have hratio : (n.val : ℝ) / s j = ((2 ^ j : ℕ) : ℝ) := by
      rw [div_eq_iff (hs j).ne', Nat.cast_pow, Nat.cast_ofNat]
      exact (hscale j).symm
    refine ⟨?_, ?_⟩
    · change ((corCoverFamily k C₀ η (s j) (2 ^ j)).card : ℝ) ≤
        Real.exp (C * (n.val / s j) * Real.log (C / η))
      rw [hratio]
      exact corCoverFamily_card_le k hC₀.le hη hη'.le (by linarith only [hC₁]) hC₂ _
    · intro A hA
      calc
        (A.card : ℝ) ≤ (500 * (5 * C₀ + 11)) * (((2 ^ j : ℕ) : ℝ) * η * (s j) ^ 2) :=
          corCoverFamily_edge_card_le hC₀.le hη (hs j) hmesh hA
        _ ≤ C * (((2 ^ j : ℕ) : ℝ) * η * (s j) ^ 2) :=
          mul_le_mul_of_nonneg_right hC₄ (by positivity)
        _ = C * n.val * η * (s j) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← hscale j]
          ring
  · intro z γ hγ
    have hf := corPathInterpolant_coord_lip γ n hk hγ (corColumnCoord k) fun _ => le_max_left _ _
    have hg := corPathInterpolant_coord_lip γ n hk hγ corHeightCoord fun _ => le_max_right _ _
    obtain ⟨j, hlow, hhigh, havg⟩ := cor_exists_dyadic_scale hn hC₀.le hf hg hη hη' hC₃ hlog
    exact ⟨j, hlow, hhigh,
      exists_corCoverFamily_mem_walkIn γ n hk hC₀.le hη hη'.le (hs j) (hscale j) havg hγ⟩

end FPPLattice
