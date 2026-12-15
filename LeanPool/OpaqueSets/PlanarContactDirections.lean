/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.PlanarRefinement

/-! Angles of the six unoriented lines through four extreme points.
The same angle is used at both ends of each incidence. -/

@[expose] public section

namespace OpaqueSets

open PlanarOpaqueSets Set

theorem segment_diff_dir (x y : Space 2) :
    y - x = dist x y • dirVec (Seg.mk x y).angle := by
  let s : Seg := ⟨x, y⟩
  have h0 := s.diff_zero_eq_len_mul_cos
  have h1 := s.diff_one_eq_len_mul_sin
  ext i
  fin_cases i
  · exact h0
  · exact h1

private theorem parallel_of_sin_zero {φ ψ : ℝ} (h : Real.sin (φ - ψ) = 0) :
    dirVec ψ = Real.cos (ψ - φ) • dirVec φ := by
  have hs : Real.sin (ψ - φ) = 0 := by rw [← neg_sub φ ψ, Real.sin_neg, h, neg_zero]
  have hc : Real.cos ψ = Real.cos (ψ - φ) * Real.cos φ := by
    conv_lhs => rw [show ψ = (ψ - φ) + φ by ring, Real.cos_add, hs, zero_mul, sub_zero]
  have hs' : Real.sin ψ = Real.cos (ψ - φ) * Real.sin φ := by
    conv_lhs => rw [show ψ = (ψ - φ) + φ by ring, Real.sin_add, hs, zero_mul, zero_add]
  ext i
  fin_cases i
  · exact hc
  · exact hs'

/-- Symmetric choices of the direction of each unordered pair, with a
positive angular separation at each pair of incidences. -/
theorem four_contact_directions (x : Fin 4 → Space 2)
    (hnc : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear ℝ ({x i, x j, x k} : Set (Space 2))) :
    ∃ φ : Fin 4 → Fin 4 → ℝ, (∀ i j, φ i j = φ j i) ∧
      (∀ i j, i < j → x j = x i + dist (x i) (x j) • dirVec (φ i j)) ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 0 < |Real.sin (φ i j - φ i k)| := by
  let φ (i j : Fin 4) := if i ≤ j then (Seg.mk (x i) (x j)).angle else (Seg.mk (x j) (x i)).angle
  have hsym (i j : Fin 4) : φ i j = φ j i := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [φ, h.le, h.not_ge]
    · rfl
    · simp [φ, h.le, h.not_ge]
  have hdir (i j : Fin 4) (h : i < j) : x j = x i + dist (x i) (x j) • dirVec (φ i j) := by
    rw [show φ i j = (Seg.mk (x i) (x j)).angle by simp [φ, h.le], ← segment_diff_dir]
    abel
  have hline (i j : Fin 4) : ∃ t : ℝ, x j = t • dirVec (φ i j) + x i := by
    rcases lt_trichotomy i j with h | rfl | h
    · exact ⟨_, (hdir i j h).trans (add_comm ..)⟩
    · exact ⟨0, by simp⟩
    · refine ⟨-(dist (x j) (x i)),?_⟩
      rw [hsym i j, neg_smul]
      have he := hdir j i h
      calc
        x j = -(dist (x j) (x i) • dirVec (φ j i)) +
            (x j + dist (x j) (x i) • dirVec (φ j i)) := by abel
        _ = _ := by rw [← he]
  refine ⟨φ, hsym, hdir,?_⟩
  intro i j k hij hik hjk
  apply abs_pos.mpr
  intro hzero
  have hpar := parallel_of_sin_zero hzero
  obtain ⟨a, ha⟩ := hline i j
  obtain ⟨b, hb⟩ := hline i k
  apply hnc i j k hij hjk hik
  apply (collinear_iff_of_mem (Set.mem_insert (x i) {x j, x k})).mpr
  refine ⟨dirVec (φ i j),?_⟩
  intro q hq
  simp only [mem_insert_iff, mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨a, ha⟩
  · refine ⟨b * Real.cos (φ i k - φ i j),?_⟩
    rw [hpar, smul_smul] at hb
    exact hb

/-- Finite minima of strictly positive data remain strictly positive. -/
theorem positive_finite_lower {ι : Type*} [Finite ι] [Nonempty ι] (f : ι → ℝ)
    (hf : ∀ i, 0 < f i) : ∃ t : ℝ, 0 < t ∧ ∀ i, t ≤ f i := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image f Finset.univ_nonempty
  exact ⟨f i, hf i, fun j => hi j (Finset.mem_univ _)⟩

end OpaqueSets
