/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Algebra.Order.Floor.Semiring

/-! Enclosing the time window of a walk in whole layers (pl:3615–3618). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- A real time window of length at least one layer can be padded to whole layers,
staying within the original shell window and using at most two extra layers. -/
theorem joined_enclose_walk {L : ℕ} (hL : (0 : ℝ) < L) {i₀ R : ℤ} {l α : ℝ}
    (hLl : (L : ℝ) ≤ l) (hα : ((i₀ - R : ℤ) : ℝ) * L ≤ α)
    (hβ : α + l ≤ ((i₀ + R : ℤ) : ℝ) * L)
    {x y : Vertex 1} (π : (latticeGraph 1).Walk x y)
    (hπ : IsLayeredWalk L (i₀ - R) (i₀ + R) π)
    (hs : ∀ v ∈ π.support, α ≤ (v.1 : ℝ) ∧ (v.1 : ℝ) ≤ α + l) :
    ∃ a b : ℤ, -R ≤ a ∧ a < b ∧ b ≤ R ∧
      ((b : ℝ) - a) * L ≤ 3 * l ∧ IsLayeredWalk L (i₀ + a) (i₀ + b) π := by
  let a := ⌊α / L⌋
  let b := ⌈(α + l) / L⌉
  have ha : i₀ - R ≤ a := Int.le_floor.mpr ((le_div_iff₀ hL).mpr hα)
  have hb : b ≤ i₀ + R := Int.ceil_le.mpr ((div_le_iff₀ hL).mpr hβ)
  have ha₁ : (a : ℝ) * L ≤ α := (le_div_iff₀ hL).mp (Int.floor_le _)
  have hb₁ : α + l ≤ (b : ℝ) * L := (div_le_iff₀ hL).mp (Int.le_ceil _)
  have hab : a < b := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right (show (b : ℝ) ≤ a by exact_mod_cast h) hL.le
    linarith only [ha₁, hb₁, hh, hLl, hL]
  have ha₂ : α - L < (a : ℝ) * L := by
    have hh := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (α / L))
    linarith only [hh]
  have hb₂ : (b : ℝ) * L < α + l + L := by
    have hh := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one ((α + l) / L)) hL
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hL), one_mul] at hh
    exact hh
  refine ⟨a - i₀, b - i₀, by omega, by omega, by omega, ?_, ?_⟩
  · push_cast
    linarith only [ha₂, hb₂, hLl]
  · have hai : i₀ + (a - i₀) = a := by omega
    have hbi : i₀ + (b - i₀) = b := by omega
    rw [hai, hbi]
    refine ⟨fun d hd => ⟨(hπ.1 d hd).1, ?_, ?_⟩, hπ.2⟩
    all_goals
      have hLp : (0 : ℤ) < L := by exact_mod_cast hL
      have hu := hs d.fst (π.dart_fst_mem_support_of_mem_darts hd)
      have hv := hs d.snd (π.dart_snd_mem_support_of_mem_darts hd)
      have hau : a * (L : ℤ) ≤ d.fst.1 := by exact_mod_cast ha₁.trans hu.1
      have hav : a * (L : ℤ) ≤ d.snd.1 := by exact_mod_cast ha₁.trans hv.1
      have hbu : d.fst.1 ≤ b * (L : ℤ) := by exact_mod_cast hu.2.trans hb₁
      have hbv : d.snd.1 ≤ b * (L : ℤ) := by exact_mod_cast hv.2.trans hb₁
    · exact (Int.le_ediv_iff_mul_le hLp).mpr (le_min hau hav)
    · apply (Int.ediv_lt_iff_lt_mul hLp).mpr
      by_contra! hh
      have hu' := hbu.antisymm (hh.trans (min_le_left ..))
      have hv' := hbv.antisymm (hh.trans (min_le_right ..))
      apply (hπ.1 d hd).1
      change d.fst.1 = d.snd.1 ∧ (L : ℤ) ∣ min d.fst.1 d.snd.1
      rw [hu', hv', min_self]
      exact ⟨rfl, dvd_mul_left _ _⟩

end FPPCurvature
