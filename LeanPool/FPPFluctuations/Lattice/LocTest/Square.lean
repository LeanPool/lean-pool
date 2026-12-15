/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.LocTest.Defs
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Infimum inequalities and the path-length certificate that localizes free passage times. -/

public section

open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

theorem squareTime_le_walkCost {Cs R : ℝ} {p : Vertex 1} {N : ℤ} {strip : Bool}
    (ω : Config 1) {x y : Vertex 1} (γ : (latticeGraph 1).Walk x y)
    (hs : ∀ z ∈ γ.support, InTestSquare Cs p R z) (ht : strip = true → IsStripWalk 0 N γ) :
    squareTime Cs p R N strip ω x y ≤ walkCost ω γ :=
  iInf₂_le γ ⟨hs, ht⟩

theorem passageTime_le_squareTime (Cs : ℝ) (p : Vertex 1) (R : ℝ) (N : ℤ)
    (strip : Bool) (ω : Config 1) (x y : Vertex 1) :
    (passageTime ω x y : ℝ≥0∞) ≤ squareTime Cs p R N strip ω x y :=
  le_iInf₂ fun γ _ => ENNReal.coe_le_coe.mpr (passageTime_le_walkCost ω γ)

theorem stripTime_le_squareTime (Cs : ℝ) (p : Vertex 1) (R : ℝ) (N : ℤ)
    (ω : Config 1) (x y : Vertex 1) :
    stripTime 0 N ω x y ≤ squareTime Cs p R N true ω x y :=
  le_iInf₂ fun γ hγ => stripTime_le_walkCost 0 N ω γ (hγ.2 rfl)

theorem squareTime_strip_triangle (Cs : ℝ) (p : Vertex 1) (R : ℝ) (N : ℤ)
    (ω : Config 1) (x y z : Vertex 1) :
    squareTime Cs p R N true ω x z ≤
      squareTime Cs p R N true ω x y + squareTime Cs p R N true ω y z := by
  refine ENNReal.le_iInf₂_add_iInf₂ fun γ hγ δ hδ => ?_
  rw [← ENNReal.coe_add, ← walkCost_append]
  exact squareTime_le_walkCost ω (γ.append δ)
    (fun u hu => by
      rw [Walk.mem_support_append_iff] at hu
      exact hu.elim (hγ.1 u) (hδ.1 u))
    (fun _ => IsStripWalk.append (hγ.2 rfl) (hδ.2 rfl))

theorem locTest_norm_support_le_length {x y z : Vertex 1} (γ : (latticeGraph 1).Walk x y)
    (hz : z ∈ γ.support) : ‖point z - point x‖ ≤ (γ.length : ℝ) := by
  have hd := norm_point_sub_le_length (γ.takeUntil z hz)
  rw [norm_sub_rev] at hd
  exact hd.trans (by exact_mod_cast γ.length_takeUntil_le_length hz)

theorem locTest_support_in_square {Cs R : ℝ} {p x y : Vertex 1}
    (hx : ‖point x - point p‖ ≤ 2 * R) (γ : (latticeGraph 1).Walk x y)
    (hγ : (γ.length : ℝ) + 2 * R ≤ Cs * R) :
    ∀ z ∈ γ.support, InTestSquare Cs p R z := by
  intro z hz
  have hn := (norm_sub_le_norm_sub_add_norm_sub (point z) (point x) (point p)).trans
    ((add_le_add (locTest_norm_support_le_length γ hz) hx).trans hγ)
  have h₁ := (stripCompare_abs_fst_le_norm (point z - point p)).trans hn
  have h₂ := (stripCompare_abs_snd_le_norm (point z - point p)).trans hn
  change |(z.1 : ℝ) - (p.1 : ℝ)| ≤ Cs * R at h₁
  change |(z.2 0 : ℝ) - (p.2 0 : ℝ)| ≤ Cs * R at h₂
  exact ⟨by simpa only [Int.cast_sub] using h₁, by simpa only [Int.cast_sub] using h₂⟩

theorem locTest_real_walkCost_take_le {x y : Vertex 1} (ω : Config 1)
    (γ : (latticeGraph 1).Walk x y) (m : ℕ) :
    (walkCost ω (γ.take m) : ℝ) ≤ walkCost ω γ := by
  have h := walkCost_append ω (γ.take m) (γ.drop m)
  rw [Walk.append_take_drop_eq] at h
  have h' := congrArg NNReal.toReal h
  rw [NNReal.coe_add] at h'
  linarith only [h', NNReal.coe_nonneg (walkCost ω (γ.drop m))]

/-- Every path with cost below the certified prefix cutoff fits inside the square. -/
theorem locTest_path_inside_of_cheap {Cs R s c₁ : ℝ} {p x y : Vertex 1} {ω : Config 1}
    (hx : ‖point x - point p‖ ≤ 2 * R) {m : ℕ} (hm₁ : s ≤ m)
    (hm₂ : (m : ℝ) + 2 * R ≤ Cs * R)
    (hcheap : ∀ (z : Vertex 1) (γ : (latticeGraph 1).Walk x z),
      γ.IsPath → (∀ w ∈ γ.support, InTestSquare Cs p R w) → s ≤ γ.length →
        c₁ * γ.length < walkCost ω γ)
    (γ : (latticeGraph 1).Walk x y) (hpath : γ.IsPath)
    (hcost : (walkCost ω γ : ℝ) ≤ c₁ * m) :
    ∀ z ∈ γ.support, InTestSquare Cs p R z := by
  have hl : γ.length ≤ m := by
    by_contra! h
    have hlen : (γ.take m).length = m := by rw [Walk.take_length, min_eq_left h.le]
    have hs := locTest_support_in_square hx (γ.take m) (by rwa [hlen])
    have hh := hcheap _ (γ.take m) (hpath.take m) hs (by rwa [hlen])
    rw [hlen] at hh
    exact (hh.trans_le ((locTest_real_walkCost_take_le ω γ m).trans hcost)).false
  have hl' : (γ.length : ℝ) ≤ m := by exact_mod_cast hl
  exact locTest_support_in_square hx γ ((add_le_add hl' (le_refl _)).trans hm₂)

theorem locTest_squareTime_eq_passageTime {Cs R s c₁ : ℝ} {p x y : Vertex 1} {ω : Config 1}
    (N : ℤ) (hx : ‖point x - point p‖ ≤ 2 * R) {m : ℕ} (hm₁ : s ≤ m)
    (hm₂ : (m : ℝ) + 2 * R ≤ Cs * R)
    (hcheap : ∀ (z : Vertex 1) (γ : (latticeGraph 1).Walk x z),
      γ.IsPath → (∀ w ∈ γ.support, InTestSquare Cs p R w) → s ≤ γ.length →
        c₁ * γ.length < walkCost ω γ)
    (hcost : (passageTime ω x y : ℝ) < c₁ * m) :
    squareTime Cs p R N false ω x y = passageTime ω x y := by
  refine le_antisymm ?_ (passageTime_le_squareTime Cs p R N false ω x y)
  by_contra! hh
  have hk : (passageTime ω x y : ℝ≥0∞) <
      min (squareTime Cs p R N false ω x y) (ENNReal.ofReal (c₁ * m)) := by
    refine lt_min hh ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (NNReal.coe_nonneg _) hcost)).2 hcost
  obtain ⟨t, ht₁, ht₂⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hk
  have ht₁' : passageTime ω x y < t := ENNReal.coe_lt_coe.mp ht₁
  obtain ⟨γ, hγ⟩ := exists_walkCost_lt ω x y (tsub_pos_of_lt ht₁')
  rw [add_tsub_cancel_of_le ht₁'.le] at hγ
  have hcheap' : (walkCost ω γ.bypass : ℝ) ≤ c₁ * m := by
    have ht := ht₂.trans_le (min_le_right _ _)
    have hc : 0 ≤ c₁ * m := (NNReal.coe_nonneg _).trans hcost.le
    have ht' := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht.le
    rw [ENNReal.coe_toReal, ENNReal.toReal_ofReal hc] at ht'
    exact le_trans (NNReal.coe_le_coe.mpr ((walkCost_bypass_le ω γ).trans hγ.le)) ht'
  have hs := locTest_path_inside_of_cheap hx hm₁ hm₂ hcheap γ.bypass γ.bypass_isPath hcheap'
  exact (ht₂.trans_le (min_le_left _ _)).not_ge
    ((squareTime_le_walkCost ω γ.bypass hs (by simp)).trans
      (ENNReal.coe_le_coe.mpr ((walkCost_bypass_le ω γ).trans hγ.le)))

end FPPLattice
