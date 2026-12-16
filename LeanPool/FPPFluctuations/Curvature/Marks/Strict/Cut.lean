/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
import LeanPool.FPPFluctuations.Curvature.Identity.Labels.Monotone
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic.Linarith

/-! Strict comparisons, integer cutoffs, and truncation in the modified layer. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Under the strict comparison condition in CM-STRICT, cut zero is excluded by a
height outside both finite start groups. -/
theorem strict_cut_pos {μ : PtNorm 1} {t : ℝ} {L i : ℕ} {pr : LayerProblem} {ω : Config 1}
    {b : ℝ} (h : ∀ y : ℤ, arrival μ t L pr .A ω i y ≠ arrival μ t L pr .B ω i y + (b : EReal)) :
    1 ≤ i := by
  by_contra! hi
  have hi₀ : i = 0 := by omega
  classical
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (pr.grp .A ∪ pr.grp .B)
  have hA : y ∉ pr.grp .A := fun hyA => hy (Finset.mem_union_left _ hyA)
  have hB : y ∉ pr.grp .B := fun hyB => hy (Finset.mem_union_right _ hyB)
  exact h y (by simp only [hi₀, arrival, ite_eq_right hA, ite_eq_right hB, EReal.top_add_coe])

/-- An extended-real cutoff for integer heights is infinite or attained at an integer. -/
theorem strict_cutoff_cases {μ : PtNorm 1} {t : ℝ} {L i : ℕ} {pr : LayerProblem}
    {ω : Config 1} {b : ℝ} (hi : 1 ≤ i)
    (hlabel : ∀ y : ℤ, LabelOne μ t L pr ω i b y ↔
      ((y : ℝ) : EReal) ≤ cutoff μ t L pr ω i b) :
    cutoff μ t L pr ω i b = ⊤ ∨ cutoff μ t L pr ω i b = ⊥ ∨
      ∃ z : ℤ, cutoff μ t L pr ω i b = ((z : ℝ) : EReal) := by
  classical
  by_cases hbot : ∃ y : ℤ, LabelOne μ t L pr ω i b y
  · by_cases htop : ∃ y : ℤ, ¬LabelOne μ t L pr ω i b y
    · obtain ⟨w, hw⟩ := htop
      have hw' : ∀ y : ℤ, LabelOne μ t L pr ω i b y → y ≤ w := by
        intro y hy
        have hle := (hlabel y).mp hy
        have hlt := lt_of_not_ge (fun h => hw ((hlabel w).mpr h))
        exact_mod_cast (EReal.coe_lt_coe_iff.mp (hle.trans_lt hlt)).le
      obtain ⟨z, hz, hmax⟩ := Int.exists_greatest_of_bdd ⟨w, hw'⟩ hbot
      refine Or.inr (Or.inr ⟨z, le_antisymm ?_ ((hlabel z).mp hz)⟩)
      simp only [cutoff, ite_eq_right (show i ≠ 0 by omega)]
      apply sSup_le
      rintro _ ⟨y, hy, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (by exact_mod_cast hmax y hy)
    · apply Or.inl
      by_contra hne
      obtain ⟨y, hy⟩ := exists_int_gt (cutoff μ t L pr ω i b).toReal
      by_cases hbottom : cutoff μ t L pr ω i b = ⊥
      · obtain ⟨w, hw⟩ := hbot
        have hb := (hlabel w).mp hw
        rw [hbottom] at hb
        exact EReal.coe_ne_bot _ (le_bot_iff.mp hb)
      · have hc := EReal.coe_toReal hne hbottom
        have hlt : cutoff μ t L pr ω i b < ((y : ℝ) : EReal) :=
          hc ▸ EReal.coe_lt_coe_iff.mpr hy
        exact htop ⟨y, fun h => hlt.not_ge ((hlabel y).mp h)⟩
  · refine Or.inr (Or.inl (le_bot_iff.mp ?_))
    simp only [cutoff, ite_eq_right (show i ≠ 0 by omega)]
    apply sSup_le
    rintro _ ⟨y, hy, _⟩
    exact (hbot ⟨y, hy⟩).elim

/-- For the extended options, truncating a cutoff leaves an admissible modified layer. -/
theorem strict_truncCut_admissible {n : ℕ} {z : EReal} (disp : Bool)
    (hz : z = ⊤ ∨ z = ⊥ ∨ ∃ y : ℤ, z = ((y : ℝ) : EReal)) :
    (⟨some (truncCut n z), disp, false⟩ : OptionKind).IsExtAdmissible n := by
  refine Or.inr ⟨truncCut n z, rfl, rfl, ?_⟩
  unfold truncCut
  split
  · exact Or.inl rfl
  split
  · exact Or.inr (Or.inl rfl)
  rename_i hhi hlo
  rcases hz with rfl | rfl | ⟨y, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · refine Or.inr (Or.inr ⟨y, abs_le.mpr ⟨?_, ?_⟩, rfl⟩)
    · exact EReal.coe_le_coe_iff.mp (le_of_not_gt hlo)
    · exact EReal.coe_le_coe_iff.mp (le_of_not_gt hhi)

/-- An ordered pair of opposite labels traps the cutoff between their heights. -/
theorem strict_cutoff_between {z : EReal} {y w : ℤ}
    (hy : ((y : ℝ) : EReal) ≤ z) (hw : z < ((w : ℝ) : EReal))
    (hz : z = ⊤ ∨ z = ⊥ ∨ ∃ j : ℤ, z = ((j : ℝ) : EReal)) :
    ∃ j : ℤ, z = ((j : ℝ) : EReal) ∧ y ≤ j ∧ j < w := by
  rcases hz with rfl | rfl | ⟨j, rfl⟩
  · exact (not_top_lt hw).elim
  · exact (EReal.coe_ne_bot _ (le_bot_iff.mp hy)).elim
  · exact ⟨j, rfl, by exact_mod_cast EReal.coe_le_coe_iff.mp hy,
      by exact_mod_cast EReal.coe_lt_coe_iff.mp hw⟩

end FPPCurvature
