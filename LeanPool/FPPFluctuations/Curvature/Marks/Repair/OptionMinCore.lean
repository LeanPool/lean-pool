/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Repair.OptionFamily
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.OrdinaryOption
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.OptionCompare
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.OptionLower
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.OptionPricing
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.RepairedCrossing
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Replace
import Mathlib.Tactic.Linarith

/-! Two comparisons between an ordinary minimum and an option minimum. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

theorem repair_optionMin_upper {μ : PtNorm 1} {t : ℝ} {L d n : ℕ} {pr : LayerProblem}
    {ω aux : Config 1} {J : Cls} {i : ℕ} {κ : OptionKind}
    {q v E H R : ℝ} (hi : i < pr.m) (hκ : κ.IsExtAdmissible n)
    (hH : 0 ≤ H) (hd : (d : ℝ) ≤ H) (hq : 0 < q)
    (W : OptionWalk L d pr.m i repairOrdinaryKind)
    (hv : optionValue μ t L d pr J ω aux W = (v : EReal))
    (hpre : ∀ z ∈ W.pre.support, |(z.2 0 : ℝ)| ≤ H)
    (hmotion : ∀ z ∈ W.mid.support,
      |lineOffset t 0 (z - cutSite L i (W.y₁ - boolShift d repairOrdinaryKind.dispCut))| + d ≤ R)
    (hcross : ∀ η : OptionKind, η.IsExtAdmissible n →
      ∀ y w : ℤ, |(y : ℝ)| ≤ 3 * H → |(w : ℝ) - y - t * L| ≤ R →
        ((-E : ℝ) : EReal) ≤ layerKernel μ t L i (η.field L t d i ω aux) y w ∧
        layerKernel μ t L i (η.field L t d i ω aux) y w ≤ (E : EReal))
    (hrep : ∀ y w : ℤ, optionMin μ t L d pr J ω aux i κ y w =
      ⨅ (V : OptionWalk L d pr.m i κ) (_ : V.y₁ = y ∧ V.y₂ = w), optionValue μ t L d pr J ω aux V) :
    (⨅ (y : ℤ) (w : ℤ), optionMin μ t L d pr J ω aux i κ y w) ≤ ((v + 2 * E + q : ℝ) : EReal) := by
  have hmid := hmotion _ W.mid.end_mem_support
  rw [repair_lineOffset_crossing] at hmid
  change |(W.y₂ : ℝ) - (W.y₁ - 0 : ℤ) - t * L| + d ≤ R at hmid
  rw [sub_zero] at hmid
  have hmid₀ : |(W.y₂ : ℝ) - W.y₁ - t * L| ≤ R :=
    (le_add_of_nonneg_right (Nat.cast_nonneg d)).trans hmid
  have hstart : |(W.y₁ : ℝ)| ≤ H := hpre _ W.pre.end_mem_support
  have hstart' : |((W.y₁ - boolShift d κ.dispCut : ℤ) : ℝ)| ≤ 3 * H := calc
    _ ≤ |(W.y₁ : ℝ)| + |(boolShift d κ.dispCut : ℝ)| := by
      rw [Int.cast_sub]
      have h := abs_sub_le (W.y₁ : ℝ) 0 (boolShift d κ.dispCut : ℝ)
      simpa only [sub_zero, zero_sub, abs_neg] using h
    _ ≤ H + H := add_le_add hstart ((repair_abs_boolShift_le κ.dispCut).trans hd)
    _ ≤ _ := by linarith
  have hshift := (repair_crossing_offsets (t := t) (L := L) (d := d) hκ W.y₁ W.y₂).2.trans hmid
  have hhi : layerKernel μ t L i (κ.field L t d i ω aux) (W.y₁ - boolShift d κ.dispCut)
      (W.y₂ + boolShift d κ.dispNext) ≤ (E : EReal) :=
    (hcross κ hκ _ _ hstart' (by simpa only [Int.cast_add, Int.cast_sub] using hshift)).2
  have hlo := (hcross repairOrdinaryKind (repair_ordinaryKind_admissible n) W.y₁ W.y₂
    (hstart.trans (by linarith)) hmid₀).1
  rw [repair_ordinaryKind_field] at hlo
  obtain ⟨V, hV⟩ := repair_change_ordinaryOption hi hv hq hlo hhi
  rw [repair_iInf_optionWalk hrep]
  exact (iInf_le _ V).trans hV

theorem repair_optionMin_lower {μ : PtNorm 1} {t : ℝ} {L d n : ℕ} {pr : LayerProblem}
    {ω aux : Config 1} {J : Cls} {i : ℕ} {κ : OptionKind}
    {q v m E H R : ℝ} (hi : i < pr.m) (hκ : κ.IsExtAdmissible n)
    (hH : 0 ≤ H) (hq : 0 < q)
    (hM : levelMin μ t L pr J ω = (m : EReal))
    (hV : (⨅ (y : ℤ) (w : ℤ), optionMin μ t L d pr J ω aux i κ y w) = (v : EReal))
    (hrep : ∀ y w : ℤ, optionMin μ t L d pr J ω aux i κ y w =
      ⨅ (V : OptionWalk L d pr.m i κ) (_ : V.y₁ = y ∧ V.y₂ = w), optionValue μ t L d pr J ω aux V)
    (hcont : ∀ y : ℤ, continuation μ t L pr ω 0 y =
      ⨅ (w : ℤ) (p : (latticeGraph 1).Walk (cutSite L 0 y) (cutSite L pr.m w))
          (_ : IsLayeredWalk L 0 pr.m p),
        ((kernelCost μ t ω p : ℝ) : EReal) + ((-((pr.q - deriv (slopeCost μ) t) * w) : ℝ) : EReal))
    (hgeom : ∀ (W : OptionWalk L d pr.m i κ) (u : ℝ),
      optionValue μ t L d pr J ω aux W = (u : EReal) → u ≤ v + q →
      (∀ z ∈ W.pre.support, |(z.2 0 : ℝ)| ≤ H) ∧
      (∀ z ∈ W.mid.support, |(z.2 0 : ℝ)| ≤ H) ∧
      (∀ z ∈ W.mid.support,
        |lineOffset t 0 (z - cutSite L i (W.y₁ - boolShift d κ.dispCut))| + d ≤ R))
    (hcross : ∀ η : OptionKind, η.IsExtAdmissible n →
      ∀ y w : ℤ, |(y : ℝ)| ≤ 3 * H → |(w : ℝ) - y - t * L| ≤ R →
        ((-E : ℝ) : EReal) ≤ layerKernel μ t L i (η.field L t d i ω aux) y w ∧
        layerKernel μ t L i (η.field L t d i ω aux) y w ≤ (E : EReal)) :
    m ≤ v + 2 * E + 2 * q := by
  have hex : (⨅ W : OptionWalk L d pr.m i κ, optionValue μ t L d pr J ω aux W) <
      ((v + q : ℝ) : EReal) := by
    rw [← repair_iInf_optionWalk hrep, hV, EReal.coe_lt_coe_iff]
    linarith
  obtain ⟨W, hW⟩ := iInf_lt_iff.mp hex
  have htop : optionValue μ t L d pr J ω aux W ≠ ⊤ :=
    ne_top_of_lt (hW.trans (EReal.coe_lt_top _))
  have hbot : optionValue μ t L d pr J ω aux W ≠ ⊥ := by
    have hh := iInf_le (fun W : OptionWalk L d pr.m i κ => optionValue μ t L d pr J ω aux W) W
    rw [← repair_iInf_optionWalk hrep, hV] at hh
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot v) hh
  let u := (optionValue μ t L d pr J ω aux W).toReal
  have hu : optionValue μ t L d pr J ω aux W = (u : EReal) := (EReal.coe_toReal htop hbot).symm
  have hnear : u ≤ v + q := EReal.coe_le_coe_iff.mp ((hu ▸ hW).le)
  obtain ⟨hpre, hmid, hmotion⟩ := hgeom W u hu hnear
  have hmotion' : ∀ z ∈ W.mid.support,
      |lineOffset t 0 (z - cutSite L i (W.y₁ - boolShift d κ.dispCut))| ≤ R - d := by
    intro z hz
    exact le_sub_iff_add_le.mpr (hmotion z hz)
  obtain ⟨hy, hy', hw, hw'⟩ := repair_middle_endpoints hκ W hpre hmid hmotion'
  have hw₀ : |(W.y₂ : ℝ) - (W.y₁ - boolShift d κ.dispCut : ℤ) - t * L| ≤ R :=
    hw.trans (sub_le_self _ (Nat.cast_nonneg d))
  have hw₁ : |((W.y₂ - boolShift d κ.dispNext : ℤ) : ℝ) - W.y₁ - t * L| ≤ R := by
    simpa only [sub_add_cancel] using hw'
  have hl := (hcross κ hκ _ _ (hy'.trans (by linarith)) hw₀).1
  have hh := (hcross repairOrdinaryKind (repair_ordinaryKind_admissible n) _ _
    (hy.trans (by linarith)) hw₁).2
  rw [repair_ordinaryKind_field] at hh
  obtain ⟨ρ, hρ, hρval⟩ := repair_replace_middle hu hq hl hh
  have hlower := (repair_levelMin_le_replacement hi W (hcont W.y₀) ρ hρ).trans hρval
  rw [hM, EReal.coe_le_coe_iff] at hlower
  linarith only [hlower, hnear]

end FPPCurvature
