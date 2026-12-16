/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Translate
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.OptionPricing
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Geometry
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Indices
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transferring the visit estimates for a glued walk to the original option pieces. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- A bound relative to the class minimum in the glued field implies the same bound
relative to every competitor with the same start, in the tilt slope units. -/
theorem repair_option_near_own_start {μ : PtNorm 1} {t tq : ℝ} {L d : ℕ} {pr : LayerProblem}
    {J : Cls} {ω aux : Config 1} {i : ℕ} {κ : OptionKind} {W : OptionWalk L d pr.m i κ}
    {v m τ : ℝ}
    (hv : optionValue μ t L d pr J ω aux W = (v : EReal))
    (hq : pr.q = deriv (slopeCost μ) tq) :
    let s := boolShift d κ.dispCut + boolShift d κ.dispNext
    let Ω := repairOptionField L t d i κ ω aux
    ∀ (π : (latticeGraph 1).Walk (cutSite L 0 W.y₀) (cutSite L pr.m (W.y₃ + s))),
    kernelCost μ t Ω π =
      kernelCost μ t ω W.pre + kernelCost μ t (κ.field L t d i ω aux) W.mid + kernelCost μ t ω
      W.post →
    levelMin μ t L pr J Ω = (m : EReal) →
    v ≤ m + (pr.q - deriv (slopeCost μ) t) * (s : ℝ) + τ →
    (∀ y : ℤ, continuation μ t L pr Ω 0 y =
      ⨅ (w : ℤ) (p : (latticeGraph 1).Walk (cutSite L 0 y) (cutSite L pr.m w))
          (_ : IsLayeredWalk L 0 pr.m p),
        ((kernelCost μ t Ω p : ℝ) : EReal) + ((-((pr.q - deriv (slopeCost μ) t) * w) : ℝ) : EReal))
        →
    ∀ (w : ℤ) (ρ : (latticeGraph 1).Walk (cutSite L 0 W.y₀) (cutSite L pr.m w)),
      IsLayeredWalk L 0 pr.m ρ →
      reducedCost μ tq (deriv (slopeCost μ) tq) Ω π ≤
        reducedCost μ tq (deriv (slopeCost μ) tq) Ω ρ + τ := by
  classical
  dsimp only
  intro π hπ hm hn hrep w ρ hρ
  let Ω := repairOptionField L t d i κ ω aux
  let s := boolShift d κ.dispCut + boolShift d κ.dispNext
  let δ := pr.q - deriv (slopeCost μ) t
  have hy := repair_option_start_mem hv
  have heq := (repair_option_value_eq_glue hy hπ).symm.trans hv
  rw [EReal.coe_eq_coe_iff] at heq
  have hcont : continuation μ t L pr Ω 0 W.y₀ ≤ ((kernelCost μ t Ω ρ - δ * w : ℝ) : EReal) := by
    rw [hrep]
    rw [show (kernelCost μ t Ω ρ - δ * w : ℝ) = kernelCost μ t Ω ρ + -(δ * w) by ring,
      EReal.coe_add]
    exact (iInf_le _ w).trans ((iInf_le _ ρ).trans (iInf_le _ hρ))
  have hmin : levelMin μ t L pr J Ω ≤
      ((pr.price J W.y₀ + δ * W.y₀ + (kernelCost μ t Ω ρ - δ * w) : ℝ) : EReal) := by
    unfold levelMin
    refine (iInf_le _ W.y₀).trans ?_
    simp only [arrival, ite_eq_left hy, EReal.coe_add]
    exact add_le_add_right hcont _
  rw [hm, EReal.coe_le_coe_iff] at hmin
  have h₁ := repair_tilted_cost_difference (t := t) (tq := tq) (μ := μ) Ω π
  have h₂ := repair_tilted_cost_difference (t := t) (tq := tq) (μ := μ) Ω ρ
  change _ ≤ m + δ * (s : ℝ) + τ at hn
  change pr.price J W.y₀ + δ * W.y₀ + kernelCost μ t Ω π - δ * (W.y₃ + s : ℤ) +
    δ * (s : ℝ) = v at heq
  dsimp only [δ] at hn heq hmin
  rw [hq] at hn heq hmin
  linarith only [hn, heq, hmin, h₁, h₂]

theorem repair_option_mid_motion {t tq : ℝ} {L d m i : ℕ} {κ : OptionKind}
    {W : OptionWalk L d m i κ} {s : ℤ}
    (hL : 1 ≤ L)
    (π : (latticeGraph 1).Walk (cutSite L 0 W.y₀) (cutSite L m s))
    (hy : walkCutHeight L i π = W.y₁)
    (hmid : ∀ z ∈ W.mid.support, z + vtx 0 (boolShift d κ.dispCut) ∈ π.support)
    {B : ℝ}
    (hvisit : ∀ z ∈ π.support, (i : ℤ) * L ≤ z.1 → z.1 ≤ ((i : ℤ) + 1) * L →
      |lineOffset tq 0 (z - cutSite L i (walkCutHeight L i π))| ≤ B) :
    ∀ z ∈ W.mid.support,
      |lineOffset t 0 (z - cutSite L i (W.y₁ - boolShift d κ.dispCut))| ≤ B + |tq - t| * L := by
  intro z hz
  let a := boolShift d κ.dispCut
  have hcols : (i : ℤ) * L ≤ z.1 ∧ z.1 ≤ ((i : ℤ) + 1) * L := by
    by_cases hnil : W.mid.Nil
    · have hl := W.mid.length_eq_zero_iff.mpr hnil
      have hh : (i : ℤ) * L = ((i : ℤ) + 1) * L := by
        exact congrArg Prod.fst (Walk.eq_of_length_eq_zero hl)
      have hL' : (0 : ℤ) < L := by omega
      nlinarith only [hh, hL']
    · exact compact_walk_columns hL W.mid W.mid_layered hnil z hz
  have hz' : (z + vtx 0 a).1 = z.1 := by simp only [Prod.fst_add, vtx, add_zero]
  have hv := hvisit _ (hmid z hz) (by rw [hz']; exact hcols.1) (by rw [hz']; exact hcols.2)
  rw [hy] at hv
  have hya : W.y₁ - a + a = W.y₁ := sub_add_cancel _ _
  rw [← hya, repair_shifted_offset] at hv
  have hcol : |((z - cutSite L i (W.y₁ - a)).1 : ℝ)| ≤ L := by
    change |((z.1 - (i : ℤ) * L : ℤ) : ℝ)| ≤ L
    rw [abs_of_nonneg (by exact_mod_cast sub_nonneg.mpr hcols.1)]
    exact_mod_cast (show z.1 - (i : ℤ) * L ≤ (L : ℤ) from by nlinarith only [hcols.2])
  exact repair_abs_lineOffset_le.trans (add_le_add hv
    (mul_le_mul_of_nonneg_left hcol (abs_nonneg _)))

/-- A start-line estimate gives an absolute height estimate once the time column is
restricted to the original interval. -/
theorem repair_height_of_full_visit {t R : ℝ} {y : ℤ} {L m : ℕ} {w : ℤ}
    (hL : 1 ≤ L) (hm : 0 < m)
    (π : (latticeGraph 1).Walk (cutSite L 0 y) (cutSite L m w))
    (hπ : IsLayeredWalk L 0 m π) (z : Vertex 1) (hz : z ∈ π.support)
    (hvisit : |lineOffset t y z| ≤ R) :
    |(z.2 0 : ℝ)| ≤ R + |(y : ℝ)| + |t| * (m * L) := by
  have hn : ¬π.Nil := by
    intro hnil
    have hh := congrArg Prod.fst (Walk.eq_of_length_eq_zero (Walk.length_eq_zero_iff.mpr hnil))
    change 0 * (L : ℤ) = m * (L : ℤ) at hh
    rw [zero_mul] at hh
    have hpos : (0 : ℤ) < m * (L : ℤ) := by positivity
    omega
  have hcols := compact_walk_columns hL π hπ hn z hz
  have hcols₀ : 0 ≤ (z.1 : ℝ) := by exact_mod_cast (show 0 ≤ z.1 by simpa only [zero_mul] using
  hcols.1)
  have hcols₁ : (z.1 : ℝ) ≤ (m : ℝ) * L := by exact_mod_cast hcols.2
  have heq : (z.2 0 : ℝ) = lineOffset t y z + y + t * z.1 := by unfold lineOffset; ring
  rw [heq]
  have hxy := abs_add_le (lineOffset t y z) (y : ℝ)
  have ht := abs_add_le (lineOffset t y z + y) (t * z.1)
  rw [abs_mul, abs_of_nonneg hcols₀] at ht
  exact ht.trans (add_le_add (hxy.trans (add_le_add_left hvisit _))
    (mul_le_mul_of_nonneg_left hcols₁ (abs_nonneg t)))

/-- The height budget of the glued walk bounds the original heights as well, at the
cost of one displacement. -/
theorem repair_option_height_bound {t : ℝ} {L d m i n : ℕ} {κ : OptionKind}
    {W : OptionWalk L d m i κ} {s : ℤ} (hL : 1 ≤ L) (hm : 0 < m)
    (hκ : κ.IsExtAdmissible n)
    (π : (latticeGraph 1).Walk (cutSite L 0 W.y₀) (cutSite L m s))
    (hπ : IsLayeredWalk L 0 m π)
    (hpre : ∀ z ∈ W.pre.support, z ∈ π.support)
    (hmid : ∀ z ∈ W.mid.support, z + vtx 0 (boolShift d κ.dispCut) ∈ π.support)
    (hpost : ∀ z ∈ W.post.support,
      z + vtx 0 (boolShift d κ.dispCut + boolShift d κ.dispNext) ∈ π.support)
    {B H : ℝ} (hvisit : ∀ z ∈ π.support, |lineOffset t W.y₀ z| ≤ B)
    (hbudget : B + |(W.y₀ : ℝ)| + |t| * (m * L) + d ≤ H) :
    (∀ z ∈ W.pre.support, |(z.2 0 : ℝ)| ≤ H) ∧
    (∀ z ∈ W.mid.support, |(z.2 0 : ℝ)| ≤ H) ∧
    (∀ z ∈ W.post.support, |(z.2 0 : ℝ)| ≤ H) := by
  have hh (z : Vertex 1) (hz : z ∈ π.support) :=
    repair_height_of_full_visit hL hm π hπ z hz (hvisit z hz)
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    exact (hh z (hpre z hz)).trans (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg d)) hbudget)
  · intro z hz
    exact (repair_translate_height_bound (z := z) (s := boolShift d κ.dispCut)).trans
      ((add_le_add (hh _ (hmid z hz)) (repair_abs_boolShift_le κ.dispCut)).trans hbudget)
  · intro z hz
    exact (repair_translate_height_bound (z := z) (s := boolShift d κ.dispCut + boolShift d
    κ.dispNext)).trans
      ((add_le_add (hh _ (hpost z hz)) (repair_abs_kind_shift_le hκ)).trans hbudget)

end FPPCurvature
