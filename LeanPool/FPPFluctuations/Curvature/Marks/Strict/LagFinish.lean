/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Strict.Values
import LeanPool.FPPFluctuations.Curvature.Marks.Strict.Reroute
import LeanPool.FPPFluctuations.Curvature.Marks.Strict.LagBounds
import LeanPool.FPPFluctuations.Curvature.Marks.Strict.Exchange
import Mathlib.Tactic.Linarith

/-! The cutoff rerouting estimates and prefix disjointness on a fixed sample. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- A repaired ordinary competitor near the cutoff yields both bounds at the strict labels
after rerouting its adjacent layers. -/
theorem strict_competitors_of_repaired {μ : PtNorm 1} {t R T E S M B V I O : ℝ} {L d j : ℕ}
    {pr : LayerProblem} {ω : RSample} {b : ℝ} {z : ℤ} (J : Cls) (hj : j + 1 < pr.m)
    (W : OptionWalk L d pr.m (j + 1) ⟨none, false, false⟩)
    (hnear : |(W.y₁ : ℝ) - z| ≤ T - 1) (hz : |(z : ℝ)| ≤ S - 1)
    (hA : LabelOne μ t L pr (primaryField ω) (j + 1) b z)
    (hB : ¬LabelOne μ t L pr (primaryField ω) (j + 1) b (z + 1))
    (hV : lagMin μ t L pr (primaryField ω) b = (V : EReal))
    (hprice : optionValue μ t L d pr J (primaryField ω) (auxField ω) W ≤ ((M + B : ℝ) : EReal))
    (hcost : M + B + strictCharge b J ≤ V + I)
    (hbudget : I + 4 * E ≤ O)
    (hcontrol : ∀ c : ℕ, c < pr.m →
      ∀ U : OptionWalk L d pr.m c ⟨none, false, false⟩,
      optionValue μ t L d pr J (primaryField ω) (auxField ω) U ≤ ((M + B : ℝ) : EReal) →
      |(U.y₁ : ℝ)| ≤ S ∧ |(U.y₂ : ℝ) - U.y₁ - t * L| ≤ R)
    (hkernel : ∀ c : ℕ, c < pr.m → ∀ y w : ℤ, |(y : ℝ)| ≤ S →
      |(w : ℝ) - y - t * L| ≤ R + T →
      ((-E : ℝ) : EReal) ≤ layerKernel μ t L c (primaryField ω) y w ∧
        layerKernel μ t L c (primaryField ω) y w ≤ (E : EReal)) :
    arrival μ t L pr .A (primaryField ω) (j + 1) z + continuation μ t L pr (primaryField ω) (j + 1)
    z ≤
        lagMin μ t L pr (primaryField ω) b + (O : EReal) ∧
      arrival μ t L pr .B (primaryField ω) (j + 1) (z + 1) +
        continuation μ t L pr (primaryField ω) (j + 1) (z + 1) + (b : EReal) ≤
          lagMin μ t L pr (primaryField ω) b + (O : EReal) := by
  let ξ := primaryField ω
  have hcut (z' : ℤ) (hz' : |(z' : ℝ)| ≤ S) (hd : |(W.y₁ : ℝ) - z'| ≤ T) :
      classMin μ t L pr ξ (j + 1) b z' + continuation μ t L pr ξ (j + 1) z' ≤
        lagMin μ t L pr ξ b + (O : EReal) := by
    refine (strict_reroute_ordinary_option J hj W hd hz'
      (fun c hc U h => hcontrol c hc U (h.trans_le hprice)) hkernel).trans ?_
    have h := add_le_add (add_le_add hprice (le_refl (strictCharge b J : EReal)))
      (le_refl ((4 * E : ℝ) : EReal))
    rw [hV, ← EReal.coe_add]
    rw [← EReal.coe_add, ← EReal.coe_add] at h
    exact h.trans (EReal.coe_le_coe_iff.mpr (by linarith only [hcost, hbudget]))
  have hnear' : |(W.y₁ : ℝ) - ((z + 1 : ℤ) : ℝ)| ≤ T := by
    rw [Int.cast_add, Int.cast_one]
    obtain ⟨hl, hh⟩ := abs_le.mp hnear
    exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hh]⟩
  have hz' : |((z + 1 : ℤ) : ℝ)| ≤ S := by
    rw [Int.cast_add, Int.cast_one]
    obtain ⟨hl, hh⟩ := abs_le.mp hz
    exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hh]⟩
  have hfirst := hcut z (hz.trans (by linarith)) (hnear.trans (by linarith))
  have hsecond := hcut (z + 1) hz' hnear'
  rw [strict_classMin_eq_charge (by omega)] at hfirst hsecond
  have hAl : LabelOne μ t L pr ξ (j + 1) b z := hA
  simp only [strictLabelClass, hAl, ite_true, strictCharge, EReal.coe_zero, add_zero] at hfirst
  have hBl : ¬LabelOne μ t L pr ξ (j + 1) b (z + 1) := hB
  simp only [strictLabelClass, hBl, ite_false, strictCharge] at hsecond
  rw [add_right_comm] at hsecond
  exact ⟨hfirst, hsecond⟩

/-- For a finite strict cutoff, the two class competitors give m:lag and disjointness. -/
theorem strict_lag_and_disjoint_of_competitors {μ : PtNorm 1} {t E MA MB : ℝ} {L i : ℕ}
    {pr : LayerProblem} {ω : Config 1} {b : ℝ} {z : ℤ} (hi : 1 ≤ i)
    (hcut : cutoff μ t L pr ω i b = ((z : ℝ) : EReal))
    (hlabel : ∀ y : ℤ, LabelOne μ t L pr ω i b y ↔ ((y : ℝ) : EReal) ≤ cutoff μ t L pr ω i b)
    (hfin : ∀ (J : Cls) (y : ℤ), arrival μ t L pr J ω i y ≠ ⊥ ∧ arrival μ t L pr J ω i y ≠ ⊤)
    (hMA : levelMin μ t L pr .A ω = (MA : EReal))
    (hMB : levelMin μ t L pr .B ω = (MB : EReal))
    (hlevel : ∀ J : Cls, levelMin μ t L pr J ω =
      ⨅ y : ℤ, arrival μ t L pr J ω i y + continuation μ t L pr ω i y)
    (hAhi : arrival μ t L pr .A ω i z + continuation μ t L pr ω i z ≤ lagMin μ t L pr ω b + (E :
    EReal))
    (hBhi : arrival μ t L pr .B ω i (z + 1) + continuation μ t L pr ω i (z + 1) + (b : EReal) ≤
      lagMin μ t L pr ω b + (E : EReal)) :
    |b - levelGap μ t L pr ω| ≤ E ∧
      arrival μ t L pr .A ω i z + continuation μ t L pr ω i z ≤ levelMin μ t L pr .A ω + (E : EReal)
      ∧
      arrival μ t L pr .B ω i (z + 1) + continuation μ t L pr ω i (z + 1) ≤
        levelMin μ t L pr .B ω + (E : EReal) ∧
      ∀ (a a' : ℤ) (πA : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L i z))
        (πB : (latticeGraph 1).Walk (cutSite L 0 a') (cutSite L i (z + 1))),
        IsLayeredWalk L 0 i πA → IsLayeredWalk L 0 i πB →
        arrival μ t L pr .A ω 0 a + (kernelCost μ t ω πA : EReal) = arrival μ t L pr .A ω i z →
        arrival μ t L pr .B ω 0 a' + (kernelCost μ t ω πB : EReal) = arrival μ t L pr .B ω i (z + 1)
        →
        ∀ e ∈ πA.edges, e ∉ πB.edges := by
  have hlo (J : Cls) (y : ℤ) : levelMin μ t L pr J ω ≤
      arrival μ t L pr J ω i y + continuation μ t L pr ω i y := by
    rw [hlevel J]
    exact iInf_le _ y
  obtain ⟨hb, ha, hc⟩ :=
    strict_lag_bounds_of_competitors hMA hMB (hlo .A z) (hlo .B (z + 1)) hAhi hBhi
  have hpos : i ≠ 0 := by omega
  have hz : LabelOne μ t L pr ω i b z := (hlabel z).mpr (hcut ▸ le_rfl)
  have hz' : ¬LabelOne μ t L pr ω i b (z + 1) := by
    intro h
    have hh := (hlabel (z + 1)).mp h
    rw [hcut, EReal.coe_le_coe_iff] at hh
    push_cast at hh
    linarith only [hh]
  refine ⟨hb, ha, hc, fun a a' πA πB => strict_prefixes_edge_disjoint μ t L i pr ω b hfin
    (hz.resolve_left (fun h => hpos h.1)).2 ?_ πA πB⟩
  exact le_of_not_gt (fun h => hz' (Or.inr ⟨hpos, h⟩))

end FPPCurvature
