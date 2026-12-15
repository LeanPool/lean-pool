/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkEstimates
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.OptionPricing
import LeanPool.FPPFluctuations.Curvature.Marks.Late.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
public import LeanPool.FPPFluctuations.Curvature.Marks.Repair.OptionFamily

/-! Ordinary representatives of options and the coordinates of their visits. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

theorem good_admissible_extended {n d : ℕ} {a : ℤ} {κ : OptionKind}
    (hd : (d : ℝ) ≤ (n : ℝ) ^ 3 / 2) (ha : |(a * d : ℝ)| ≤ (n : ℝ) ^ 3 / 2)
    (hκ : κ.IsAdmissible (siteCell d a)) : κ.IsExtAdmissible n := by
  rcases hκ with h | ⟨z, hz, he, hj⟩
  · exact Or.inl h
  · refine Or.inr ⟨_, he, hj, Or.inr (Or.inr ⟨z, ?_, rfl⟩)⟩
    simp only [siteCell, Finset.mem_Ico, add_mul, one_mul] at hz
    have hlo : (a : ℝ) * d ≤ z := by exact_mod_cast hz.1
    have hhi : (z : ℝ) ≤ (a : ℝ) * d + d := by exact_mod_cast hz.2.le
    obtain ⟨hl, hh⟩ := abs_le.mp ha
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem good_replacement_walk {μ : PtNorm 1} {t : ℝ} {L d : ℕ} {pr : LayerProblem}
    {ω : Config 1} {J : Cls} {i : ℕ} {κ : OptionKind} (hL : 1 ≤ L) (hi : i < pr.m)
    (W : OptionWalk L d pr.m i κ)
    (ρ : (latticeGraph 1).Walk (cutSite L i W.y₁)
      (cutSite L (i + 1) (W.y₂ - boolShift d κ.dispNext)))
    (hρ : IsLayeredWalk L i (i + 1) ρ) :
    ∃ V : FullWalk L pr.m, V.y₀ = W.y₀ ∧ walkCutHeight L i V.walk = W.y₁ ∧
      (∀ z ∈ W.pre.support ++ W.post.support, z ∈ V.walk.support) ∧
      fullValue μ t L pr J ω V = arrival μ t L pr J ω 0 W.y₀ +
        ((kernelCost μ t ω W.pre + kernelCost μ t ω ρ + kernelCost μ t ω W.post -
          (pr.q - deriv (slopeCost μ) t) * W.y₃ : ℝ) : EReal) := by
  have hmid : IsLayeredWalk L (i : ℤ) ((i + 1 : ℕ) : ℤ) ρ := by
    simpa only [Nat.cast_add, Nat.cast_one] using hρ
  have hpost : IsLayeredWalk L ((i + 1 : ℕ) : ℤ) pr.m W.post := by
    simpa only [Nat.cast_add, Nat.cast_one] using W.post_layered
  have htail := hmid.append (by omega) (by omega) hpost
  let V : FullWalk L pr.m := ⟨W.y₀, W.y₃, W.pre.append (ρ.append W.post),
    W.pre_layered.append (by omega) (by omega) htail⟩
  refine ⟨V, rfl, walkCutHeight_eq_of_append hL _ _ W.pre_layered htail, ?_, ?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact (Walk.mem_support_append_iff _ _).mpr (Or.inl hz)
    · exact (Walk.mem_support_append_iff _ _).mpr (Or.inr
        ((Walk.mem_support_append_iff _ _).mpr (Or.inr hz)))
  · simp only [fullValue, V, repair_kernelCost_append, add_assoc]
    rw [← EReal.coe_add]
    congr 2

theorem good_scaled_cut {μ : PtNorm 1} {t r H : ℝ} {L d : ℕ} {o : Site}
    (hr : 0 < r) (y : ℤ) (hy : |((y - o.2 * (d : ℤ) : ℤ) : ℝ)| ≤ H * scaleW μ r t) :
    scaledU (siteVertex L d o) r (cutSite L o.1 y) = 0 ∧
      |scaledY μ t (siteVertex L d o) r (cutSite L o.1 y)| ≤ H := by
  have hW := scaleW_pos μ hr t
  constructor
  · simp [scaledU, siteVertex, cutSite, vtx]
  · simpa only [scaledY, siteVertex, lineOffset, cutSite, vtx, Prod.fst_sub, Prod.snd_sub,
      Pi.sub_apply, sub_self, Int.cast_zero, mul_zero, sub_zero, abs_div, abs_of_pos hW,
      div_le_iff₀ hW] using hy

theorem good_window_mid {μ : PtNorm 1} {t r L H M : ℝ} {o x z : Vertex 1}
    (hr : 0 < r) (hx : |scaledY μ t o r x| ≤ H)
    (hmotion : |lineOffset t 0 (z - x)| ≤ M * scaleW μ L t) :
    |scaledY μ t o r z| ≤ H + M * scaleW μ L t / scaleW μ r t := by
  have hW := scaleW_pos μ hr t
  have h := (abs_div (lineOffset t 0 (z - x)) (scaleW μ r t)).symm
  rw [abs_of_pos hW] at h
  have hsub := compact_scaledY_sub μ t o x z r
  have he := div_le_div_of_nonneg_right hmotion hW.le
  rw [h, ← hsub] at he
  have hz := (abs_sub_abs_le_abs_sub (scaledY μ t o r z) (scaledY μ t o r x)).trans he
  linarith only [hz, hx]

/-- Near optimality is preserved when the price at the common start is canceled. -/
theorem good_same_start_slack (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem) (J : Cls)
    (ω : Config 1) {L : ℕ} (W V : FullWalk L pr.m) (hy : W.y₀ = V.y₀)
    (hstart : W.y₀ ∈ pr.grp J) (b : ℝ)
    (hW : fullValue μ t L pr J ω W ≤ levelMin μ t L pr J ω + (b : EReal)) :
    (walkCost ω W.walk : ℝ) - pr.q * (W.y₁ - W.y₀) ≤
      (walkCost ω V.walk : ℝ) - pr.q * (V.y₁ - V.y₀) + b := by
  classical
  have h := hW.trans (add_le_add_left (late_levelMin_le_fullValue μ t pr J ω V) (b : EReal))
  have hstart' : V.y₀ ∈ pr.grp J := hy ▸ hstart
  simp only [late_fullValue_eq, ite_eq_left hstart', ← EReal.coe_add,
    EReal.coe_le_coe_iff, hy] at h
  simp only [hy]
  linarith only [h]

theorem good_full_start {μ : PtNorm 1} {t : ℝ} {pr : LayerProblem} {J : Cls}
    {ω : Config 1} {L : ℕ} {W : FullWalk L pr.m} {M : ℝ}
    (hW : fullValue μ t L pr J ω W ≤ (M : EReal)) : W.y₀ ∈ pr.grp J := by
  classical
  by_contra hn
  rw [late_fullValue_eq, ite_eq_right hn] at hW
  exact EReal.coe_ne_top M (top_le_iff.mp hW)

/-- The ordinary option representing a full walk keeps its canonical cut height. -/
theorem good_fullWalk_as_option {μ : PtNorm 1} {t : ℝ} {L d : ℕ} {pr : LayerProblem}
    {J : Cls} {ω aux : Config 1} {i : ℕ} (hL : 1 ≤ L) (hi : i < pr.m)
    (W : FullWalk L pr.m) :
    ∃ V : OptionWalk L d pr.m i repairOrdinaryKind,
      V.y₀ = W.y₀ ∧ V.y₁ = walkCutHeight L i W.walk ∧
      optionValue μ t L d pr J ω aux V = fullValue μ t L pr J ω W := by
  obtain ⟨p, q, hpq, hp, hq⟩ := exists_append_walkCutHeight hL
    (by omega : (0 : ℤ) ≤ i) (by omega : (i : ℤ) ≤ pr.m) W.walk W.layered
  obtain ⟨u, v, huv, hu, hv⟩ := exists_append_walkCutHeight hL
    (by omega : (i : ℤ) ≤ (i : ℤ) + 1) (by omega : (i : ℤ) + 1 ≤ pr.m) q hq
  let a := walkCutHeight L i W.walk
  let b := walkCutHeight L ((i : ℤ) + 1) q
  have ha : cutSite L i a = cutSite L i (a - boolShift d repairOrdinaryKind.dispCut) := by
    change cutSite L i a = cutSite L i (a - 0)
    rw [sub_zero]
  have hb : cutSite L (i + 1) b = cutSite L (i + 1) (b - boolShift d repairOrdinaryKind.dispNext)
    := by
    change cutSite L (i + 1) b = cutSite L (i + 1) (b - 0)
    rw [sub_zero]
  have hu' : IsLayeredWalk L i (i + 1) (u.copy ha rfl) := by
    simpa only [IsLayeredWalk, Walk.darts_copy] using hu
  have hv' : IsLayeredWalk L (i + 1) pr.m (v.copy hb rfl) := by
    simpa only [IsLayeredWalk, Walk.darts_copy] using hv
  let V : OptionWalk L d pr.m i repairOrdinaryKind :=
    ⟨W.y₀, a, b, W.y₁, p, u.copy ha rfl, v.copy hb rfl, hp, hu', hv'⟩
  refine ⟨V, rfl, rfl, ?_⟩
  have hcopy {x y x' y' : Vertex 1} (π : (latticeGraph 1).Walk x y) (hx : x = x') (hy : y = y') :
      kernelCost μ t ω (π.copy hx hy) = kernelCost μ t ω π := by
    subst x' y'
    rw [Walk.copy_rfl_rfl]
  have hker : kernelCost μ t ω W.walk =
      kernelCost μ t ω p + (kernelCost μ t ω u + kernelCost μ t ω v) := calc
    _ = kernelCost μ t ω (p.append q) := congrArg (kernelCost μ t ω) hpq
    _ = kernelCost μ t ω p + kernelCost μ t ω q := repair_kernelCost_append _ _
    _ = _ := congrArg (kernelCost μ t ω p + ·)
      ((congrArg (kernelCost μ t ω) huv).trans (repair_kernelCost_append _ _))
  simp only [optionValue, fullValue, V, repair_ordinaryKind_field, hcopy, hker, ← EReal.coe_add,
    add_assoc]

/-- At the center column the two one-sided continuity estimates cover every nearby visit. -/
theorem good_window_of_modulus {μ : PtNorm 1} {t r L H C h : ℝ} {o x y : Vertex 1}
    (hr : 0 < r) (hh' : h ≤ 1) (π : (latticeGraph 1).Walk x y) {m₀ : ℕ}
    (hcol : (π.getVert m₀).1 = o.1)
    (hcenter : |scaledY μ t o r (π.getVert m₀)| ≤ H)
    (hmod : ∀ (σ : ℤ), σ = 1 ∨ σ = -1 → ∀ m ≤ π.length,
      0 ≤ σ * ((m : ℤ) - m₀) →
      (σ * ((π.getVert m).1 - (π.getVert m₀).1) : ℝ) ≤ 2 * r →
      |scaledU o r (π.getVert m)| ≤ h →
      |scaledY μ t o r (π.getVert m) - scaledY μ t o r (π.getVert m₀)| ≤
        C * (2 * h + L / r) ^ (1 / 20 : ℝ)) :
    ∀ z ∈ π.support, |scaledU o r z| ≤ h →
      |scaledY μ t o r z| ≤ H + C * (2 * h + L / r) ^ (1 / 20 : ℝ) := by
  intro z hz hzu
  obtain ⟨m, hm, hlen⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  have hx := hzu
  rw [scaledU, abs_div, abs_of_pos hr, div_le_iff₀ hr] at hx
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  have hdiff : |scaledY μ t o r z - scaledY μ t o r (π.getVert m₀)| ≤
      C * (2 * h + L / r) ^ (1 / 20 : ℝ) := by
    by_cases h : m₀ ≤ m
    · have hside : ((1 : ℤ) * ((π.getVert m).1 - (π.getVert m₀).1) : ℝ) ≤ 2 * r := by
        push_cast [hm, hcol] at hu ⊢
        nlinarith only [hu, hh', hr]
      simpa only [hm] using hmod 1 (Or.inl rfl) m hlen (by omega) hside (hm ▸ hzu)
    · have hside : ((-1 : ℤ) * ((π.getVert m).1 - (π.getVert m₀).1) : ℝ) ≤ 2 * r := by
        push_cast [hm, hcol] at hl ⊢
        nlinarith only [hl, hh', hr]
      simpa only [hm] using hmod (-1) (Or.inr rfl) m hlen (by omega) hside (hm ▸ hzu)
  have := (abs_sub_abs_le_abs_sub _ _).trans hdiff
  linarith only [this, hcenter]

end FPPCurvature
