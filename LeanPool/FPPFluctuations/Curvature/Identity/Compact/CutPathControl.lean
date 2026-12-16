/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutCosts
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutSplits
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutVisits
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import Mathlib.Tactic.Linarith

/-! Angular control of cut portions of a low-cost layered walk. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Bounded height and the angular gap make every cut portion eligible for the upper test. -/
theorem compact_cut_path_tests {μ : PtNorm 1} {t r H c u ε T γ A D U u₀ gap M : ℝ} {o : Vertex 1}
    {ω : Config 1} {L : ℕ} (hL : 2 ≤ L) {a b i j y w : ℤ} (hai : a ≤ i) (hjb : j ≤ b)
    (hspan : ((b : ℝ) - a) * L ≤ H * r) (hu : u₀ ≤ u) (hε : ε ≤ 1) (hgap : 0 < gap)
    (hsmall : A + 2 * D + U < (1 - ε) * gap * L)
    {E : ℝ → Vertex 1 → Vertex 1 → ℝ}
    (htest : TestsWithError μ t L a b (H * r) c u ε E ω)
    (hAngular : ∀ l v : ℝ, 0 < l → u₀ * l ≤ |v| → gap * l ≤ profileK μ t l v)
    (hE : ∀ l : ℝ, (L : ℝ) ≤ l → l ≤ H * r → ∀ x y : Vertex 1,
      |scaledY μ t o r x| ≤ M → |scaledY μ t o r y| ≤ M →
      E l x y ≤ U ∧ E l x y ≤ T * (1 + r / l) ^ γ * scaleR μ l t)
    (hLower : ∀ {x y : Vertex 1} (π : (latticeGraph 1).Walk x y), IsLayeredWalk L a b π →
      |scaledY μ t o r x| ≤ M → |scaledY μ t o r y| ≤ M →
        -D ≤ reducedCost μ t (deriv (slopeCost μ) t) ω π)
    (π : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w)) (hπ : IsLayeredWalk L i j π)
    (hheight : ∀ x ∈ π.support, |scaledY μ t o r x| ≤ M)
    (hcost : reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ A) :
    let z := fun a : ℤ => cutSite L a (walkCutHeight L a π)
    let W := fun a k : ℤ => lineOffset t 0 (z k - z a)
    let Sij := fun a k : ℤ => (cutReduced μ t L ω a k (walkCutHeight L a π)
      (walkCutHeight L k π)).toReal
    ∀ a' b' : ℤ, i ≤ a' → a' < b' → b' ≤ j →
      let l := ((b' : ℝ) - a') * L
      |W a' b'| ≤ u₀ * l ∧
        (1 - ε) * profileK μ t l (W a' b') - T * (1 + r / l) ^ γ * scaleR μ l t ≤ Sij a' b' ∧
        Sij a' b' ≤ (1 + ε) * profileK μ t l (W a' b') +
          T * (1 + r / l) ^ γ * scaleR μ l t := by
  dsimp only
  intro a' b' hia hab hbj
  let z := fun a : ℤ => cutSite L a (walkCutHeight L a π)
  let v := lineOffset t 0 (z b' - z a')
  let l := ((b' : ℝ) - a') * L
  have hL₁ : 1 ≤ L := by omega
  have hL' : 0 ≤ (L : ℝ) := by positivity
  have hl : (L : ℝ) ≤ l := le_mul_of_one_le_left hL' (by
    exact le_sub_iff_add_le.mpr (by exact_mod_cast (show 1 + a' ≤ b' by omega)))
  have hlmax : l ≤ H * r := by
    refine le_trans (b := ((b : ℝ) - a) * L) ?_ hspan
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub (by exact_mod_cast hbj.trans hjb) (by exact_mod_cast hai.trans hia)) hL'
  have hlpos : 0 < l := mul_pos (sub_pos.mpr (by exact_mod_cast hab)) (by positivity)
  have ha' := hheight _ (compact_walkCutHeight_mem_support hL₁ hia (hab.le.trans hbj) π hπ)
  have hb' := hheight _ (compact_walkCutHeight_mem_support hL₁ (hia.trans hab.le) hbj π hπ)
  obtain ⟨p, q, s, hdec, hp, hq, hs⟩ := compact_two_cut_split hL₁ hia hab.le hbj π hπ
  have hpre := hLower p (hp.mono hai (hab.le.trans (hbj.trans hjb)))
    (hheight _ π.start_mem_support) ha'
  have hsuf := hLower s (hs.mono (hai.trans (hia.trans hab.le)) hjb) hb'
    (hheight _ π.end_mem_support)
  have hcost' : reducedCost μ t (deriv (slopeCost μ) t) ω ((p.append q).append s) ≤ A :=
    hdec ▸ hcost
  rw [reducedCost_append, reducedCost_append] at hcost'
  let S := (cutReduced μ t L ω a' b' (walkCutHeight L a' π) (walkCutHeight L b' π)).toReal
  have hS : cutReduced μ t L ω a' b' (walkCutHeight L a' π) (walkCutHeight L b' π) = (S : EReal) :=
    by
    have hh := compact_cutReduced_eq_real hL hab μ t ω (walkCutHeight L a' π) (walkCutHeight L b' π)
    dsimp [S]
    rw [hh, EReal.toReal_coe]
  have hqcost := compact_cutReduced_le_walk μ t ω q hq
  rw [hS, EReal.coe_le_coe_iff] at hqcost
  have hSlow := htest.2.1 a' b' (hai.trans hia) hab (hbj.trans hjb) hlmax (walkCutHeight L a' π)
    (walkCutHeight L b' π)
  rw [hS, EReal.coe_le_coe_iff] at hSlow
  change (1 - ε) * profileK μ t l v - E l (z a') (z b') ≤ S at hSlow
  obtain ⟨hEu, hEt⟩ := hE l hl hlmax (z a') (z b') ha' hb'
  have hslope : |v| ≤ u₀ * l := by
    by_contra! h
    have hG := mul_le_mul_of_nonneg_left (hAngular l v hlpos h.le) (sub_nonneg.mpr hε)
    have hLgap := mul_le_mul_of_nonneg_left hl (mul_nonneg (sub_nonneg.mpr hε) hgap.le)
    linarith only [hG, hLgap, hSlow, hEu, hsmall, hpre, hsuf, hcost', hqcost]
  have hSup := htest.2.2 a' b' (hai.trans hia) hab (hbj.trans hjb) hlmax (walkCutHeight L a' π)
    (walkCutHeight L b' π)
    (hslope.trans (mul_le_mul_of_nonneg_right hu hlpos.le))
  rw [hS, EReal.coe_le_coe_iff] at hSup
  change S ≤ (1 + ε) * profileK μ t l v + E l (z a') (z b') at hSup
  exact ⟨hslope, by linarith only [hSlow, hEt], by linarith only [hSup, hEt]⟩

end FPPCurvature
