/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import Mathlib.Tactic.Linarith

/-! Suffix comparison and the cost of the undeleted witness pieces through the center. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Comparing cut minima after a change of initial height bounds the difference of the
priced suffixes at the central transition. -/
theorem upper_witness_suffix_comparison {L : ℕ} (hL : 1 ≤ L)
    (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem) (o : Site) (ω : RSample)
    (π : Cls → FullWalk L pr.m) (J : Cls)
    {b : ℤ} (hab : (o.1 : ℤ) ≤ b) (hb : b ≤ pr.m)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z)
    (hstart : (π .A).y₀ ∈ pr.grp .A)
    (hbot : levelMin μ t L pr .A (primaryField ω) ≠ ⊥)
    (htop : levelMin μ t L pr .A (primaryField ω) ≠ ⊤)
    {ρ E δ S S' : ℝ} (hδ : 0 < δ)
    (hslack : fullValue μ t L pr .A (primaryField ω) (π .A) ≤
      levelMin μ t L pr .A (primaryField ω) + (ρ : EReal))
    (hS : cutReduced μ t L (primaryField ω) o.1 b
      (walkCutHeight L o.1 (π J).walk) (walkCutHeight L b (π J).walk) = ↑S)
    (hS' : cutReduced μ t L (primaryField ω) o.1 b
      (walkCutHeight L o.1 (π .A).walk) (walkCutHeight L b (π J).walk) = ↑S')
    (hchange : S' - S ≤ E) :
    -(ρ + E + δ) ≤ witZ μ t L pr o ω π J o.1 := by
  obtain ⟨V, hV, _, _, hcost⟩ := sep_exchange_cut hL μ t pr .A (primaryField ω) (π .A) (π J)
    (Int.natCast_nonneg _) hab hb htangent hδ hS hS' hchange
  have hstartV : V.y₀ ∈ pr.grp .A := hV ▸ hstart
  have hmin := (sep_real_slack hL μ t pr .A (primaryField ω) V hstartV hbot htop).1
  have hA := (sep_real_slack hL μ t pr .A (primaryField ω) (π .A) hstart hbot htop).2 ρ |>.mp hslack
  unfold witZ witC0
  linarith only [hmin, hA, hcost]

/-- The cost through the original center is controlled by the normalized inside offsets.
Deleting the inner pieces costs at most the negatives of their lower cost bounds. -/
theorem upper_witness_trim (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (o : Site)
    (ω : RSample) (π : Cls → FullWalk L pr.m) (J : Cls)
    {a c d b : ℤ} (hac : a ≤ c) (hco : c ≤ o.1) (hod : (o.1 : ℤ) ≤ d) (hdb : d ≤ b)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z)
    {ρ δ Eleft Eright : ℝ}
    (hslack : sepRealValue μ t pr J (primaryField ω) (π J) -
      (levelMin μ t L pr J (primaryField ω)).toReal ≤ ρ)
    (hz : -δ ≤ witZ μ t L pr o ω π J o.1)
    (hleft : -Eleft ≤ segmentReduced μ t (primaryField ω) (π J).walk
      (cutIndex L c (π J).walk) (cutIndex L o.1 (π J).walk))
    (hright : -Eright ≤ segmentReduced μ t (primaryField ω) (π .A).walk
      (cutIndex L o.1 (π .A).walk) (cutIndex L d (π .A).walk)) :
    segmentReduced μ t (primaryField ω) (π J).walk
        (cutIndex L a (π J).walk) (cutIndex L c (π J).walk) +
      segmentReduced μ t (primaryField ω) (π .A).walk
        (cutIndex L d (π .A).walk) (cutIndex L b (π .A).walk) ≤
      -witX μ t L pr o ω π J a - witZ μ t L pr o ω π .A b + ρ + δ + Eleft + Eright := by
  have hdiff (K : Cls) {i j : ℤ} (hij : i ≤ j) :
      witZ μ t L pr o ω π K i - witZ μ t L pr o ω π K j =
        segmentReduced μ t (primaryField ω) (π K).walk
          (cutIndex L i (π K).walk) (cutIndex L j (π K).walk) := by
    have h := sep_witSuffix_sub μ t (primaryField ω) (π K)
      (sep_cutIndex_mono (L := L) (π K).walk hij) htangent
    unfold witZ
    linarith only [h]
  have hsum := sep_wit_sum (L := L) μ t pr o ω π J a
  have hzero : witZ μ t L pr o ω π .A o.1 = 0 := by simp only [witZ, witC0, sub_self]
  linarith only [hsum, hslack, hz, hleft, hright, hzero,
    hdiff J hac, hdiff J hco, hdiff .A hod, hdiff .A hdb]

end FPPCurvature
