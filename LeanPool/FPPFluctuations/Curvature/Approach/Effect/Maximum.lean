/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Approach
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

/-! The maximum saving in the wide band with endpoints in the narrow band (pl:3957–3960). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set CurvatureVariance.Infra.FPP

private theorem approach_band_finite (μ : PtNorm 1) (t : ℝ) (L ρ b : ℕ) (κ y : ℤ)
    (c : ℝ) : (bandRegion μ t L ρ b κ y c).Finite := by
  let A : ℤ := κ * L
  let B : ℤ := (κ + b) * L
  let T : ℝ := |(y : ℝ)| + |t| * (|(A : ℝ)| + |(B : ℝ)| + |(A : ℝ)|) +
    c * scaleW μ (ρ * L) t
  let proj : Vertex 1 → ℤ × ℤ := fun v => (v.1, v.2 0)
  have hinj : Function.Injective proj := by
    intro u v huv
    refine Prod.ext (congrArg (fun z : ℤ × ℤ => z.1) huv) ?_
    funext j
    rw [Subsingleton.elim j (0 : Fin 1)]
    exact congrArg (fun z : ℤ × ℤ => z.2) huv
  refine (((finite_Icc A B).prod (finite_Icc (-⌈T⌉) ⌈T⌉)).preimage hinj.injOn).subset ?_
  intro v hv
  obtain ⟨hl, hr, hw⟩ := hv
  change proj v ∈ Icc A B ×ˢ Icc (-⌈T⌉) ⌈T⌉
  refine ⟨⟨hl, hr⟩, ?_⟩
  have hleft : (A : ℝ) ≤ v.1 := by exact_mod_cast hl
  have hright : (v.1 : ℝ) ≤ B := by exact_mod_cast hr
  have hx : |(v.1 : ℝ)| ≤ |(A : ℝ)| + |(B : ℝ)| := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (A : ℝ), abs_nonneg (B : ℝ)]
    · linarith [le_abs_self (B : ℝ), abs_nonneg (A : ℝ)]
  have hdx : |(v.1 : ℝ) - A| ≤ |(A : ℝ)| + |(B : ℝ)| + |(A : ℝ)| :=
    (abs_sub _ _).trans (add_le_add_left hx _)
  have hoff : lineOffset t 0 (v - cutSite L κ y) =
      (v.2 0 : ℝ) - y - t * ((v.1 : ℝ) - A) := by
    simp [lineOffset, cutSite, vtx, A]
  have hvy : |(v.2 0 : ℝ)| ≤ T := calc
    _ = |lineOffset t 0 (v - cutSite L κ y) + ((y : ℝ) + t * ((v.1 : ℝ) - A))| := by
      congr 1
      rw [hoff]
      ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ T := by
      rw [add_comm]
      apply add_le_add _ hw
      have htprod : |t * ((v.1 : ℝ) - A)| ≤ |t| * (|(A : ℝ)| + |(B : ℝ)| + |(A : ℝ)|) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hdx (abs_nonneg _)
      exact (abs_add_le _ _).trans (add_le_add_right htprod _)
  have hceil := hvy.trans (Int.le_ceil T)
  obtain ⟨hl', hr'⟩ := abs_le.mp hceil
  change -⌈T⌉ ≤ v.2 0 ∧ v.2 0 ≤ ⌈T⌉
  exact ⟨by exact_mod_cast hl', by exact_mod_cast hr'⟩

theorem approach_exists_max_band_saving (μ : PtNorm 1) (t : ℝ) (L ρ b : ℕ) (κ y : ℤ)
    (ω : Config 1) (h : ℝ) (hW : 0 ≤ scaleW μ (ρ * L) t)
    (hex : ∃ (u v : Vertex 1) (p : (latticeGraph 1).Walk u v),
      IsSegmentIn L κ (κ + b) (bandRegion μ t L ρ b κ y 1) p ∧
      h ≤ -reducedCost μ t (deriv (slopeCost μ) t) ω p) :
    ∃ (H : ℝ) (u v : Vertex 1) (p : (latticeGraph 1).Walk u v),
      h ≤ H ∧ u ∈ bandRegion μ t L ρ b κ y 1 ∧ v ∈ bandRegion μ t L ρ b κ y 1 ∧
      IsSegmentIn L κ (κ + b) (bandRegion μ t L ρ b κ y 3) p ∧
      -reducedCost μ t (deriv (slopeCost μ) t) ω p = H ∧
      ∀ (x z : Vertex 1) (q : (latticeGraph 1).Walk x z),
        x ∈ bandRegion μ t L ρ b κ y 1 → z ∈ bandRegion μ t L ρ b κ y 1 →
        IsSegmentIn L κ (κ + b) (bandRegion μ t L ρ b κ y 3) q →
        -reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ H := by
  classical
  let R := bandRegion μ t L ρ b κ y 3
  let S := bandRegion μ t L ρ b κ y 1
  let A := (approach_band_finite μ t L ρ b κ y 3).toFinset
  let save {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) :=
    -reducedCost μ t (deriv (slopeCost μ) t) ω p
  let candidates := ((A ×ˢ A).sigma fun uv =>
    (latticeGraph 1).finsetWalkLengthLT A.card uv.1 uv.2).filter
    (fun p => p.1.1 ∈ S ∧ p.1.2 ∈ S ∧ IsSegmentIn L κ (κ + b) R p.2)
  have hr {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) (hu : u ∈ S) (hv : v ∈ S)
      (hp : IsSegmentIn L κ (κ + b) R p) :
      ⟨(u, v), p.bypass⟩ ∈ candidates ∧ save p ≤ save p.bypass := by
    have huA : u ∈ A := (Set.Finite.mem_toFinset _).mpr (hp.2 _ p.start_mem_support)
    have hvA : v ∈ A := (Set.Finite.mem_toFinset _).mpr (hp.2 _ p.end_mem_support)
    have hsub : ∀ z ∈ p.bypass.support, z ∈ A :=
      fun z hz => (Set.Finite.mem_toFinset _).mpr (hp.2 z (p.support_bypass_subset_support hz))
    have hlen : p.bypass.length < A.card := by
      have hh := Finset.card_le_card (show p.bypass.support.toFinset ⊆ A from
        fun z hz => hsub z (List.mem_toFinset.mp hz))
      rw [List.toFinset_card_of_nodup p.bypass_isPath.support_nodup, Walk.length_support] at hh
      omega
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨huA, hvA⟩,
      mem_finsetWalkLengthLT_iff.mpr hlen⟩, hu, hv,
      approach_layered_sublist hp.1 p.darts_bypass_sublist_darts, ?_⟩, ?_⟩
    · exact fun z hz => hp.2 z (p.support_bypass_subset_support hz)
    · apply neg_le_neg
      unfold reducedCost
      apply sub_le_sub_right
      exact_mod_cast walkCost_bypass_le ω p
  obtain ⟨u, v, p, hp, hs⟩ := hex
  have hSR : S ⊆ R := approach_band_subset (by norm_num) hW
  obtain ⟨hm, hsave⟩ := hr p (hp.2 _ p.start_mem_support) (hp.2 _ p.end_mem_support)
    ⟨hp.1, fun z hz => hSR (hp.2 z hz)⟩
  obtain ⟨q, hq, hmax⟩ := candidates.exists_max_image (fun z => save z.2) ⟨_, hm⟩
  obtain ⟨hqu, hqv, hqseg⟩ := (Finset.mem_filter.mp hq).2
  refine ⟨save q.2, q.1.1, q.1.2, q.2, hs.trans (hsave.trans (hmax _ hm)),
    hqu, hqv, hqseg, rfl, ?_⟩
  intro x z r hx hz hseg
  obtain ⟨hm, hs⟩ := hr r hx hz hseg
  exact hs.trans (hmax _ hm)

end FPPCurvature
