/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cylinder
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Linarith

/-! A priced crossing of a bounded cylinder attains its minimum by loop erasure. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set CurvatureVariance.Infra.FPP

private theorem project_finite_cylinderRegion (μ : PtNorm 1) (t : ℝ) (L m : ℕ) (κ : ℤ)
    (h D : ℝ) : (cylinderRegion μ t L m κ h (D : EReal)).Finite := by
  let f (v : Vertex 1) : ℤ × ℤ := (v.1, v.2 0)
  have hf : Function.Injective f := by
    intro u v huv
    refine Prod.ext (congrArg (fun z : ℤ × ℤ => z.1) huv) ?_
    funext j
    rw [show j = 0 from Subsingleton.elim _ _]
    exact congrArg (fun z : ℤ × ℤ => z.2) huv
  let M := max |((κ * L : ℤ) : ℝ)| |(((κ + m) * L : ℤ) : ℝ)|
  obtain ⟨N, hN⟩ := exists_nat_gt (D * scaleW μ (m * L) t + |h| + |t| * M)
  refine (((finite_Icc (κ * L : ℤ) ((κ + m) * L)).prod
    (finite_Icc (-(N : ℤ)) N)).preimage hf.injOn).subset ?_
  intro v hv
  obtain ⟨hx, hx', hy⟩ := hv
  have hxR : (((κ * L : ℤ)) : ℝ) ≤ v.1 := by exact_mod_cast hx
  have hxR' : (v.1 : ℝ) ≤ (((κ + m) * L : ℤ) : ℝ) := by exact_mod_cast hx'
  have hM : |(v.1 : ℝ)| ≤ M := by
    have hl := (neg_abs_le (((κ * L : ℤ)) : ℝ)).trans hxR
    have hu := hxR'.trans (le_abs_self (((κ + m) * L : ℤ) : ℝ))
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans hl, hu.trans (le_max_right _ _)⟩
  have hyR : |lineOffset t h v| ≤ D * scaleW μ (m * L) t := by
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at hy
    exact hy
  have heq : (v.2 0 : ℝ) = lineOffset t h v + h + t * v.1 := by
    unfold lineOffset
    ring
  have hyBound : |(v.2 0 : ℝ)| ≤ (N : ℝ) := by
    rw [heq]
    calc
      _ ≤ |lineOffset t h v| + |h| + |t * v.1| :=
        (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
      _ ≤ _ := by
        rw [abs_mul]
        exact (add_le_add (add_le_add_left hyR _) (mul_le_mul_of_nonneg_left hM (abs_nonneg
          _))).trans hN.le
  obtain ⟨hy₀, hy₁⟩ := abs_le.mp hyBound
  exact ⟨⟨hx, hx'⟩, ⟨by exact_mod_cast hy₀, by exact_mod_cast hy₁⟩⟩

private theorem project_finite_supported_paths {R : Set (Vertex 1)} (hR : R.Finite)
    {u v : Vertex 1} :
    {p : (latticeGraph 1).Walk u v | p.IsPath ∧ ∀ z ∈ p.support, z ∈ R}.Finite := by
  classical
  let : Fintype R := hR.fintype
  let S := {l : List R | l.length ≤ Fintype.card R}
  have hS : S.Finite := List.finite_length_le _ _
  refine ((hS.image (List.map Subtype.val)).preimage
    (show Function.Injective (Walk.support : (latticeGraph 1).Walk u v → _) from
      fun _ _ => Walk.ext_support).injOn).subset ?_
  intro p hp
  let l : List R := p.support.attach.map fun z => ⟨z.val, hp.2 z.val z.property⟩
  have hl : l.map Subtype.val = p.support := by
    rw [List.map_map]
    exact List.attach_map_subtype_val _
  have hnodup : l.Nodup := List.Nodup.of_map Subtype.val (hl ▸ hp.1.support_nodup)
  have hlen : l.length ≤ Fintype.card R := by
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_univ _
  exact ⟨l, hlen, hl⟩

private abbrev ProjectCrossing (L : ℕ) (a b : ℤ) :=
  (u : ℤ) × (v : ℤ) × (latticeGraph 1).Walk (cutSite L a u) (cutSite L b v)

private theorem project_finite_crossing_paths {R : Set (Vertex 1)} (hR : R.Finite)
    (L : ℕ) (a b : ℤ) :
    {p : ProjectCrossing L a b | p.2.2.IsPath ∧ ∀ z ∈ p.2.2.support, z ∈ R}.Finite := by
  have hface (c : ℤ) : {u : ℤ | cutSite L c u ∈ R}.Finite := by
    exact hR.preimage (show Function.Injective (cutSite L c) from
      fun u v huv => congrArg (fun z : Vertex 1 => z.2 0) huv).injOn
  have hpiece (u v : ℤ) :
      ((fun p => (⟨u, v, p⟩ : ProjectCrossing L a b)) ''
        {p | p.IsPath ∧ ∀ z ∈ p.support, z ∈ R}).Finite :=
    (project_finite_supported_paths hR).image _
  refine ((hface a).biUnion fun u _ => (hface b).biUnion fun v _ => hpiece u v).subset ?_
  rintro ⟨u, v, p⟩ ⟨hp, hR⟩
  exact mem_iUnion₂.mpr ⟨u, hR _ p.start_mem_support, mem_iUnion₂.mpr
    ⟨v, hR _ p.end_mem_support, p, ⟨hp, hR⟩, rfl⟩⟩

/-- In a bounded cylinder, any available crossing with price below `⊤` guarantees the
existence of a minimizing crossing. -/
theorem project_cylinderValue_attained (μ : PtNorm 1) (t : ℝ) (L m : ℕ) (κ : ℤ) (h D : ℝ)
    (φ : ℤ → ℤ → EReal) (ω : Config 1)
    (havail : ∃ (u v : ℤ) (p : (latticeGraph 1).Walk (cutSite L κ u) (cutSite L (κ + m) v)),
      IsLayeredWalk L κ (κ + m) p ∧ (∀ z ∈ p.support, z ∈ cylinderRegion μ t L m κ h D) ∧
        φ u v ≠ ⊤) :
    ∃ (u v : ℤ) (p : (latticeGraph 1).Walk (cutSite L κ u) (cutSite L (κ + m) v)),
      IsLayeredWalk L κ (κ + m) p ∧ (∀ z ∈ p.support, z ∈ cylinderRegion μ t L m κ h D) ∧
      φ u v ≠ ⊤ ∧ φ u v + (reducedCost μ t (deriv (slopeCost μ) t) ω p : EReal) =
        cylinderValue μ t L m κ h D φ ω := by
  let R := cylinderRegion μ t L m κ h (D : EReal)
  let S : Set (ProjectCrossing L κ (κ + m)) :=
    {p | p.2.2.IsPath ∧ IsLayeredWalk L κ (κ + m) p.2.2 ∧
      (∀ z ∈ p.2.2.support, z ∈ R) ∧ φ p.1 p.2.1 ≠ ⊤}
  let cost (p : ProjectCrossing L κ (κ + m)) :=
    φ p.1 p.2.1 + (reducedCost μ t (deriv (slopeCost μ) t) ω p.2.2 : EReal)
  have hS : S.Finite := (project_finite_crossing_paths
    (project_finite_cylinderRegion μ t L m κ h D) L κ (κ + m)).subset fun _ hp => ⟨hp.1, hp.2.2.1⟩
  have hbp (u v : ℤ) (p : (latticeGraph 1).Walk (cutSite L κ u) (cutSite L (κ + m) v))
      (hp : IsLayeredWalk L κ (κ + m) p) (hr : ∀ z ∈ p.support, z ∈ R) (hf : φ u v ≠ ⊤) :
      (⟨u, v, p.bypass⟩ : ProjectCrossing L κ (κ + m)) ∈ S ∧
        cost ⟨u, v, p.bypass⟩ ≤ cost ⟨u, v, p⟩ := by
    have hs := p.darts_bypass_sublist_darts
    refine ⟨⟨p.bypass_isPath, ⟨fun d hd => hp.1 d (hs.subset hd), hp.2.sublist (hs.map _)⟩,
      fun z hz => hr z (p.support_bypass_subset_support hz), hf⟩, ?_⟩
    change φ u v + _ ≤ φ u v + _
    gcongr
    exact sub_le_sub_right (NNReal.coe_le_coe.mpr (walkCost_bypass_le ω p)) _
  obtain ⟨u, v, p, hp, hr, hf⟩ := havail
  obtain ⟨⟨a, b, q⟩, hq, hmin⟩ := S.exists_min_image cost hS ⟨_, (hbp u v p hp hr hf).1⟩
  refine ⟨a, b, q, hq.2.1, hq.2.2.1, hq.2.2.2, le_antisymm ?_ ?_⟩
  · refine le_iInf fun x => le_iInf fun y => le_iInf fun s => le_iInf fun hs => ?_
    by_cases htop : φ x y = ⊤
    · rw [htop, EReal.top_add_coe]
      exact le_top
    · exact (hmin _ (hbp x y s hs.1 hs.2 htop).1).trans (hbp x y s hs.1 hs.2 htop).2
  · exact iInf_le_of_le a (iInf_le_of_le b (iInf_le_of_le q (iInf_le _ ⟨hq.2.1, hq.2.2.1⟩)))

end FPPCurvature
