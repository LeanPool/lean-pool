/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Arrivals
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Continuations
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Walks
import Mathlib.Data.Set.Finite.Lattice

/-! Priced witnesses built from a minimizing prefix and a continuation. -/

public section

open MeasureTheory Set SimpleGraph
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice CurvatureVariance.Infra.FPP

private theorem ends_layered_bypass {L : ℕ} {a b : ℤ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : IsLayeredWalk L a b p) :
    IsLayeredWalk L a b p.bypass :=
  ⟨fun d hd => hp.1 d (p.darts_bypass_subset_darts hd),
    hp.2.sublist (p.darts_bypass_sublist_darts.map _)⟩

/-- At fixed endpoints a finite initial group has a minimizing prefix whenever the arrival is finite
and bounded-cost simple walks from each vertex form a finite set. -/
theorem ends_exists_minimizing_prefix (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (J : Cls) (ω : Config 1) (c : ℕ) (y : ℤ)
    (hf : ∀ (u : Vertex 1) (M : ℝ≥0),
      {q : Σ v, (latticeGraph 1).Walk u v | q.2.IsPath ∧ walkCost ω q.2 ≤ M}.Finite)
    (hbot : arrival μ t L pr J ω c y ≠ ⊥) (htop : arrival μ t L pr J ω c y ≠ ⊤) :
    ∃ (a : ℤ) (p : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L c y)),
      a ∈ pr.grp J ∧ IsLayeredWalk L 0 c p ∧
        arrival μ t L pr J ω 0 a + (kernelCost μ t ω p : EReal) = arrival μ t L pr J ω c y := by
  classical
  let R := (arrival μ t L pr J ω c y).toReal
  let T := R + 1
  let W := Σ a : ℤ, (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L c y)
  let f (z : W) := pr.price J z.1 + (pr.q - deriv (slopeCost μ) t) * z.1 + kernelCost μ t ω z.2
  have he (z : W) (hz : z.1 ∈ pr.grp J) :
      arrival μ t L pr J ω 0 z.1 + (kernelCost μ t ω z.2 : EReal) = (f z : EReal) := by
    simp only [arrival, ite_eq_left hz, ← EReal.coe_add, f]
  have hnot (z : W) (hz : z.1 ∉ pr.grp J) :
      arrival μ t L pr J ω 0 z.1 + (kernelCost μ t ω z.2 : EReal) = ⊤ := by
    simp only [arrival, ite_eq_right hz, EReal.top_add_coe]
  have hb (z : W) : f ⟨z.1, z.2.bypass⟩ ≤ f z := by
    have hc : (walkCost ω z.2.bypass : ℝ) ≤ (walkCost ω z.2 : ℝ) := by
      exact_mod_cast walkCost_bypass_le ω z.2
    dsimp only [f, kernelCost]
    linarith only [hc]
  let S : Set W := {z | z.1 ∈ pr.grp J ∧ IsLayeredWalk L 0 c z.2 ∧ z.2.IsPath ∧ f z ≤ T}
  have hfin : S.Finite := by
    apply Set.Finite.of_finite_fibers Sigma.fst
    · exact (pr.grp J).finite_toSet.subset (by rintro _ ⟨z, hz, rfl⟩; exact hz.1)
    · intro a _ha
      let M := Real.toNNReal (T - (pr.price J a + (pr.q - deriv (slopeCost μ) t) * a) +
        kernelPrice μ t (cutSite L c y - cutSite L 0 a))
      let j : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L c y) →
          Σ v, (latticeGraph 1).Walk (cutSite L 0 a) v := fun p => ⟨cutSite L c y, p⟩
      have hj : Function.Injective j := fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2
      refine (((hf (cutSite L 0 a) M).preimage hj.injOn).image (Sigma.mk a)).subset ?_
      rintro ⟨b, p⟩ ⟨hp, hba⟩
      change b = a at hba
      subst b
      refine ⟨p, ⟨hp.2.2.1, ?_⟩, rfl⟩
      have hvalue : f ⟨a, p⟩ ≤ T := hp.2.2.2
      apply NNReal.coe_le_coe.mp
      exact (show (walkCost ω p : ℝ) ≤ _ by
        dsimp only [f, kernelCost] at hvalue
        linarith only [hvalue]).trans (Real.le_coe_toNNReal _)
  have hne : S.Nonempty := by
    have h : arrival μ t L pr J ω c y < (T : EReal) := by
      rw [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff]
      dsimp [T, R]
      linarith
    rw [arrival_eq_iInf_layeredWalk] at h
    obtain ⟨a, ha⟩ := iInf_lt_iff.mp h
    obtain ⟨p, hp⟩ := iInf_lt_iff.mp ha
    obtain ⟨hl, hv⟩ := iInf_lt_iff.mp hp
    let z : W := ⟨a, p⟩
    have hz : a ∈ pr.grp J := by
      by_contra hn
      exact not_top_lt (hnot z hn ▸ hv)
    have hft : f z ≤ T := EReal.coe_le_coe_iff.mp ((he z hz).symm.trans_le hv.le)
    exact ⟨⟨a, p.bypass⟩, hz, ends_layered_bypass hl, p.bypass_isPath, (hb z).trans hft⟩
  obtain ⟨z, hz, hmin⟩ := Set.exists_min_image S f hfin hne
  refine ⟨z.1, z.2, hz.1, hz.2.1, ?_⟩
  rw [he z hz.1, arrival_eq_iInf_layeredWalk]
  apply le_antisymm ?_ (iInf_le_of_le z.1 (iInf₂_le_of_le z.2 hz.2.1 (he z hz.1).le))
  refine le_iInf fun a => le_iInf₂ fun p hp => ?_
  let z' : W := ⟨a, p⟩
  by_cases ha : a ∈ pr.grp J
  · rw [show arrival μ t L pr J ω 0 a + (kernelCost μ t ω p : EReal) =
      (f z' : EReal) from he z' ha, EReal.coe_le_coe_iff]
    by_cases hT : f z' ≤ T
    · exact (hmin _ ⟨ha, ends_layered_bypass hp, p.bypass_isPath, (hb z').trans hT⟩).trans (hb z')
    · exact hz.2.2.2.trans (le_of_not_ge hT)
  · rw [show arrival μ t L pr J ω 0 a + (kernelCost μ t ω p : EReal) = ⊤ from hnot z' ha]
    exact le_top

/-- A minimizing prefix to a site with a near-optimal split value can be continued with arbitrary
positive additional slack. -/
theorem ends_exists_suffix_of_near (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (J : Cls) (ω : Config 1) (c : ℕ) (hc : c ≤ pr.m) {a y : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L c y))
    (hp : IsLayeredWalk L 0 c p)
    (hv : arrival μ t L pr J ω 0 a + (kernelCost μ t ω p : EReal) = arrival μ t L pr J ω c y)
    (b ε : ℝ) (hε : 0 < ε)
    (hfin : continuation μ t L pr ω c y ≠ ⊤ ∧ continuation μ t L pr ω c y ≠ ⊥)
    (hnear : arrival μ t L pr J ω c y + continuation μ t L pr ω c y ≤
      levelMin μ t L pr J ω + (b : EReal)) :
    ∃ (w : ℤ) (q : (latticeGraph 1).Walk (cutSite L c y) (cutSite L pr.m w))
      (hq : IsLayeredWalk L c pr.m q),
      fullValue μ t L pr J ω ⟨a, w, p.append q, IsLayeredWalk.append (Int.natCast_nonneg _) (by
      exact_mod_cast hc) hp hq⟩ ≤
        levelMin μ t L pr J ω + ((b + ε : ℝ) : EReal) := by
  classical
  let H := (continuation μ t L pr ω c y).toReal
  have hH : (H : EReal) = continuation μ t L pr ω c y := EReal.coe_toReal hfin.1 hfin.2
  have hex : continuation μ t L pr ω c y < ((H + ε : ℝ) : EReal) := by
    rw [← hH, EReal.coe_lt_coe_iff]
    exact lt_add_of_pos_right _ hε
  rw [continuation_eq_iInf_layeredWalk μ t L pr ω c hc y] at hex
  obtain ⟨w, hw⟩ := iInf_lt_iff.mp hex
  obtain ⟨q, hq⟩ := iInf_lt_iff.mp hw
  obtain ⟨hq, hqv⟩ := iInf_lt_iff.mp hq
  refine ⟨w, q, hq, ?_⟩
  simp only [fullValue, options_kernelCost_append, EReal.coe_add, add_assoc]
  rw [← add_assoc (arrival μ t L pr J ω 0 a), hv]
  calc
    _ ≤ arrival μ t L pr J ω c y + ((H + ε : ℝ) : EReal) := add_le_add_right hqv.le _
    _ = (arrival μ t L pr J ω c y + continuation μ t L pr ω c y) + (ε : EReal) := by
      rw [EReal.coe_add, ← add_assoc, hH]
    _ ≤ _ := by
      rw [← add_assoc]
      exact add_le_add_left hnear _

/-- Every full walk is bounded below by the value of its start class. -/
theorem ends_levelMin_le_fullValue (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem) (J : Cls)
    (ω : Config 1) {L : ℕ} (W : FullWalk L pr.m) :
    levelMin μ t L pr J ω ≤ fullValue μ t L pr J ω W := by
  have hc : continuation μ t L pr ω 0 W.y₀ ≤
      ((kernelCost μ t ω W.walk : ℝ) : EReal) +
        ((-((pr.q - deriv (slopeCost μ) t) * W.y₁) : ℝ) : EReal) := by
    rw [continuation_eq_iInf_layeredWalk μ t L pr ω 0 (Nat.zero_le _) W.y₀]
    exact (iInf_le _ W.y₁).trans (iInf₂_le W.walk W.layered)
  exact (iInf_le _ W.y₀).trans (by
    simpa only [fullValue, add_assoc] using add_le_add_right hc (arrival μ t L pr J ω 0 W.y₀))

/-- The full value of an admissible walk differs from its tilted crossing cost by the entry
price and the deterministic horizontal charge. -/
theorem ends_fullValue_eq (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem) (J : Cls)
    (ω : Config 1) {L : ℕ} (W : FullWalk L pr.m) :
    fullValue μ t L pr J ω W =
      if W.y₀ ∈ pr.grp J then
        (((walkCost ω W.walk : ℝ) - pr.q * ((W.y₁ : ℝ) - W.y₀) +
          pr.price J W.y₀ - pr.m * L * dualSlopeCost μ (deriv (slopeCost μ) t) : ℝ) : EReal)
      else ⊤ := by
  classical
  by_cases h : W.y₀ ∈ pr.grp J
  · simp only [fullValue, arrival, kernelCost, ite_eq_left h, ← EReal.coe_add, kernelPrice,
      cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, zero_mul, sub_zero, Int.cast_mul,
      Int.cast_natCast, Int.cast_sub]
    congr 1
    ring
  · simp only [fullValue, arrival, ite_eq_right h, EReal.top_add_coe]

end FPPCurvature
