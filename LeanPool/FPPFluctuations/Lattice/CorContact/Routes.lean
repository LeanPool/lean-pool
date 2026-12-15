/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorContact.Costs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.CorContact.Radius
import LeanPool.FPPFluctuations.Lattice.CorChart.Geodesic
import LeanPool.FPPFluctuations.Lattice.CorChart.Rectangle
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Best routes and the lag band forced by strict witnesses. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

theorem ae_corContact_exits (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) (k N : ℤ) (hk : |k| ≤ 1) (hN : 2 ≤ N)
    (f : ℤ → ℝ) (hf : ∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) :
    ∀ᵐ ω ∂P, ∀ p : Vertex 1, corInStrip k 0 N p →
      ∃ (j : ℤ) (γ : (latticeGraph 1).Walk p (corVtx k N j)), γ.IsPath ∧
        corWalkIn (corStripEdges k 0 N) γ ∧
        corExit k N f ω p = (((walkCost ω γ : ℝ) + f j : ℝ) : EReal) := by
  apply ae_all_iff.mpr
  intro p
  by_cases hp : corInStrip k 0 N p
  · exact (ae_corExit_eq_min_and_integrable_pow F hexp hzero P hP μ hμ κ hκ
      k N hk hN f hf p hp).1.mono fun _ hw _ => hw
  · exact ae_of_all _ fun _ h => (hp h).elim

theorem ae_corBest_eq_route_min (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) (k N : ℤ) (hk : |k| ≤ 1) (hN : 2 ≤ N)
    (S T : Finset ℤ) (hST : S.Nonempty ∨ T.Nonempty) (G H f : ℤ → ℝ)
    (hf : ∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) :
    ∀ᵐ ω ∂P, ∀ c : ℝ, ∃ (a : Bool) (i j : ℤ)
      (γ : (latticeGraph 1).Walk (corVtx k 0 i) (corVtx k N j)),
        (if a then i ∈ S else i ∈ T) ∧ γ.IsPath ∧ corWalkIn (corStripEdges k 0 N) γ ∧
        corBest k N (↑S) (↑T) G H f c ω =
          (((if a then G i else H i + c) + (walkCost ω γ : ℝ) + f j : ℝ) : EReal) := by
  filter_upwards [ae_corContact_exits F hexp hzero P hP μ hμ κ hκ k N hk hN f hf]
    with ω hExit c
  have hN₀ : 0 ≤ N := by omega
  rw [corBest_eq_min_familyBest k N hN₀ S T G H f c ω (fun x hx => by
    obtain ⟨_, _, _, _, he⟩ := hExit x hx
    rw [he]
    exact EReal.coe_ne_bot _)]
  have leftRoute (hS : S.Nonempty)
      (hle : corFamilyBest k N (↑S) G f 0 ω ≤ corFamilyBest k N (↑T) H f c ω) :
      ∃ (a : Bool) (i j : ℤ) (γ : (latticeGraph 1).Walk (corVtx k 0 i) (corVtx k N j)),
        (if a then i ∈ S else i ∈ T) ∧ γ.IsPath ∧ corWalkIn (corStripEdges k 0 N) γ ∧
        min (corFamilyBest k N (↑S) G f 0 ω) (corFamilyBest k N (↑T) H f c ω) =
          (((if a then G i else H i + c) + (walkCost ω γ : ℝ) + f j : ℝ) : EReal) := by
    obtain ⟨i, hi, j, γ, hp, hs, he⟩ := exists_corFamilyBest_eq_route ω hS G f 0
      (fun i _ => hExit _ (cor_contact_inStrip_left hN₀ i))
    exact ⟨true, i, j, γ, hi, hp, hs, by simpa only [min_eq_left hle, add_zero, ite_true] using he⟩
  have rightRoute (hT : T.Nonempty)
      (hle : corFamilyBest k N (↑T) H f c ω ≤ corFamilyBest k N (↑S) G f 0 ω) :
      ∃ (a : Bool) (i j : ℤ) (γ : (latticeGraph 1).Walk (corVtx k 0 i) (corVtx k N j)),
        (if a then i ∈ S else i ∈ T) ∧ γ.IsPath ∧ corWalkIn (corStripEdges k 0 N) γ ∧
        min (corFamilyBest k N (↑S) G f 0 ω) (corFamilyBest k N (↑T) H f c ω) =
          (((if a then G i else H i + c) + (walkCost ω γ : ℝ) + f j : ℝ) : EReal) := by
    obtain ⟨i, hi, j, γ, hp, hs, he⟩ := exists_corFamilyBest_eq_route ω hT H f c
      (fun i _ => hExit _ (cor_contact_inStrip_left hN₀ i))
    exact ⟨false, i, j, γ, hi, hp, hs, by simpa only [min_eq_right hle, Bool.false_eq_true,
      ite_false] using he⟩
  rcases S.eq_empty_or_nonempty with rfl | hs
  · apply rightRoute (hST.resolve_left (by simp))
    rw [Finset.coe_empty, corFamilyBest_empty]
    exact le_top
  rcases T.eq_empty_or_nonempty with rfl | ht
  · apply leftRoute hs
    rw [Finset.coe_empty, corFamilyBest_empty]
    exact le_top
  rcases le_total (corFamilyBest k N (↑S) G f 0 ω) (corFamilyBest k N (↑T) H f c ω) with hl | hr
  · exact leftRoute hs hl
  · exact rightRoute ht hr

theorem corFamilyBest_le_route {k N : ℤ} (ω : Config 1) {I : Finset ℤ}
    (G f : ℤ → ℝ) (c : ℝ) {i j : ℤ} (hi : i ∈ I)
    {γ : (latticeGraph 1).Walk (corVtx k 0 i) (corVtx k N j)}
    (hγ : corWalkIn (corStripEdges k 0 N) γ) :
    corFamilyBest k N (↑I) G f c ω ≤
      (((G i + c) + (walkCost ω γ : ℝ) + f j : ℝ) : EReal) := by
  refine (iInf_le _ (⟨i, hi⟩ : (↑I : Set ℤ))).trans ((iInf_le _ j).trans ?_)
  calc
    _ ≤ ((G i + c : ℝ) : EReal) + (walkCost ω γ : EReal) + (f j : EReal) :=
      add_le_add_left (add_le_add_right
        (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (corTimeIn_le_walkCost ω hγ)) _) _
    _ = _ := by
      rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_add, ← EReal.coe_add]

theorem corContact_witness_route {k N : ℤ} (hN : 0 ≤ N) (ω : Config 1)
    {S T I : Finset ℤ} {G H f g : ℤ → ℝ} {h c l : ℝ} {p x : Vertex 1}
    (hp : corContact k N S T G H f h c ω p) (hx : corInStrip k 0 N x)
    (hd : (corTime k 0 N ω p x : EReal) ≤ (h : EReal))
    (hwin : corArrivalMin k N (↑S) (↑T) G H c ω x = corArrival k N (↑I) g l ω x)
    (hfin : corArrival k N (↑I) g l ω x < ⊤)
    (hg : ∀ u v : Vertex 1, corInStrip k 0 N u → corInStrip k 0 N v →
      ∃ γ : (latticeGraph 1).Walk u v, corWalkIn (corStripEdges k 0 N) γ ∧
        (walkCost ω γ : ℝ≥0∞) = corTime k 0 N ω u v)
    (ht : ∃ (j : ℤ) (γ : (latticeGraph 1).Walk p (corVtx k N j)),
      corWalkIn (corStripEdges k 0 N) γ ∧
        corExit k N f ω p = (((walkCost ω γ : ℝ) + f j : ℝ) : EReal)) :
    ∃ i ∈ I, ∃ (j : ℤ) (γ : (latticeGraph 1).Walk (corVtx k 0 i) (corVtx k N j)),
      corWalkIn (corStripEdges k 0 N) γ ∧ p ∈ γ.support ∧
        (((g i + l) + (walkCost ω γ : ℝ) + f j : ℝ) : EReal) ≤
          corBest k N (↑S) (↑T) G H f c ω + ((3 * h : ℝ) : EReal) := by
  obtain ⟨i, hi, _, hA⟩ := exists_corArrival_eq_offer_of_lt_top k N ω g l x hfin
  obtain ⟨α, hsα, hα⟩ := hg _ _ (cor_contact_inStrip_left hN i) hx
  obtain ⟨β, hsβ, hβ⟩ := hg _ _ hx hp.1
  obtain ⟨j, δ, hsδ, hδ⟩ := ht
  let γ := (α.append β).append δ
  refine ⟨i, hi, j, γ, (hsα.append hsβ).append hsδ,
    (Walk.mem_support_append_iff _ _).mpr (Or.inr δ.start_mem_support), ?_⟩
  have hβr : (((walkCost ω β : ℝ)) : EReal) ≤ (h : EReal) := by
    rw [← EReal.coe_nnreal_eq_coe_real, hβ]
    simpa only [corTime, corTimeIn_symm (corStripEdges k 0 N) ω x p] using hd
  have hD := (corArrivalMin_le_add k N S T G H c ω p x).trans (add_le_add_right hd _)
  rw [hwin] at hD
  rw [← hα, EReal.coe_nnreal_eq_coe_real] at hA
  calc
    _ = corArrival k N (↑I) g l ω x + (((walkCost ω β : ℝ)) : EReal) + corExit k N f ω p := by
      rw [hA, hδ]
      simp only [γ, walkCost_append, NNReal.coe_add, EReal.coe_add]
      ac_rfl
    _ ≤ (corArrivalMin k N (↑S) (↑T) G H c ω p + (h : EReal)) + (h : EReal) +
        corExit k N f ω p := add_le_add_left (add_le_add hD hβr) _
    _ = corArrivalMin k N (↑S) (↑T) G H c ω p + corExit k N f ω p +
        ((h : EReal) + (h : EReal)) := by ac_rfl
    _ ≤ (corBest k N (↑S) (↑T) G H f c ω + (h : EReal)) + ((h : EReal) + (h : EReal)) :=
      add_le_add_left hp.2.1 _
    _ = _ := by
      rw [add_assoc, ← EReal.coe_add, ← EReal.coe_add]
      congr 2
      ring

theorem corContact_band_of_familyBest {k N : ℤ} (hN : 0 ≤ N) (ω : Config 1)
    {S T : Finset ℤ} {G H f : ℤ → ℝ} {u v h c : ℝ} {p : Vertex 1}
    (hu : corFamilyBest k N (↑S) G f 0 ω = (u : EReal))
    (hv : corFamilyBest k N (↑T) H f 0 ω = (v : EReal))
    (hp : corContact k N S T G H f h c ω p)
    (hg : ∀ x y : Vertex 1, corInStrip k 0 N x → corInStrip k 0 N y →
      ∃ γ : (latticeGraph 1).Walk x y, corWalkIn (corStripEdges k 0 N) γ ∧
        (walkCost ω γ : ℝ≥0∞) = corTime k 0 N ω x y)
    (ht : ∀ x : Vertex 1, corInStrip k 0 N x →
      ∃ (j : ℤ) (γ : (latticeGraph 1).Walk x (corVtx k N j)),
        corWalkIn (corStripEdges k 0 N) γ ∧
          corExit k N f ω x = (((walkCost ω γ : ℝ) + f j : ℝ) : EReal)) :
    |u - v - c| ≤ 3 * h := by
  obtain ⟨x, y, hx, hy, hxD, hyD, hxA, hyA⟩ := hp.2.2
  obtain ⟨i, hi, j, γ, hs, _, hcost⟩ := corContact_witness_route hN ω hp hx hxD
    (show corArrivalMin k N (↑S) (↑T) G H c ω x = _ from min_eq_left hxA.le)
    (hxA.trans_le le_top) hg (ht p hp.1)
  obtain ⟨i', hi', j', γ', hs', _, hcost'⟩ := corContact_witness_route hN ω hp hy hyD
    (show corArrivalMin k N (↑S) (↑T) G H c ω y = _ from min_eq_right hyA.le)
    (hyA.trans_le le_top) hg (ht p hp.1)
  have he := corBest_eq_min_familyBest k N hN S T G H f c ω (fun z hz => by
    obtain ⟨_, _, _, he⟩ := ht z hz
    rw [he]
    exact EReal.coe_ne_bot _)
  have h₁ := (corFamilyBest_le_route ω G f 0 hi hs).trans hcost
  have h₂ := (corFamilyBest_le_route ω H f c hi' hs').trans hcost'
  rw [corFamilyBest_add_lag k N ω T H f c, hu, hv, ← EReal.coe_add] at he
  rw [he, hu] at h₁
  rw [he, corFamilyBest_add_lag k N ω T H f c, hv, ← EReal.coe_add] at h₂
  have h₁' := h₁.trans (add_le_add_left (min_le_right (u : EReal) ((v + c : ℝ) : EReal)) _)
  have h₂' := h₂.trans (add_le_add_left (min_le_left (u : EReal) ((v + c : ℝ) : EReal)) _)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h₁' h₂'
  exact abs_le.mpr ⟨by linarith only [h₂'], by linarith only [h₁']⟩

theorem ae_corContact_band (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) (k N : ℤ) (hk : |k| ≤ 1) (hN : 2 ≤ N)
    (S T : Finset ℤ) (G H f : ℤ → ℝ)
    (hST : corOrderedOffers S T G H (corVertical μ k - κ))
    (hf : ∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) :
    ∀ᵐ ω ∂P, ∃ u v : ℝ,
      corBest k N (↑S) ∅ G H f 0 ω = (u : EReal) ∧
      corBest k N ∅ (↑T) G H f 0 ω = (v : EReal) ∧
      ∀ (h c : ℝ) (p : Vertex 1), 0 ≤ h → corContact k N S T G H f h c ω p →
        |u - v - c| ≤ 3 * h := by
  have hN₀ : 0 ≤ N := by omega
  obtain ⟨hS, hT⟩ := corOrderedOffers_nonempty hST
  filter_upwards [ae_corContact_exits F hexp hzero P hP μ hμ κ hκ k N hk hN f hf,
    ae_cor_cost_ball_finite_and_timeIn_attained F hzero P hP]
    with ω ht hg
  obtain ⟨i, _, j, γ, _, _, h₁⟩ := exists_corFamilyBest_eq_route ω hS G f 0
    (fun t _ => ht _ (cor_contact_inStrip_left hN₀ t))
  obtain ⟨i', _, j', γ', _, _, h₂⟩ := exists_corFamilyBest_eq_route ω hT H f 0
    (fun t _ => ht _ (cor_contact_inStrip_left hN₀ t))
  have he (z : Vertex 1) (hz : corInStrip k 0 N z) : corExit k N f ω z ≠ ⊥ := by
    obtain ⟨_, _, _, _, he⟩ := ht z hz
    rw [he]
    exact EReal.coe_ne_bot _
  refine ⟨_, _, ?_, ?_, fun h c p _ hp => corContact_band_of_familyBest hN₀ ω h₁ h₂ hp ?_ ?_⟩
  · have hb := corBest_eq_min_familyBest k N hN₀ S ∅ G H f 0 ω he
    rw [Finset.coe_empty, corFamilyBest_empty, min_eq_left le_top, h₁] at hb
    exact hb
  · have hb := corBest_eq_min_familyBest k N hN₀ ∅ T G H f 0 ω he
    rw [Finset.coe_empty, corFamilyBest_empty, min_eq_right le_top, h₂] at hb
    exact hb
  · intro x y hx hy
    obtain ⟨γ, _, hs, hc⟩ := hg.2 _ _ _ (corTime_lt_top hk (by simpa using hN) ω hx hy)
    exact ⟨γ, hs, hc⟩
  · intro x hx
    obtain ⟨j, γ, _, hs, hc⟩ := ht x hx
    exact ⟨j, γ, hs, hc⟩

end FPPLattice
