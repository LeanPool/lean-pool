/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
import LeanPool.FPPFluctuations.Lattice.Contact.Bounds
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPFluctuations.Lattice.Contact.Prefixes
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Ordered minimizing prefixes and their arrival bounds at a switch. -/

public section

open scoped ENNReal NNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

private theorem powPatch_le_source {N : ℤ} {ω : Config 1} {I : Finset ℤ}
    (G : ℤ → ℝ) {k : ℤ} (hk : k ∈ I) : famArrival N ω I G (vtx 0 k) ≤ (G k : EReal) := by
  simpa only [stripTime_self, EReal.coe_ennreal_zero, add_zero] using
    famArrival_le_offer N ω G hk (vtx 0 k)

/-- A start active for the first family is below an active start of the second, when each
start is of its own strict type and the two families have ordered offers. -/
theorem powPatch_lt_of_active_ordered_starts {μ : PtNorm 1} {n : ℕ} {κ lag : ℝ}
    {I J : Finset ℤ} {G H f : ℤ → ℝ} {ω : Config 1} {i j : ℤ}
    (hord : PowOrderedOffers μ κ I J G H f) (hi : i ∈ I) (hj : j ∈ J)
    (hfirst : (G i : EReal) < (powCompetition n I J G H f).A₂ ω lag (vtx 0 i))
    (hsecond : ((H j + lag : ℝ) : EReal) < (powCompetition n I J G H f).A₁ ω (vtx 0 j)) :
    i < j := by
  rcases hord.2 with ⟨i₀, j₀, hij, hI, hJ⟩ | ⟨_, _, _, _, hIJ, hmono, _, _⟩
  · rw [hI, Finset.mem_singleton] at hi
    rw [hJ, Finset.mem_singleton] at hj
    simpa only [hi, hj] using hij
  · have hi' : i ∈ J := hIJ.symm ▸ hi
    have hj' : j ∈ I := hIJ ▸ hj
    have h₁ := EReal.coe_lt_coe_iff.mp
      (hfirst.trans_le (powPatch_le_source (fun k => H k + lag) hi'))
    have h₂ := EReal.coe_lt_coe_iff.mp (hsecond.trans_le (powPatch_le_source G hj'))
    by_contra! hji
    have hm := hmono.monotoneOn hj' hi hji
    change G j - H j ≤ G i - H i at hm
    linarith only [hm, h₁, h₂]

/-- A strict minimizing prefix has arrival everywhere bounded by the arrival at its endpoint. -/
theorem powPatch_D_le_endpoint_of_minimizing_first {K : StripCompetition} {ω : Config 1}
    {c : ℝ} {i : ℤ} {x : Vertex 1} (hi : i ∈ K.I₁)
    (p : (latticeGraph 1).Walk (vtx 0 i) x) (hp : IsStripWalk 0 K.N p)
    (hc : (K.G₁ i : EReal) + ((walkCost ω p : ℝ≥0∞) : EReal) = K.A₁ ω x)
    (hx : K.A₁ ω x < K.A₂ ω c x) :
    ∀ w ∈ p.support, K.A₁ ω w < K.A₂ ω c w ∧ K.D ω c w ≤ K.D ω c x := by
  classical
  intro w hw
  have ht := K.A₁_lt_A₂_of_mem_support ω c hi p hp hc hx hw
  refine ⟨ht, ?_⟩
  rw [StripCompetition.D, StripCompetition.D, min_eq_left ht.le, min_eq_left hx.le, ← hc]
  let pre := p.takeUntil w hw
  let post := p.dropUntil w hw
  have hpre : IsStripWalk 0 K.N pre := fun d hd => hp d (p.darts_takeUntil_subset_darts hw hd)
  have heq : walkCost ω pre + walkCost ω post = walkCost ω p := by
    rw [← walkCost_append]
    exact congrArg (walkCost ω) (p.take_spec hw)
  have hcost : walkCost ω pre ≤ walkCost ω p := by rw [← heq]; exact le_self_add
  exact (famArrival_le_offer K.N ω K.G₁ hi w).trans (add_le_add_right
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr ((stripTime_le_walkCost _ _ _ _ hpre).trans
      (ENNReal.coe_le_coe.mpr hcost))) _)

/-- A strip route within cost `h` of the competition minimum bounds the arrival deficit at a
vertex of the route by `h`, when compared with an earlier active arrival. -/
theorem powPatch_arrival_lower_of_near_route {K : StripCompetition} {ω : Config 1} {c g h : ℝ}
    {s z w : Vertex 1} {y : ℤ} (pre : (latticeGraph 1).Walk s z)
    (center : (latticeGraph 1).Walk z w) (suffix : (latticeGraph 1).Walk w (vtx K.N y))
    (hs : IsStripWalk 0 K.N suffix) (hw : InStrip 0 K.N w) (hN : 2 ≤ K.N)
    (hI₁ : K.I₁.Nonempty) (hI₂ : K.I₂.Nonempty)
    (hz : K.D ω c z ≤ ((g + (walkCost ω pre : ℝ) : ℝ) : EReal))
    (hroute : ((g + (walkCost ω ((pre.append center).append suffix) : ℝ) + K.F y : ℝ) : EReal)
      ≤ K.U ω c + (h : EReal)) :
    K.D ω c z ≤ K.D ω c w + (h : EReal) := by
  let price : ℝ := (walkCost ω suffix : ℝ) + K.F y
  have hcost : (stripTime 0 K.N ω w (vtx K.N y) : EReal) ≤
      ((walkCost ω suffix : ℝ) : EReal) := by
    rw [← ENNReal.coe_toReal, EReal.coe_ennreal_toReal ENNReal.coe_ne_top]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (stripTime_le_walkCost _ _ _ _ hs)
  have hV : K.V ω w ≤ (price : EReal) := by
    exact (iInf_le _ y).trans (by rw [EReal.coe_add]; exact add_le_add_left hcost _)
  have hU := (K.U_le_D_add_V hN hI₁ hI₂ ω c hw).trans (add_le_add_right hV _)
  have hob : ((g + (walkCost ω pre : ℝ) + price : ℝ) : EReal) ≤ K.U ω c + (h : EReal) := by
    refine le_trans (EReal.coe_le_coe_iff.mpr ?_) hroute
    simp only [walkCost_append, NNReal.coe_add, price]
    linarith only [NNReal.coe_nonneg (walkCost ω center)]
  have hcompare := hob.trans (add_le_add_left hU (h : EReal))
  rw [EReal.coe_add, add_right_comm (K.D ω c w) (price : EReal) (h : EReal)] at hcompare
  exact hz.trans ((EReal.addLECancellable_coe price).add_le_add_iff_right.mp hcompare)

/-- A strict first arrival at `x` cannot occur when each lower prefix meets the switch route
and the arrival at `x` is below the lower bound along the strict first suffix. -/
theorem powPatch_second_of_lower_prefix_meets {μ : PtNorm 1} {n : ℕ} {κ c h : ℝ}
    {I J : Finset ℤ} {G H f : ℤ → ℝ} {ω : Config 1} {j y : ℤ}
    (q : (latticeGraph 1).Walk (vtx 0 j) (vtx n y)) (r : ℕ)
    (hord : PowOrderedOffers μ κ I J G H f) (hI : I.Nonempty) (hj : j ∈ J)
    {x : Vertex 1}
    (hgeo : ∀ i : ℤ, ∃ p : (latticeGraph 1).Walk (vtx 0 i) x, IsStripWalk 0 n p ∧
      (walkCost ω p : ℝ≥0∞) = stripTime 0 n ω (vtx 0 i) x)
    (hactive : (powCompetition n I J G H f).A₂ ω c (vtx 0 j) = ((H j + c : ℝ) : EReal))
    (hbefore : ∀ s ≤ r, (powCompetition n I J G H f).A₂ ω c (q.getVert s) <
      (powCompetition n I J G H f).A₁ ω (q.getVert s))
    (hafter : ∀ s, r < s → s ≤ q.length → (powCompetition n I J G H f).D ω c (q.getVert r) ≤
      (powCompetition n I J G H f).D ω c (q.getVert s) + (h : EReal))
    (hdrop : (powCompetition n I J G H f).D ω c x + (h : EReal) <
      (powCompetition n I J G H f).D ω c (q.getVert r))
    (hnt : (powCompetition n I J G H f).A₁ ω x ≠ (powCompetition n I J G H f).A₂ ω c x)
    (hmeets : ∀ i < j, ∀ p : (latticeGraph 1).Walk (vtx 0 i) x, IsStripWalk 0 n p →
      ∃ w ∈ p.support, w ∈ q.support) :
    (powCompetition n I J G H f).A₂ ω c x < (powCompetition n I J G H f).A₁ ω x := by
  let K := powCompetition n I J G H f
  refine (lt_or_gt_of_ne hnt).resolve_left ?_
  intro hfirst
  obtain ⟨i, hi, hmin⟩ := exists_famArrival_eq_offer K.N ω (show K.I₁.Nonempty from hI) K.G₁ x
  obtain ⟨p, hp, hcost⟩ := hgeo i
  have hcost' : (K.G₁ i : EReal) + ((walkCost ω p : ℝ≥0∞) : EReal) = K.A₁ ω x := by
    rw [hcost]
    exact hmin.symm
  have hs := powPatch_D_le_endpoint_of_minimizing_first hi p hp hcost' hfirst
  have hsecond := hbefore 0 (Nat.zero_le r)
  rw [Walk.getVert_zero, hactive] at hsecond
  have hstart : (K.G₁ i : EReal) ≤ K.A₁ ω (vtx 0 i) := by
    have h := famArrival_le_add K.N ω K.I₁ K.G₁ (vtx 0 i) x
    have hc : (walkCost ω p : ℝ≥0∞) = stripTime 0 K.N ω (vtx 0 i) x := hcost
    rw [hmin, ← hc, ← EReal.coe_ennreal_toReal ENNReal.coe_ne_top] at h
    exact (EReal.addLECancellable_coe _).add_le_add_iff_right.mp h
  have hip := powPatch_lt_of_active_ordered_starts hord hi hj
    (hstart.trans_lt (hs _ p.start_mem_support).1) hsecond
  obtain ⟨w, hw, hwq⟩ := hmeets i hip p hp
  obtain ⟨s, rfl, hslen⟩ := Walk.mem_support_iff_exists_getVert.mp hwq
  rcases le_or_gt s r with hsr | hsr
  · exact (hs _ hw).1.not_gt (hbefore s hsr)
  · exact hdrop.not_ge ((hafter s hsr hslen).trans (add_le_add_left (hs _ hw).2 _))

/-- The exploration offer over source vertices equals the family offer over source heights. -/
theorem powPatch_offerTime_eq_famArrival (n : ℕ) (ω : Config 1) (I : Finset ℤ)
    (G : ℤ → ℝ) (x : Vertex 1) :
    offerTime 0 n ω (I.image (vtx 0)) (fun s => G (s.2 0)) x = famArrival n ω I G x := by
  classical
  apply le_antisymm
  · refine le_iInf₂ fun i hi => ?_
    exact iInf₂_le (vtx 0 i) (Finset.mem_image_of_mem _ hi)
  · refine le_iInf₂ fun v hv => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact famArrival_le_offer n ω G hi x

/-- Adding a constant to all starting offers adds that constant to the family arrival. -/
theorem powPatch_famArrival_add_lag (n : ℕ) (ω : Config 1) (I : Finset ℤ)
    (G : ℤ → ℝ) (c : ℝ) (x : Vertex 1) :
    famArrival n ω I (fun i => G i + c) x = famArrival n ω I G x + (c : EReal) := by
  apply le_antisymm
  · apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _))
      (Or.inl (EReal.coe_ne_top _))).mp
    refine le_iInf₂ fun i hi => ?_
    apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _))
      (Or.inl (EReal.coe_ne_top _))).mpr
    simpa only [EReal.coe_add, add_right_comm] using famArrival_le_offer n ω (fun i => G i + c) hi x
  · refine le_iInf₂ fun i hi => ?_
    simpa only [EReal.coe_add, add_right_comm] using add_le_add_left
      (famArrival_le_offer n ω G hi x) (c : EReal)

end FPPLattice
