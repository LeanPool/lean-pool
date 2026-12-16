/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
import LeanPool.FPPFluctuations.Lattice.PowPatch.Arrival
import LeanPool.FPPFluctuations.Lattice.PowPatch.Geodesic
import LeanPool.FPPFluctuations.Lattice.PowPatch.Routes
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! A point reached earlier than the switch from the upper prefix has strict type two
when every lower prefix meets the switch route (pl:1515). -/

public section

open scoped ENNReal NNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph StripCompetition

theorem side_strictSecond_of_prefix_meets {μ : PtNorm 1} {n K : ℕ} {A₀ a κ l lag : ℝ}
    {I₁ I₂ : Finset ℤ} {g₁ g₂ f : ℤ → ℝ} {ω : Config 1} {i j y : ℤ}
    {Q : (latticeGraph 1).Walk (vtx 0 j) (vtx n y)} {r : ℕ}
    {γ : (latticeGraph 1).Walk (vtx 0 i) (Q.getVert (r + 1))}
    {γ' : (latticeGraph 1).Walk (Q.getVert (r + 1)) (vtx n y)}
    (hswitch : IsSwitchConfig n I₁ I₂ g₁ g₂ f lag ω i j y Q r γ γ')
    (hord : PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f) (hn : 2 ≤ n) (hA₀ : 0 < A₀) (ha : 0 < a)
    (hreg : PowRegularFrom μ n (Q.getVert r) K A₀ a l ω)
    {k : ℕ} (hkr : k ≤ r) {x : Vertex 1} (hx : InStrip 0 n x)
    (hshort : (stripTime 0 n ω (Q.getVert k) x).toReal + 3 <
      (stripTime 0 n ω (Q.getVert k) (Q.getVert r)).toReal)
    (hmeets : ∀ i' < j, ∀ P : (latticeGraph 1).Walk (vtx 0 i') x, IsStripWalk 0 n P →
      ∃ w ∈ P.support, w ∈ Q.support) :
    PowStrictSecond n I₁ I₂ g₁ g₂ lag ω x := by
  obtain ⟨hr, hties, hi, hj, _, hQ, hQcost, hQadjust, hfamily, hbefore, _⟩ := hswitch
  let C := powCompetition n I₁ I₂ g₁ g₂ f
  let z := Q.getVert r
  let w := Q.getVert k
  have hI₁ : C.I₁.Nonempty := ⟨i, hi⟩
  have hI₂ : C.I₂.Nonempty := ⟨j, hj⟩
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hnC : 2 ≤ C.N := hn'
  have hSrc (b : ℤ) : InStrip 0 n (vtx 0 b) := ⟨le_rfl, Int.natCast_nonneg n⟩
  have hQstrip (m : ℕ) : InStrip 0 n (Q.getVert m) :=
    contact_support_inStrip Q hQ (hSrc j) (Walk.getVert_mem_support Q m)
  have hz : InStrip 0 n z := hQstrip r
  have hw : InStrip 0 n w := hQstrip k
  have hlag (v : Vertex 1) : C.A₂ ω lag v = famArrival n ω I₂ g₂ v + (lag : EReal) :=
    powPatch_famArrival_add_lag n ω I₂ g₂ lag v
  have hA₂ (m : ℕ) : C.A₂ ω lag (Q.getVert m) = ((g₂ j + lag : ℝ) : EReal) +
      (stripTime 0 n ω (vtx 0 j) (Q.getVert m) : EReal) := by
    rw [hlag, hfamily _ (Walk.getVert_mem_support Q m), EReal.coe_add]
    ac_rfl
  have hstrict (m : ℕ) (hm : m ≤ r) : C.A₂ ω lag (Q.getVert m) < C.A₁ ω (Q.getVert m) := by
    rw [hlag]
    exact hbefore m hm
  have hD (m : ℕ) (hm : m ≤ r) : C.D ω lag (Q.getVert m) = ((g₂ j + lag : ℝ) : EReal) +
      (stripTime 0 n ω (vtx 0 j) (Q.getVert m) : EReal) :=
    (min_eq_right (hstrict m hm).le).trans (hA₂ m)
  have hA₂start : C.A₂ ω lag (vtx 0 j) = ((g₂ j + lag : ℝ) : EReal) := by
    simpa only [Walk.getVert_zero, stripTime_self, EReal.coe_ennreal_zero, add_zero] using hA₂ 0
  obtain ⟨hpre, hpost, hcpre, hcpost⟩ := powPatch_strip_split Q hQ hQcost r
  have htail (m : ℕ) (hm : r < m) (hmQ : m ≤ Q.length) :
      C.D ω lag z ≤ C.D ω lag (Q.getVert m) + (3 : EReal) := by
    let tail := Q.drop r
    let t := m - r
    have he : tail.getVert t = Q.getVert m := by rw [Walk.drop_getVert, Nat.add_sub_of_le hm.le]
    obtain ⟨_, hposts, _, _⟩ := powPatch_strip_split tail hpost hcpost t
    have hpreD : C.D ω lag z ≤ ((g₂ j + lag + (walkCost ω (Q.take r) : ℝ) : ℝ) : EReal) := by
      have hreal : ((walkCost ω (Q.take r) : ℝ≥0∞) : EReal) =
          ((walkCost ω (Q.take r) : ℝ) : EReal) := by
        rw [← ENNReal.coe_toReal, EReal.coe_ennreal_toReal ENNReal.coe_ne_top]
      rw [hD r le_rfl, ← hcpre, hreal]
      exact (EReal.coe_add (g₂ j + lag) (walkCost ω (Q.take r) : ℝ)).symm.le
    have hcomp : ((g₂ j + lag + (walkCost ω (((Q.take r).append (tail.take t)).append (tail.drop
      t)) : ℝ)
        + f y : ℝ) : EReal) ≤ C.U ω lag + (3 : EReal) := by
      rw [← Walk.append_assoc, tail.append_take_drop_eq, Q.append_take_drop_eq]
      exact hQadjust
    rw [← he]
    exact powPatch_arrival_lower_of_near_route (Q.take r) (tail.take t) (tail.drop t) hposts
      (he.symm ▸ hQstrip m) hnC hI₁ hI₂ hpreD hcomp
  have hwpre : w ∈ (Q.take r).support := by
    refine Walk.mem_support_iff_exists_getVert.mpr ⟨k, ?_, ?_⟩
    · rw [Walk.take_getVert, min_eq_right hkr]
    · rw [Walk.take_length]
      exact le_min hkr (hkr.trans hr.le)
  have hadd := contactDist_add_of_mem_support hnC ω (hSrc j) hz (Q.take r) hpre hcpre hwpre
  have hDeq (m : ℕ) (hm : m ≤ r) :
      (C.D ω lag (Q.getVert m)).toReal = g₂ j + lag + contactDist n ω (vtx 0 j) (Q.getVert m) := by
    apply EReal.coe_injective
    rw [EReal.coe_add, contactD_coe hnC hI₁ ω lag (hQstrip m),
      contactDist_coe hn' ω (hSrc j) (hQstrip m), hD m hm]
  have hDw := hDeq k hkr
  have hDz := hDeq r le_rfl
  have hDx := contactD_le_add_dist hnC hI₁ ω lag hw hx
  change (C.D ω lag x).toReal ≤ (C.D ω lag w).toReal + contactDist n ω w x at hDx
  change contactDist n ω w x + 3 < contactDist n ω w z at hshort
  change contactDist n ω (vtx 0 j) w + contactDist n ω w z = contactDist n ω (vtx 0 j) z at hadd
  have hdrop : C.D ω lag x + (3 : EReal) < C.D ω lag z := by
    have hh : (C.D ω lag x).toReal + 3 < (C.D ω lag z).toReal := by
      linarith only [hshort, hadd, hDw, hDz, hDx]
    rw [← EReal.coe_lt_coe_iff, EReal.coe_add, contactD_coe hnC hI₁ ω lag hx,
      contactD_coe hnC hI₁ ω lag hz] at hh
    exact hh
  have hfirsttie : C.A₁ ω x ≠ C.A₂ ω lag x := by
    have hh := hties x x hx hx
    rw [powPatch_offerTime_eq_famArrival n ω I₁ g₁ x,
      powPatch_offerTime_eq_famArrival n ω I₂ (fun k => g₂ k + lag) x] at hh
    exact hh
  have hgeo (b : ℤ) : ∃ P : (latticeGraph 1).Walk (vtx 0 b) x, IsStripWalk 0 n P ∧
      (walkCost ω P : ℝ≥0∞) = stripTime 0 n ω (vtx 0 b) x := by
    obtain ⟨P, hp, _, hpc⟩ := powPatch_exists_strip_geodesic hn hA₀ ha hz hreg (hSrc b) hx
    exact ⟨P, hp, hpc⟩
  have hlabel := powPatch_second_of_lower_prefix_meets Q r hord hI₁ hj hgeo hA₂start
    hstrict htail hdrop hfirsttie hmeets
  change C.A₂ ω lag x < C.A₁ ω x at hlabel
  rw [hlag] at hlabel
  exact hlabel

end FPPCurvature
