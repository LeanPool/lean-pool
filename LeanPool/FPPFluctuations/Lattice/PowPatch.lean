/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowPatch.Defs
public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.PowPatch.Arrival
import LeanPool.FPPFluctuations.Lattice.PowPatch.BandArrival
import LeanPool.FPPFluctuations.Lattice.PowPatch.BandSide
import LeanPool.FPPFluctuations.Lattice.PowPatch.Geodesic
import LeanPool.FPPFluctuations.Lattice.PowPatch.InteriorDirection
import LeanPool.FPPFluctuations.Lattice.PowPatch.LastApproach
import LeanPool.FPPFluctuations.Lattice.PowPatch.Routes
import LeanPool.FPPFluctuations.Lattice.PowPatch.TerminalDirection
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! The local switch patch of power.tex, lines 419–459. -/

public section

open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

theorem pow_switch_patch_of_regularFrom
    (μ : PtNorm 1) (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) (hC1 : IsC1HolderOnCircle μ
        (1 / 4))
    (K : ℕ) (A a : ℝ) (hA : 0 < A) (ha : 0 < a) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ η S₀ : ℝ, 0 < η ∧ 1 ≤ S₀ ∧ ∀ S : ℝ, S₀ ≤ S →
      ∀ (n : ℕ) (I₁ I₂ : Finset ℤ) (g₁ g₂ : ℤ → ℝ) (κ t p lag : ℝ) (ψ : ℤ → ℝ),
      2 ≤ n → 0 < κ → |t| ≤ 3 / 2 → |p - deriv (slopeCost μ) t| ≤ η →
      (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
      let f := fun y : ℤ => -p * y + ψ y
      PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
      ∀ (ω : Config 1) (i j y : ℤ)
        (Q : (latticeGraph 1).Walk (vtx 0 j) (vtx n y)) (r : ℕ), r < Q.length →
      let z := Q.getVert r
      let z' := Q.getVert (r + 1)
      OfferNoTies 0 n ω (I₁.image (vtx 0)) (fun x => g₁ (x.2 0))
        (I₂.image (vtx 0)) (fun x => g₂ (x.2 0) + lag) →
      20 * S < (z.1 : ℝ) →
      (∀ x ∈ stripCompareBox z 1, PowRegularFrom μ n x K A a (Real.sqrt S) ω) →
      i ∈ I₁ → j ∈ I₂ →
      Q.IsPath → IsStripWalk 0 n Q → walkCost ω Q = stripTime 0 n ω (vtx 0 j) (vtx n y) →
      ((g₂ j + lag + (walkCost ω Q : ℝ) + f y : ℝ) : EReal) ≤
        (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + 3 →
      (∀ x ∈ Q.support, famArrival n ω I₂ g₂ x =
        (stripTime 0 n ω (vtx 0 j) x : EReal) + ↑(g₂ j)) →
      (∀ j' : ℕ, j' ≤ r → PowStrictSecond n I₁ I₂ g₁ g₂ lag ω (Q.getVert j')) →
      (∀ j' : ℕ, r < j' → j' ≤ Q.length → PowStrictFirst n I₁ I₂ g₁ g₂ lag ω (Q.getVert j')) →
      ∀ (γ : (latticeGraph 1).Walk (vtx 0 i) z')
        (γ' : (latticeGraph 1).Walk z' (vtx n y)),
      γ.IsPath → IsStripWalk 0 n γ → walkCost ω γ = stripTime 0 n ω (vtx 0 i) z' →
      famArrival n ω I₁ g₁ z' = (stripTime 0 n ω (vtx 0 i) z' : EReal) + ↑(g₁ i) →
      (∀ x ∈ γ.support, PowStrictFirst n I₁ I₂ g₁ g₂ lag ω x) →
      (∀ v : ℕ, v ≤ γ'.length → γ'.getVert v = Q.getVert (r + 1 + v)) →
      γ'.length = Q.length - (r + 1) →
      ((g₁ i + (walkCost ω (γ.append γ') : ℝ) + f y : ℝ) : EReal) ≤
        (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + 3 →
      ∃ v : Pt 1, ‖v‖ = 1 ∧ PowHalfLineNear Q r z v S ε ∧
        PowHalfLineNear (γ.append γ') γ.length z v S ε ∧
        ∀ x : Vertex 1, PowPatchBand z v S ε x →
          InStrip 0 n x ∧ PowStrictSecond n I₁ I₂ g₁ g₂ lag ω x := by
  obtain ⟨εL, SL, hεL, hSL, hlast⟩ := powPatch_last_approach μ A a hA ha
  obtain ⟨εD, SD, hεD, hSD, hdrop⟩ := powPatch_band_arrival_drop μ A a hA ha
  let ε₀ := min εL (min εD (1 / 100))
  refine ⟨ε₀, lt_min hεL (lt_min hεD (by norm_num)), ?_⟩
  intro ε hε hsmall
  have hεL' : ε ≤ εL := hsmall.trans (min_le_left _ _)
  have hεD' : ε ≤ εD := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε' : ε ≤ 1 / 100 := hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨η, ST, hη, _, hterminal⟩ := powPatch_terminal_halfLines μ hS hC1 A a ε hA ha hε
  obtain ⟨SF, _, hinterior⟩ := powPatch_interior_halfLines μ hS hC1 A a ε hA ha hε
  let S₀ := max (100 / ε) (max SL (max SD (max ST SF)))
  have hSL' : SL ≤ S₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hSD' : SD ≤ S₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hST' : ST ≤ S₀ := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hSF' : SF ≤ S₀ := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨η, S₀, hη, (by norm_num : (1 : ℝ) ≤ 12).trans (hSL.trans hSL'), ?_⟩
  intro S hS₀ n I₁ I₂ g₁ g₂ κ t p lag ψ hn _ hts hp hψ f hordered ω i j y Q r hr z z' hties
    hzleft hbox hi hj hpath hQ hQcost hQadjust hfamily hbefore hafter γ γ' _ hγ _ _ _
    hverts hlength hPadjust
  let C := powCompetition n I₁ I₂ g₁ g₂ f
  let P := γ.append γ'
  have hI₁ : C.I₁.Nonempty := ⟨i, hi⟩
  have hI₂ : C.I₂.Nonempty := ⟨j, hj⟩
  have hnC : 2 ≤ C.N := by
    change (2 : ℤ) ≤ n
    exact_mod_cast hn
  have hSrc (k : ℤ) : InStrip 0 n (vtx 0 k) := ⟨le_rfl, Int.natCast_nonneg n⟩
  have hQstrip (k : ℕ) : InStrip 0 n (Q.getVert k) :=
    contact_support_inStrip Q hQ (hSrc j) (Walk.getVert_mem_support Q k)
  have hz : InStrip 0 n z := hQstrip r
  have hreg := hbox z (stripCompare_mem_box (by simp : ‖point z - point z‖ ≤ (1 : ℕ)))
  have hscale : 100 ≤ ε * S := by
    have h := (div_le_iff₀ hε).mp ((le_max_left (100 / ε) _).trans hS₀)
    linarith only [h]
  have hSlarge : 100 ≤ S := by
    have hSpos : 0 ≤ S := (by norm_num : (0 : ℝ) ≤ 12).trans (hSL.trans (hSL'.trans hS₀))
    linarith only [hscale, mul_le_mul_of_nonneg_right hε' hSpos]
  have hγ' : IsStripWalk 0 n γ' := by
    rw [powPatch_suffix_eq_drop Q (r + 1) γ' hverts hlength]
    exact (powPatch_strip_split Q hQ hQcost (r + 1)).2.1
  have hP : IsStripWalk 0 n P := hγ.append hγ'
  have hQnear : PowNearTerminal n ω f j y Q 3 := powPatch_nearTerminal_of_le_famMin
    (g := fun k => g₂ k + lag) hj hQ
    (hQadjust.trans (add_le_add_left (min_le_right _ _) (3 : EReal)))
  have hPnear : PowNearTerminal n ω f i y P 3 := powPatch_nearTerminal_of_le_famMin hi hP
    (hPadjust.trans (add_le_add_left (min_le_left _ _) (3 : EReal)))
  have hPverts (k : ℕ) (hk : k ≤ Q.length - (r + 1)) :
      P.getVert (γ.length + k) = Q.getVert (r + 1 + k) := by
    rw [show P = γ.append γ' from rfl, Walk.getVert_append, ite_eq_right (by omega),
      Nat.add_sub_cancel_left]
    exact hverts k (by omega)
  have hPcut : ‖point (P.getVert γ.length) - point z‖ ≤ 1 := by
    rw [← Nat.add_zero γ.length, hPverts 0 (Nat.zero_le _), Nat.add_zero]
    exact (norm_point_sub_point_of_adj (Q.adj_getVert_succ hr).symm).le
  have hQcut : ‖point (Q.getVert r) - point z‖ ≤ 1 := by simp [z]
  have hdir : ∃ v : Pt 1, ‖v‖ = 1 ∧ PowHalfLineNear Q r z v S ε ∧
      PowHalfLineNear P γ.length z v S ε ∧ (10 * S ≤ (n : ℝ) - z.1 ∨ 1 / 2 ≤ v.fst) := by
    by_cases hface : 10 * S ≤ (n : ℝ) - z.1
    · obtain ⟨v, hv, hqv, hpv⟩ := hinterior Q P r γ.length hr (hSF'.trans hS₀) hzleft hface
        hreg hQnear hPnear (by rw [show P = γ.append γ' from rfl, Walk.length_append,
          hlength]) hPverts
      exact ⟨v, hv, hqv, hpv, Or.inl hface⟩
    · obtain ⟨hv, hvfst, h⟩ := hterminal ψ (hST'.trans hS₀) hn hz hzleft (le_of_not_ge hface)
        hreg hts hp hψ
      exact ⟨_, hv, h Q r hQcut hQnear, h P γ.length hPcut hPnear, Or.inr hvfst⟩
  obtain ⟨v, hv, hqv, hpv, hmargin⟩ := hdir
  refine ⟨v, hv, hqv, hpv, ?_⟩
  obtain ⟨s, hsr, hs₄, hs₄', hlast', hnoearly⟩ :=
    hlast hε hεL' (hSL'.trans hS₀) hr.le hzleft hv hqv hreg hQnear
  have hball (k : ℕ) (hsk : s ≤ k) (hkr : k ≤ r) : ‖point (Q.getVert k) - point z‖ ≤ 5 * S := by
    rcases hsk.eq_or_lt with he | hlt
    · rw [← he]
      exact hs₄'.trans (by linarith only [hSlarge])
    · exact (hlast' k hlt hkr).le.trans (by linarith only [hSlarge])
  have hlag (x : Vertex 1) : C.A₂ ω lag x = famArrival n ω I₂ g₂ x + (lag : EReal) :=
    powPatch_famArrival_add_lag n ω I₂ g₂ lag x
  have hA₂ (k : ℕ) : C.A₂ ω lag (Q.getVert k) = ((g₂ j + lag : ℝ) : EReal) +
      (stripTime 0 n ω (vtx 0 j) (Q.getVert k) : EReal) := by
    rw [hlag, hfamily _ (Walk.getVert_mem_support Q k), EReal.coe_add]
    ac_rfl
  have hstrict (k : ℕ) (hk : k ≤ r) : C.A₂ ω lag (Q.getVert k) < C.A₁ ω (Q.getVert k) := by
    rw [hlag]
    exact hbefore k hk
  have hD (k : ℕ) (hk : k ≤ r) : C.D ω lag (Q.getVert k) = ((g₂ j + lag : ℝ) : EReal) +
      (stripTime 0 n ω (vtx 0 j) (Q.getVert k) : EReal) :=
    (min_eq_right (hstrict k hk).le).trans (hA₂ k)
  have hA₂start : C.A₂ ω lag (vtx 0 j) = ((g₂ j + lag : ℝ) : EReal) := by
    simpa only [Walk.getVert_zero, stripTime_self, EReal.coe_ennreal_zero, add_zero] using hA₂ 0
  have htail (k : ℕ) (hk : r < k) (hkQ : k ≤ Q.length) :
      C.D ω lag z ≤ C.D ω lag (Q.getVert k) + (3 : EReal) := by
    let tail := Q.drop r
    let m := k - r
    have he : tail.getVert m = Q.getVert k := by rw [Walk.drop_getVert, Nat.add_sub_of_le hk.le]
    obtain ⟨_, htails, hcpre, hctail⟩ := powPatch_strip_split Q hQ hQcost r
    obtain ⟨_, hposts, _, _⟩ := powPatch_strip_split tail htails hctail m
    have hpreD : C.D ω lag z ≤ ((g₂ j + lag + (walkCost ω (Q.take r) : ℝ) : ℝ) : EReal) := by
      have hreal : ((walkCost ω (Q.take r) : ℝ≥0∞) : EReal) =
          ((walkCost ω (Q.take r) : ℝ) : EReal) := by
        rw [← ENNReal.coe_toReal, EReal.coe_ennreal_toReal ENNReal.coe_ne_top]
      rw [hD r le_rfl, ← hcpre, hreal]
      exact (EReal.coe_add (g₂ j + lag) (walkCost ω (Q.take r) : ℝ)).symm.le
    have hcomp : ((g₂ j + lag + (walkCost ω (((Q.take r).append (tail.take m)).append (tail.drop
      m)) : ℝ)
        + f y : ℝ) : EReal) ≤ C.U ω lag + (3 : EReal) := by
      rw [← Walk.append_assoc, tail.append_take_drop_eq, Q.append_take_drop_eq]
      exact hQadjust
    rw [← he]
    exact powPatch_arrival_lower_of_near_route (Q.take r) (tail.take m) (tail.drop m) hposts
      (he.symm ▸ hQstrip k) hnC hI₁ hI₂ hpreD hcomp
  intro x hx
  have hneigh (w : Vertex 1) (hw : ‖point w - point x‖ ≤ 5 * ε * S + 2) : InStrip 0 n w :=
    powPatch_band_neighborhood_inStrip hz hzleft hmargin hv hSlarge hε hε' hx hw
  have hsx : InStrip 0 n x := hneigh x (by simp [show 0 ≤ 5 * ε * S + 2 by positivity])
  have hfirsttie : C.A₁ ω x ≠ C.A₂ ω lag x := by
    have hh := hties x x hsx hsx
    rw [powPatch_offerTime_eq_famArrival n ω I₁ g₁ x,
      powPatch_offerTime_eq_famArrival n ω I₂ (fun k => g₂ k + lag) x] at hh
    exact hh
  have hd := hdrop Q hε hεD' (hSD'.trans hS₀) hn hI₁ hsr hr.le hv hQ hQcost hs₄ hball
    hqv hreg hsx hx hD
  have hmeet := powPatch_lower_prefix_meets Q hpath hQ hsr hr.le hv hε hε' hscale hs₄ hball hnoearly
    hneigh hqv hx
  have hgeo (k : ℤ) : ∃ p : (latticeGraph 1).Walk (vtx 0 k) x, IsStripWalk 0 n p ∧
      (walkCost ω p : ℝ≥0∞) = stripTime 0 n ω (vtx 0 k) x := by
    obtain ⟨p, hp, _, hpc⟩ := powPatch_exists_strip_geodesic hn hA ha hz hreg (hSrc k) hsx
    exact ⟨p, hp, hpc⟩
  have hlabel := powPatch_second_of_lower_prefix_meets Q r hordered hI₁ hj hgeo hA₂start
    hstrict htail hd hfirsttie hmeet
  change C.A₂ ω lag x < C.A₁ ω x at hlabel
  rw [hlag] at hlabel
  exact ⟨hsx, hlabel⟩

end FPPLattice
