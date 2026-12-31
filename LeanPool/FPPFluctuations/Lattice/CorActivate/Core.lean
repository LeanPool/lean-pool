/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorActivate.Defs
public import LeanPool.FPPFluctuations.Lattice.CorCoarse.Certificate
public import LeanPool.FPPFluctuations.Lattice.CorFill.Certificate
import LeanPool.FPPFluctuations.Lattice.CorActivate.Early
import LeanPool.FPPFluctuations.Lattice.CorActivate.Fine
import LeanPool.FPPFluctuations.Lattice.CorActivate.Gain
import LeanPool.FPPFluctuations.Lattice.CorActivate.Last
import LeanPool.FPPFluctuations.Lattice.CorActivate.Walk
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Geometry
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Regularity
import LeanPool.FPPFluctuations.Lattice.CorContact.Coercivity
import LeanPool.FPPFluctuations.Lattice.CorContact.Routes
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Deterministic activation from the fast crossing, the fine certificates,
and exclusion of a cheap pair. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

private theorem corActivate_time_bound_real {t : ℝ} (ht : 0 ≤ t) {q : ℝ≥0∞}
    (hq : q ≤ ENNReal.ofReal t) : (q : EReal) ≤ (t : EReal) := by
  have H := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hq
  rw [EReal.coe_ennreal_ofReal, max_eq_left ht] at H
  exact H

theorem corActivate_of_tests {μ : PtNorm 1} {k N : ℤ} (hk : |k| ≤ 1) (hN : 0 ≤ N)
    {K₀ R r s : ℕ} (hK₀ : 2 ≤ K₀) (hR : 0 < R) (hrs : r ≤ s)
    {ε C₀ m B₀ h u err gain margin save timeErr : ℝ}
    (hε : 0 ≤ ε) (hεm : 4 * ε ≤ m / 2) (hC₀ : 0 ≤ C₀) (hB₀ : 0 ≤ B₀)
    (hh : 0 < h) (hu : 0 ≤ u) (herr : 2 * B₀ * r + u ≤ err)
    (htime : 6 * C₀ * R + err ≤ timeErr)
    (hgap : B₀ * r + u + 3 * h ≤ m / 2 * R)
    (hmargin : gain + 5 * h + 3 * u + 2 * h ≤ margin) (hsave : margin < save)
    (hnorm : ∀ z : Vertex 1, m * corRadius k z ≤ μ.val (point z) ∧
      μ.val (point z) ≤ B₀ * corRadius k z)
    {p x y e : Vertex 1} (hxp : R ≤ corRadius k (x - p)) (hxbox : x ∈ corBox k p (2 * R))
    (hxb : x ∈ corBox k x r) (hyb : y ∈ corBox k x r)
    {B : Set (Vertex 1)} (hB : B ⊆ corBox k x r)
    (hBp : B ⊆ corBox k p (3 * R))
    (hsep : ∀ a ∈ B, ∀ b ∈ B, ∀ v ∈ B, ∀ w : Vertex 1, corRadius k (w - x) = r →
      μ.val (point (b - a)) < μ.val (point (w - v)) - h)
    (hxe : x + e ∈ B) (hye : y + e ∈ B)
    (hBs : ∀ v ∈ B, corInStrip k 0 N v)
    (hoffset : 5 * h + 2 * u + 2 * μ.val (point e) ≤ gain)
    {S T : Finset ℤ} {G H f : ℤ → ℝ} {c : ℝ} {ω ξ : Config 1}
    (hout : ∀ a ∈ corStripEdges k 0 N \ corInternalEdges (corBox k x r), ω a = ξ a)
    (huOld : corFineUpper μ k N x r u ω) (hlOld : corFineLower μ k N x r s h ∅ ω)
    (huNew : corFineUpper μ k N x r u ξ)
    (hlNew : corFineLower μ k N x r s h (corInternalEdges B) ξ)
    (hno : ξ ∉ corCheapPair μ (corFillEdges k N x r) B (save - margin))
    (hp : corContact k N S T G H f h c ω p)
    (hreg : corRegularAbove μ k N ε C₀ K₀ ω p R)
    {d opt : ℝ}
    (hD : corArrivalMin k N (↑S) (↑T) G H c ω p = (d : EReal))
    (hopt : corBest k N (↑S) (↑T) G H f c ω = (opt : EReal))
    (hexitBot : ∀ v, corInStrip k 0 N v → corExit k N f ω v ≠ ⊥)
    {j : ℤ} (α : (latticeGraph 1).Walk p x) (β : (latticeGraph 1).Walk x y)
    (δ : (latticeGraph 1).Walk y (corVtx k N j))
    (hα : corWalkIn (corStripEdges k 0 N) α) (hβ : corWalkIn (corStripEdges k 0 N) β)
    (hδ : corWalkIn (corStripEdges k 0 N) δ)
    (hexit : corExit k N f ω p =
      (((walkCost ω ((α.append β).append δ) : ℝ) + f j : ℝ) : EReal))
    {fast : (latticeGraph 1).Walk (x + e) (y + e)} (hfast : corWalkIn (corStripEdges k 0 N) fast)
    (hfastCost : (walkCost ξ fast : ℝ) ≤ μ.val (point (y - x)) - save + h)
    {saving gainErr : ℝ} (hnet : -saving + gainErr = -save + gain) :
    corActivated k N S T G H f h c saving err gainErr timeErr p ω ξ := by
  let old := corArrivalMin k N (↑S) (↑T) G H c ω
  let t : ℝ := (walkCost ω ((α.append β).append δ) : ℝ) + f j
  have hxs := corActivate_support_of_walkIn (A := corStripEdges k 0 N)
    (B := {v | corInStrip k 0 N v}) (fun _ he => he.1) hα hp.1 α.end_mem_support
  have hpx : p ∈ corBox k p (2 * R) := by simp [corBox, corRadius, corColumn]
  have hco := corRegularAbove_time_bounds hk hK₀ hε hC₀ hreg (s := 2 * R)
    (by omega) (by omega) hpx hxbox hp.1 hxs
  have hpref : m / 2 * R ≤ (walkCost ω α : ℝ) := by
    have H := hco.1.trans (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (corTimeIn_le_walkCost ω hα))
    rw [EReal.coe_nnreal_eq_coe_real] at H
    have hlo := EReal.coe_le_coe_iff.mp H
    have hrad : (R : ℝ) ≤ corRadius k (x - p) := by exact_mod_cast hxp
    have hm : 0 ≤ m := by linarith only [hεm, hε]
    push_cast at hlo
    nlinarith only [hlo, (hnorm (x - p)).1, mul_le_mul_of_nonneg_left hrad hm,
      mul_le_mul_of_nonneg_right hεm (Nat.cast_nonneg (α := ℝ) R)]
  have hcontact := hp.2.1
  rw [hD, hexit, hopt, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hcontact
  have optAt {v : Vertex 1} (hv : corInStrip k 0 N v) :
      (opt : EReal) ≤ old v + corExit k N f ω v := by
    rw [← hopt]
    exact iInf_le (fun z : {z : Vertex 1 // corInStrip k 0 N z} =>
      old z.val + corExit k N f ω z.val) ⟨v, hv⟩
  have holdexit : opt ≤ d + t := EReal.coe_le_coe_iff.mp
    (by rw [EReal.coe_add, ← hD, ← hexit]; exact optAt hp.1)
  have hDx : ((opt - ((walkCost ω (β.append δ) : ℝ) + f j) : ℝ) : EReal) ≤ old x := by
    rw [EReal.coe_sub]
    apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).mpr
    exact (optAt hxs).trans (add_le_add_right
      (cor_contact_exit_le_walkCost k N ω f (β.append δ) (hβ.append hδ)) _)
  have hfirst (v : Vertex 1) (hv : v ∈ corBox k x r) (hvs : corInStrip k 0 N v) : ((d + 2 * h : ℝ)
    : EReal) ≤ old v := by
    obtain ⟨η, _, hη, hηcost⟩ := huOld v hv x hxb hvs hxs
    have hdist : corTime k 0 N ω v x ≤ ENNReal.ofReal (B₀ * r + u) := by
      refine (corTimeIn_le_walkCost ω (hη.mono inter_subset_left)).trans ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      apply ENNReal.ofReal_le_ofReal
      have hrad : (corRadius k (x - v) : ℝ) ≤ r := by
        have hv' : corRadius k (v - x) ≤ r := hv
        have hsym : corRadius k (x - v) = corRadius k (v - x) := by
          simp only [corRadius, corColumn_sub]
          have he : x.2 0 - v.2 0 = -(v.2 0 - x.2 0) := by ring
          change max (corColumn k x - corColumn k v).natAbs (x.2 0 - v.2 0).natAbs = _
          rw [he, Int.natAbs_neg,
            show corColumn k x - corColumn k v = -(corColumn k v - corColumn k x) by ring,
            Int.natAbs_neg]
          rfl
        rw [hsym]
        exact_mod_cast hv'
      exact hηcost.trans (add_le_add_left ((hnorm _).2.trans
        (mul_le_mul_of_nonneg_left hrad hB₀)) _)
    have htime := corActivate_time_bound_real (by positivity) hdist
    have htri := (corArrivalMin_le_add k N S T G H c ω v x).trans (add_le_add_right htime _)
    have he : ((d + 2 * h + (B₀ * r + u) : ℝ) : EReal) ≤ old v + ((B₀ * r + u : ℝ) : EReal) := by
      refine (EReal.coe_le_coe_iff.mpr ?_).trans (hDx.trans htri)
      simp only [walkCost_append, NNReal.coe_add] at hcontact ⊢
      linarith only [hcontact, hpref, hgap]
    rw [EReal.coe_add] at he
    exact (EReal.addLECancellable_coe _).add_le_add_iff_right.mp he
  obtain ⟨hDp, hwitness⟩ := corActivate_preserve_witnesses hout hN hh hp.1 hD hfirst
  have hboxNorm (v : Vertex 1) (hv : v ∈ corBox k x r) (w : Vertex 1)
      (hw : w ∈ corBox k x r) : μ.val (point (w - v)) + u ≤ err := by
    have H : (corRadius k (w - v) : ℝ) ≤ 2 * r := by
      exact_mod_cast corCoarse_chord_radius_le hv hw
    linarith only [(hnorm (w - v)).2, mul_le_mul_of_nonneg_left H hB₀, herr]
  have herr₀ : 0 ≤ err := (by positivity : 0 ≤ 2 * B₀ * (r : ℝ) + u).trans herr
  have hchange v w (hv : corInStrip k 0 N v) :
      corTime k 0 N ξ v w ≤ corTime k 0 N ω v w + ENNReal.ofReal err ∧
      corTime k 0 N ω v w ≤ corTime k 0 N ξ v w + ENNReal.ofReal err :=
    ⟨corActivate_time_le_of_upper herr₀ hout huNew hboxNorm hv,
      corActivate_time_le_of_upper herr₀ (fun a ha => (hout a ha).symm) huOld hboxNorm hv⟩
  refine ⟨fun v w hv _ => hchange v w hv, hDp.trans hD.symm, hwitness, ?_, ?_⟩
  · obtain ⟨γ, hγ, hc⟩ := corActivate_tail_gain hk hrs hh.le hout hlOld huNew hp.1
      (cor_contact_inStrip_right hN j) hxb hyb (hB hxe) (hB hye) (hBs _ hxe) (hBs _ hye)
      α β δ hα hβ hδ hfast hfastCost
    rw [hDp, hopt, hnet, ← EReal.coe_add]
    refine (add_le_add_right (cor_contact_exit_le_walkCost k N ξ f γ hγ) _).trans ?_
    rw [← EReal.coe_add]
    apply EReal.coe_le_coe_iff.mpr
    linarith only [hc, hcontact, hoffset]
  · rw [hopt, hDp, ← EReal.coe_add, ← EReal.coe_add]
    have he : opt + (-saving + gainErr + 5 * h) = opt - save + (gain + 5 * h) := by
      linarith only [hnet]
    simp only [he]
    have hbest := corBest_eq_min_familyBest k N hN S T G H f c ω hexitBot
    have hoptWalk (a : Bool) (i j : ℤ) (hi : if a then i ∈ S else i ∈ T)
        (γ : (latticeGraph 1).Walk (corVtx k 0 i) (corVtx k N j))
        (hγ : corWalkIn (corStripEdges k 0 N) γ) :
        opt ≤ (if a then G i else H i + c) + (walkCost ω γ : ℝ) + f j := by
      apply EReal.coe_le_coe_iff.mp
      rw [← hopt, hbest]
      cases a
      · exact (min_le_right _ _).trans (corFamilyBest_le_route ω H f c hi hγ)
      · simpa only [ite_true, add_zero] using (min_le_left (corFamilyBest k N (↑S) G f 0 ω)
          (corFamilyBest k N (↑T) H f c ω)).trans (corFamilyBest_le_route ω G f 0 hi hγ)
    have hexitNew v (hv : v ∈ B) (j : ℤ) (γ : (latticeGraph 1).Walk v (corVtx k N j))
        (hγ : corWalkIn (corStripEdges k 0 N) γ) :
        opt - save + (gain + 5 * h) - (d + timeErr) ≤ (walkCost ξ γ : ℝ) + f j := by
      have hpb : p ∈ corBox k p (3 * R) := by simp [corBox, corRadius, corColumn]
      have hco := (corRegularAbove_time_bounds hk hK₀ hε hC₀ hreg (s := 3 * R) (by omega)
        (by omega) hpb (hBp hv) hp.1 (hBs _ hv)).2
      have hfinite := hco.trans_lt ENNReal.ofReal_lt_top
      have hco' := corActivate_time_bound_real (by positivity) hco
      have H := (hchange v (corVtx k N j) (hBs _ hv)).2.trans
        (add_le_add_left (corTimeIn_le_walkCost ξ hγ) _)
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (NNReal.coe_nonneg _) herr₀] at H
      have H' := corActivate_time_bound_real (by positivity) H
      have htri := corExit_le_add k N ω f hfinite
      have hind : corExit k N f ω v ≤ (corTime k 0 N ω v (corVtx k N j) : EReal) + (f j : EReal) :=
        iInf_le _ j
      refine EReal.coe_le_coe_iff.mp ?_
      have he' := htri.trans (add_le_add hco' (hind.trans (add_le_add_left H' _)))
      rw [hexit, ← EReal.coe_add, ← EReal.coe_add] at he'
      have ht' := EReal.coe_le_coe_iff.mp he'
      exact EReal.coe_le_coe_iff.mpr (by push_cast at ht'; linarith only
        [ht', holdexit, htime, hmargin, hsave, hu, hh])
    exact fun v w hv hw => corActivate_min_arrival_of_no_pair hk hN hrs hh.le hu hmargin
      hsave hB hout huOld hlNew hsep hno hoptWalk hexitNew hv hw

end FPPLattice
