/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorCount.Mark
public import LeanPool.FPPFluctuations.Lattice.CorCoarse.Certificate
import LeanPool.FPPFluctuations.Lattice.CorContact.Costs
import LeanPool.FPPFluctuations.Lattice.CorContact.Coercivity
import LeanPool.FPPFluctuations.Lattice.CorErase.Geometry
import LeanPool.FPPFluctuations.Lattice.CorChart.Rectangle
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime

/-! A favorable activation creates a mark at an integer allowance. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

private theorem corCount_shift_iInf {ι : Sort*} (d : ι → EReal) (a : ℝ) :
    (⨅ i, d i + (a : EReal)) = (⨅ i, d i) + (a : EReal) := by
  refine le_antisymm ?_ (le_iInf fun i => add_le_add_left (iInf_le d i) _)
  apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot a))
    (Or.inl (EReal.coe_ne_top a))).mp
  refine le_iInf fun i => ?_
  apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot a))
    (Or.inl (EReal.coe_ne_top a))).mpr
  exact iInf_le _ i

private theorem corCount_best_le_of_time_le {k N : ℤ} {S T : Finset ℤ}
    {G H f : ℤ → ℝ} {c e : ℝ} {ω ξ : Config 1} (hN : 0 ≤ N) (he : 0 ≤ e)
    (hω : ∀ x, corInStrip k 0 N x → corExit k N f ω x ≠ ⊥)
    (hξ : ∀ x, corInStrip k 0 N x → corExit k N f ξ x ≠ ⊥)
    (ht : ∀ x y, corInStrip k 0 N x → corInStrip k 0 N y →
      corTime k 0 N ω x y ≤ corTime k 0 N ξ x y + ENNReal.ofReal e) :
    corBest k N (↑S) (↑T) G H f c ω ≤ corBest k N (↑S) (↑T) G H f c ξ + (e : EReal) := by
  rw [corBest_eq_min_familyBest k N hN S T G H f c ω hω,
    corBest_eq_min_familyBest k N hN S T G H f c ξ hξ]
  have hfamily (I : Finset ℤ) (g : ℤ → ℝ) (l : ℝ) :
      corFamilyBest k N (↑I) g f l ω ≤ corFamilyBest k N (↑I) g f l ξ + (e : EReal) := by
    unfold corFamilyBest
    simp_rw [← corCount_shift_iInf]
    refine le_iInf fun i => le_iInf fun j => ?_
    have ht' := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (ht (corVtx k 0 i) (corVtx k N j)
      (cor_contact_inStrip_left hN i) (cor_contact_inStrip_right hN j))
    rw [EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left he] at ht'
    exact ((iInf_le _ i).trans (iInf_le _ j)).trans (by
      simpa only [add_assoc, add_left_comm, add_comm] using
        add_le_add_left (add_le_add_right ht' (((g i + l : ℝ) : EReal))) (f j : EReal))
  rcases le_total (corFamilyBest k N (↑S) G f 0 ξ) (corFamilyBest k N (↑T) H f c ξ) with hl | hr
  · rw [min_eq_left hl]
    exact (min_le_left _ _).trans (hfamily S G 0)
  · rw [min_eq_right hr]
    exact (min_le_right _ _).trans (hfamily T H c)

private theorem corCount_route_of_witness {k N : ℤ} {S T : Finset ℤ}
    {G H f : ℤ → ℝ} {h c : ℝ} {ω : Config 1} {p x : Vertex 1} {a : Bool}
    (hk : |k| ≤ 1) (hN : 2 ≤ N) (hp : corInStrip k 0 N p)
    (hw : corHasWitness k N S T G H h c ω p x a)
    (hg : ∀ u v : Vertex 1, corInStrip k 0 N u → corInStrip k 0 N v →
      ∃ γ : (latticeGraph 1).Walk u v, corWalkIn (corStripEdges k 0 N) γ ∧
        (walkCost ω γ : ℝ≥0∞) = corTime k 0 N ω u v)
    (ht : ∀ z, corInStrip k 0 N z →
      ∃ (j : ℤ) (γ : (latticeGraph 1).Walk z (corVtx k N j)),
        corWalkIn (corStripEdges k 0 N) γ ∧
          corExit k N f ω z = (((walkCost ω γ : ℝ) + f j : ℝ) : EReal)) :
    corRouteThroughStrict k N S T G H f c ω x a
      (corArrivalMin k N (↑S) (↑T) G H c ω p + corExit k N f ω p + ((2 * h : ℝ) : EReal)) := by
  have hN₀ : 0 ≤ N := by omega
  obtain ⟨hx, hdx, hstrict⟩ := hw
  obtain ⟨j, δ, hdδ, heδ⟩ := ht x hx
  have htime := corTime_lt_top hk (by simpa only [zero_add] using hN) ω hx hp
  have hsym : (corTime k 0 N ω x p : EReal) ≤ (h : EReal) := by
    simpa only [corTime, corTimeIn_symm (corStripEdges k 0 N) ω x p] using hdx
  have hV := (corExit_le_add k N ω f htime).trans (add_le_add_left hsym _)
  have hD := (corArrivalMin_le_add k N S T G H c ω p x).trans (add_le_add_right hdx _)
  have hcost :
      corArrivalMin k N (↑S) (↑T) G H c ω x + corExit k N f ω x ≤
        corArrivalMin k N (↑S) (↑T) G H c ω p + corExit k N f ω p + ((2 * h : ℝ) : EReal) := by
    rw [two_mul, EReal.coe_add]
    exact (add_le_add hD hV).trans_eq (by ac_rfl)
  rw [heδ] at hcost
  have hprefix (I : Finset ℤ) (g : ℤ → ℝ) (l : ℝ)
      (hwin : corArrivalMin k N (↑S) (↑T) G H c ω x = corArrival k N (↑I) g l ω x)
      (hfin : corArrival k N (↑I) g l ω x < ⊤) :
      ∃ i ∈ I, ∃ γ : (latticeGraph 1).Walk (corVtx k 0 i) x,
        corWalkIn (corStripEdges k 0 N) γ ∧
          (((g i + l) + (walkCost ω γ : ℝ) : ℝ) : EReal) =
            corArrivalMin k N (↑S) (↑T) G H c ω x := by
    obtain ⟨i, hi, _, he⟩ := exists_corArrival_eq_offer_of_lt_top k N ω g l x hfin
    obtain ⟨γ, hs, hc⟩ := hg _ _ (cor_contact_inStrip_left hN₀ i) hx
    refine ⟨i, hi, γ, hs, ?_⟩
    rw [hwin, he, ← hc, EReal.coe_nnreal_eq_coe_real, EReal.coe_add]
  cases a
  · have hs : corArrival k N (↑T) H c ω x < corArrival k N (↑S) G 0 ω x := hstrict
    obtain ⟨i, hi, γ, hg, he⟩ := hprefix T H c (min_eq_right hs.le) (hs.trans_le le_top)
    exact ⟨i, j, γ, δ, hg, hdδ, hi, hs, he, hcost⟩
  · have hs : corArrival k N (↑S) G 0 ω x < corArrival k N (↑T) H c ω x := hstrict
    obtain ⟨i, hi, γ, hg, he⟩ := hprefix S G 0 (min_eq_left hs.le) (hs.trans_le le_top)
    exact ⟨i, j, γ, δ, hg, hdδ, hi, hs, by simpa only [ite_eq_left trivial, add_zero] using he,
      hcost⟩

private theorem corCount_route_budget_mono {k N : ℤ} {S T : Finset ℤ} {G H f : ℤ → ℝ}
    {c : ℝ} {ω : Config 1} {x : Vertex 1} {a : Bool} {u v : EReal}
    (huv : u ≤ v) (hu : corRouteThroughStrict k N S T G H f c ω x a u) :
    corRouteThroughStrict k N S T G H f c ω x a v := by
  obtain ⟨i, j, γ, δ, hg, hd, hi, hs, he, hc⟩ := hu
  exact ⟨i, j, γ, δ, hg, hd, hi, hs, he, hc.trans huv⟩

/-- Convert the activation bounds into one mark, using the old coarse lower test
to enclose the new metric ball. -/
theorem corCount_exists_mark_of_activated {k N : ℤ} {S T : Finset ℤ}
    {G H f : ℤ → ℝ} {h c saving C₀ ε a C C₂ : ℝ} {ω ξ : Config 1}
    {μ : PtNorm 1} {K₀ ℓ R C₃ : ℕ} {p : Vertex 1}
    (hk : |k| ≤ 1) (hN : 2 ≤ N) (hK₀ : 2 ≤ K₀) (hC₀ : 0 ≤ C₀)
    (hε : 0 ≤ ε) (ha : 0 < a) (hεa : 2 * ε ≤ a / 2)
    (hμ : ∀ z : Vertex 1, a * corRadius k z ≤ μ.val (point z))
    (hC : 2 ≤ C) (hh : 1 ≤ h) (hhℓ : h ≤ ℓ) (hℓR : ℓ ≤ R) (hC₃ : 1 ≤ C₃)
    (hbox : C₂ + C ≤ a / 2 * C₃)
    (hp : corContact k N S T G H f h c ω p)
    (hreg : corRegularAbove μ k N ε C₀ K₀ ω p R)
    (hs : 0 < saving)
    (hact : corActivated k N S T G H f h c saving (C * ℓ) (C * h) (C * R) p ω ξ)
    (hUω : ∃ u : ℝ, corBest k N (↑S) (↑T) G H f c ω = (u : EReal))
    (hUξ : ∃ u : ℝ, corBest k N (↑S) (↑T) G H f c ξ = (u : EReal))
    (hVω : ∀ z, corInStrip k 0 N z → corExit k N f ω z ≠ ⊥)
    (hg : ∀ u v : Vertex 1, corInStrip k 0 N u → corInStrip k 0 N v →
      ∃ γ : (latticeGraph 1).Walk u v, corWalkIn (corStripEdges k 0 N) γ ∧
        (walkCost ξ γ : ℝ≥0∞) = corTime k 0 N ξ u v)
    (ht : ∀ z, corInStrip k 0 N z →
      ∃ (j : ℤ) (γ : (latticeGraph 1).Walk z (corVtx k N j)),
        corWalkIn (corStripEdges k 0 N) γ ∧
          corExit k N f ξ z = (((walkCost ξ γ : ℝ) + f j : ℝ) : EReal)) :
    ∃ m ∈ Finset.Icc ⌈h⌉₊ ⌊(2 * C + 2) * R⌋₊,
      corMarked k N S T G H f h c ξ m R (C + 1) C₂ C₃ p := by
  obtain ⟨u, hu⟩ := hUω
  obtain ⟨v, hv⟩ := hUξ
  obtain ⟨hcmp, _, hkeep, hgain, hlate⟩ := hact
  have hbest := corCount_best_le_of_time_le (S := S) (T := T) (G := G) (H := H) (c := c)
    (by omega : 0 ≤ N) (by positivity : 0 ≤ C * ℓ)
    hVω (fun x hx => by obtain ⟨_, _, _, he⟩ := ht x hx; rw [he]; exact EReal.coe_ne_bot _)
    (fun x y hx hy => (hcmp x y hx hy).2)
  rw [hu, hv, ← EReal.coe_add, EReal.coe_le_coe_iff] at hbest
  rw [hu, ← EReal.coe_add] at hgain
  let d := u - saving + (C + 2) * h - v
  let m := ⌊d⌋₊
  have hmin : corBest k N (↑S) (↑T) G H f c ξ ≤
      corArrivalMin k N (↑S) (↑T) G H c ξ p + corExit k N f ξ p :=
    iInf_le (fun z : {x : Vertex 1 // corInStrip k 0 N x} =>
      corArrivalMin k N (↑S) (↑T) G H c ξ z + corExit k N f ξ z) ⟨p, hp.1⟩
  have huv := hmin.trans hgain
  rw [hv, EReal.coe_le_coe_iff] at huv
  have hdlo : 2 * h ≤ d := by dsimp [d]; linarith only [huv]
  have hmlo := Nat.sub_one_lt_floor d
  have hmhi := Nat.floor_le (show 0 ≤ d by linarith only [hdlo, hh])
  have hhR : h ≤ (R : ℝ) := hhℓ.trans (Nat.cast_le.mpr hℓR)
  have hmup : (m : ℝ) ≤ (2 * C + 2) * R := by
    dsimp only [d] at hmhi
    linarith only [hmhi, hs, hbest, mul_le_mul_of_nonneg_left hhR (show 0 ≤ C + 2 by positivity),
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hℓR : (ℓ : ℝ) ≤ R) (show 0 ≤ C by positivity)]
  have hmem : p ∈ corMarkSet k N S T G H f h c ξ m := by
    refine ⟨hp.1, hgain.trans ?_, ?_⟩
    · rw [hv, ← EReal.coe_add, EReal.coe_le_coe_iff]
      dsimp only [d] at hmlo
      linarith only [hmlo, hh]
    · obtain ⟨x, y, hx, hy, hxD, hyD, hxA, hyA⟩ := hp.2.2
      exact ⟨x, y, hkeep true x ⟨hx, hxD, hxA⟩, hkeep false y ⟨hy, hyD, hyA⟩⟩
  refine ⟨m, Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (by linarith only [hmlo, hdlo, hh]),
    Nat.le_floor hmup⟩, hmem, ?_, ?_⟩
  · intro q hq
    obtain ⟨hq, hcost, x, y, hx, hy⟩ := hq
    have hbudget :
        corArrivalMin k N (↑S) (↑T) G H c ξ q + corExit k N f ξ q + ((2 * h : ℝ) : EReal) ≤
          corBest k N (↑S) (↑T) G H f c ω + ((-saving + C * h + 5 * h : ℝ) : EReal) := by
      refine (add_le_add_left hcost _).trans ?_
      rw [hu, hv, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      dsimp only [d] at hmhi
      linarith only [hmhi, hh]
    have hl := hlate x y
      (corCount_route_budget_mono hbudget (corCount_route_of_witness hk hN hq hx hg ht))
      (corCount_route_budget_mono hbudget (corCount_route_of_witness hk hN hq hy hg ht))
    have hxq := (corArrivalMin_le_add k N S T G H c ξ x q).trans
      (add_le_add_right (by simpa only [corTime, corTimeIn_symm (corStripEdges k 0 N) ξ x q]
        using hx.2.1) _)
    have hyq := (corArrivalMin_le_add k N S T G H c ξ y q).trans
      (add_le_add_right (by simpa only [corTime, corTimeIn_symm (corStripEdges k 0 N) ξ y q]
        using hy.2.1) _)
    have hbnd : (C * R + h : ℝ) ≤ (C + 1) * R := by linarith only [hhR]
    rcases min_choice (corArrivalMin k N (↑S) (↑T) G H c ξ x)
      (corArrivalMin k N (↑S) (↑T) G H c ξ y) with he | he
    · rw [he] at hl
      exact (hxq.trans (add_le_add_left hl _)).trans (by
        rw [add_assoc, ← EReal.coe_add]
        exact add_le_add_right (EReal.coe_le_coe_iff.mpr hbnd) _)
    · rw [he] at hl
      exact (hyq.trans (add_le_add_left hl _)).trans (by
        rw [add_assoc, ← EReal.coe_add]
        exact add_le_add_right (EReal.coe_le_coe_iff.mpr hbnd) _)
  · intro q hq hd
    by_contra hn
    let s := corRadius k (q - p)
    have hs : C₃ * R < s := lt_of_not_ge hn
    have hRs : R ≤ s := (Nat.le_mul_of_pos_left R (by omega : 0 < C₃)).trans hs.le
    have hR : 1 ≤ R := by exact_mod_cast (hh.trans hhR)
    have hdist := (corErase_regular_dist_bounds hk hN hK₀ hε hC₀ hreg hRs (hR.trans hRs)
      (show p ∈ corBox k p s by change corRadius k (p - p) ≤ s; rw [corErase_radius_self]; omega)
      (show q ∈ corBox k p s by change corRadius k (q - p) ≤ s; exact le_rfl) hp.1 hq).1
    have ht' := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hcmp p q hp.1 hq).2
    rw [← corErase_dist_coe hk hN ω hp.1 hq, EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal,
      max_eq_left (show 0 ≤ C * ℓ by positivity)] at ht'
    have hupper := ht'.trans (add_le_add_left hd ((C * ℓ : ℝ) : EReal))
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hupper
    have hs' : (C₃ : ℝ) * R < (s : ℝ) := by exact_mod_cast hs
    have hℓ' : (ℓ : ℝ) ≤ R := Nat.cast_le.mpr hℓR
    have hlow : a / 2 * s ≤ corEraseDist k N ω p q := by
      linarith only [hdist, hμ (q - p), mul_le_mul_of_nonneg_right hεa (Nat.cast_nonneg s)]
    nlinarith only [hlow, hupper, mul_le_mul_of_nonneg_left hℓ' (show 0 ≤ C by positivity),
      mul_lt_mul_of_pos_left hs' (show 0 < a / 2 by positivity),
      mul_le_mul_of_nonneg_right hbox (Nat.cast_nonneg R)]

end FPPLattice
