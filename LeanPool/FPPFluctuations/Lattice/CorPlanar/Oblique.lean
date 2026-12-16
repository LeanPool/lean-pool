/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorContact.Defs
import LeanPool.FPPFluctuations.Lattice.CorPlanar.Costs
import LeanPool.FPPFluctuations.Lattice.CorPlanar.Geometry
import LeanPool.FPPFluctuations.Lattice.CorChart.Rectangle
import LeanPool.FPPFluctuations.Lattice.CorContact.Coercivity
import LeanPool.FPPFluctuations.Lattice.CorContact.Prefixes
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.Linarith

/-! The two-contact estimate from minimizing corridor walks and the three-arms obstruction. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

private abbrev CorPlanarGeodesics (k N : ℤ) (ω : Config 1) : Prop :=
  ∀ x y : Vertex 1, corInStrip k 0 N x → corInStrip k 0 N y →
    ∃ γ : (latticeGraph 1).Walk x y, corWalkIn (corStripEdges k 0 N) γ ∧
      (walkCost ω γ : ℝ≥0∞) = corTime k 0 N ω x y

private theorem cor_prefix_arm {k N : ℤ} (hk : |k| ≤ 1) (hN : 2 ≤ N) (ω : Config 1)
    (hgeo : CorPlanarGeodesics k N ω) {S T I J : Finset ℤ} (hS : S.Nonempty) (hT : T.Nonempty)
    {G H : ℤ → ℝ} {c h : ℝ} (g g' : ℤ → ℝ) (lag lag' : ℝ)
    {p x : Vertex 1} (hp : corInStrip k 0 N p) (hx : corInStrip k 0 N x)
    (hd : (corTime k 0 N ω p x : EReal) ≤ (h : EReal))
    (ht : corArrival k N (↑I) g lag ω x < corArrival k N (↑J) g' lag' ω x)
    (heq : corArrivalMin k N (↑S) (↑T) G H c ω x = corArrival k N (↑I) g lag ω x)
    (hle : ∀ y, corArrivalMin k N (↑S) (↑T) G H c ω y ≤ corArrival k N (↑I) g lag ω y) :
    ∃ i ∈ I, ∃ w : (latticeGraph 1).Walk (corVtx k 0 i) x,
      corArrival k N (↑I) g lag ω (corVtx k 0 i) = ((g i + lag : ℝ) : EReal) ∧
      (∀ y ∈ w.support, corInStrip k 0 N y) ∧
      (∀ y ∈ w.support, corArrival k N (↑I) g lag ω y < corArrival k N (↑J) g' lag' ω y) ∧
      ∀ y ∈ w.support, (corArrivalMin k N (↑S) (↑T) G H c ω y).toReal ≤
        (corArrivalMin k N (↑S) (↑T) G H c ω p).toReal + 2 * h - corContactDist k N ω p y := by
  obtain ⟨i, hi, _, ha⟩ := exists_corArrival_eq_offer_of_lt_top k N ω g lag x (ht.trans_le le_top)
  have hs := cor_contact_inStrip_left (k := k) (N := N) (by omega) i
  obtain ⟨w, hw, hc⟩ := hgeo _ _ hs hx
  have hm : ((g i + lag : ℝ) : EReal) + ((walkCost ω w : ℝ≥0∞) : EReal) =
      corArrival k N (↑I) g lag ω x := by rw [hc, ha]
  refine ⟨i, hi, w, corArrival_eq_start_offer_of_eq_walkCost ω g lag hi w hw ?_,
    fun _ hy => corContact_support_inStrip w hw hs hy,
    fun _ hy => corArrival_lt_corArrival_of_mem_support k N ω g g' lag lag' hi w hw hm ht hy, ?_⟩
  · exact hm
  · intro y hy
    refine corContact_prefix_bound hk hN ω hS hT hs hp hx ?_ w hw hc
      (heq.trans ha) (fun z => (hle z).trans (corArrival_le_offer k N ω g lag hi z)) hy
    rw [← EReal.coe_le_coe_iff, corContactDist_coe hk hN ω hp hx]
    exact hd

private theorem cor_terminal_arm {k N : ℤ} (hk : |k| ≤ 1) (hN : 2 ≤ N) (ω : Config 1)
    {S T : Finset ℤ} (hS : S.Nonempty) (hT : T.Nonempty) {G H f : ℤ → ℝ} {c h : ℝ}
    {p : Vertex 1} (hp : corContact k N S T G H f h c ω p)
    {j : ℤ} (γ : (latticeGraph 1).Walk p (corVtx k N j)) (hγ : corWalkIn (corStripEdges k 0 N) γ)
    (hvalue : corExit k N f ω p = (((walkCost ω γ : ℝ) + f j : ℝ) : EReal)) :
    (∀ y ∈ γ.reverse.support, corInStrip k 0 N y) ∧
    ∀ y ∈ γ.reverse.support, (corArrivalMin k N (↑S) (↑T) G H c ω p).toReal +
      corContactDist k N ω p y - h ≤ (corArrivalMin k N (↑S) (↑T) G H c ω y).toReal := by
  have hle : (corTime k 0 N ω p (corVtx k N j) : EReal) + (f j : EReal) ≤ corExit k N f ω p := by
    rw [hvalue, EReal.coe_add, ← EReal.coe_nnreal_eq_coe_real]
    exact add_le_add_left (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (corTimeIn_le_walkCost ω hγ)) _
  have hv : corExit k N f ω p = (corTime k 0 N ω p (corVtx k N j) : EReal) + (f j : EReal) :=
    le_antisymm (iInf_le _ j) hle
  have hc : (walkCost ω γ : ℝ≥0∞) = corTime k 0 N ω p (corVtx k N j) := by
    rw [hv, EReal.coe_add, ← EReal.coe_nnreal_eq_coe_real] at hvalue
    apply EReal.coe_ennreal_injective
    exact le_antisymm ((EReal.addLECancellable_coe (f j)).add_le_add_iff_right.mp hvalue.ge)
      ((EReal.addLECancellable_coe (f j)).add_le_add_iff_right.mp hvalue.le)
  refine ⟨fun y hy => corContact_support_inStrip γ hγ hp.1 ?_,
    fun y hy => corContact_tail_bound hk hN ω hS hT hp hv γ hγ hc ?_⟩ <;>
    simpa only [Walk.support_reverse, List.mem_reverse] using hy

private def corPlanarBall (k N : ℤ) (ω : Config 1) (h : ℝ) (p : Vertex 1) : Set (Vertex 1) :=
  {x | corInStrip k 0 N x ∧ corContactDist k N ω p x ≤ 2 * h}

private theorem cor_planarBall_finite {k N : ℤ} (ω : Config 1) (h : ℝ) {p : Vertex 1}
    (hgeo : CorPlanarGeodesics k N ω) (hp : corInStrip k 0 N p)
    (hf : {x | (passageTime ω p x : ℝ) ≤ 2 * h}.Finite) :
    (corPlanarBall k N ω h p).Finite := by
  refine hf.subset fun x hx => ?_
  obtain ⟨w, _, hc⟩ := hgeo p x hp hx.1
  have hle : (passageTime ω p x : ℝ) ≤ (walkCost ω w : ℝ) :=
    NNReal.coe_le_coe.mpr (passageTime_le_walkCost ω w)
  have he : (walkCost ω w : ℝ) = corContactDist k N ω p x := by
    rw [corContactDist, ← hc, ENNReal.coe_toReal]
  exact hle.trans (he.symm ▸ hx.2)

private theorem cor_planarBall_connected {k N : ℤ} (hk : |k| ≤ 1) (hN : 2 ≤ N) (ω : Config 1)
    (hgeo : CorPlanarGeodesics k N ω) (h : ℝ) {p : Vertex 1} (hp : corInStrip k 0 N p) :
    IsWalkConnected (corPlanarBall k N ω h p) := by
  have route (x : Vertex 1) (hx : x ∈ corPlanarBall k N ω h p) :
      ∃ w : (latticeGraph 1).Walk p x, ∀ y ∈ w.support, y ∈ corPlanarBall k N ω h p := by
    obtain ⟨w, hw, hc⟩ := hgeo p x hp hx.1
    refine ⟨w, fun y hy => ⟨corContact_support_inStrip w hw hp hy, ?_⟩⟩
    have hadd := corContactDist_add_of_mem_support hk hN ω hp hx.1 w hw hc hy
    have hnonneg : 0 ≤ corContactDist k N ω y x := ENNReal.toReal_nonneg
    linarith only [hx.2, hadd, hnonneg]
  intro x hx y hy
  obtain ⟨u, hu⟩ := route x hx
  obtain ⟨v, hv⟩ := route y hy
  refine ⟨u.reverse.append v, ?_⟩
  intro z hz
  rw [Walk.support_append, List.mem_append, Walk.support_reverse, List.mem_reverse] at hz
  exact hz.elim (hu z) (fun hz => hv z (List.mem_of_mem_tail hz))

/-- Deterministic corridor estimate on a field with finite balls and attained minima. -/
theorem corContact_dist_le_of_minima {k N : ℤ} (hk : |k| ≤ 1) (hN : 2 ≤ N) (ω : Config 1)
    (hgeo : ∀ x y : Vertex 1, corInStrip k 0 N x → corInStrip k 0 N y →
      ∃ γ : (latticeGraph 1).Walk x y, corWalkIn (corStripEdges k 0 N) γ ∧
        (walkCost ω γ : ℝ≥0∞) = corTime k 0 N ω x y)
    (hball : ∀ (u : Vertex 1) (s : ℝ), {v | (passageTime ω u v : ℝ) ≤ s}.Finite)
    {S T : Finset ℤ} {G H f : ℤ → ℝ} {a : ℝ} (hST : corOrderedOffers S T G H a)
    (hV : ∀ p : Vertex 1, corInStrip k 0 N p →
      ∃ (j : ℤ) (γ : (latticeGraph 1).Walk p (corVtx k N j)),
        corWalkIn (corStripEdges k 0 N) γ ∧
        corExit k N f ω p = (((walkCost ω γ : ℝ) + f j : ℝ) : EReal))
    {h c : ℝ} (hh : 0 ≤ h) {p q : Vertex 1}
    (hp : corContact k N S T G H f h c ω p) (hq : corContact k N S T G H f h c ω q) :
    (corTime k 0 N ω p q : EReal) ≤
      ((|(corArrivalMin k N (↑S) (↑T) G H c ω p).toReal -
        (corArrivalMin k N (↑S) (↑T) G H c ω q).toReal| + 10 * h : ℝ) : EReal) := by
  obtain ⟨hS, hT⟩ := corOrderedOffers_nonempty hST
  have hpS := hp.1
  have hqS := hq.1
  let D (x : Vertex 1) := (corArrivalMin k N (↑S) (↑T) G H c ω x).toReal
  let d := corContactDist k N ω
  rw [← corContactDist_coe hk hN ω hpS hqS, EReal.coe_le_coe_iff]
  change d p q ≤ |D p - D q| + 10 * h
  by_contra! hfar
  let B := corPlanarBall k N ω h p
  let C := corPlanarBall k N ω h q
  have hsum {r t x : Vertex 1} (hrs : corInStrip k 0 N r) (hts : corInStrip k 0 N t)
      (hx : corInStrip k 0 N x) : d r t ≤ d r x + d t x := by
    have ht := corContactDist_triangle hk hN ω hrs hx hts
    rwa [corContactDist_symm k N ω x t] at ht
  have hBC : Disjoint B C := Set.disjoint_left.mpr fun x hx hy => by
    have ht := hsum hpS hqS hx.1
    have hxp : d p x ≤ 2 * h := hx.2
    have hxq : d q x ≤ 2 * h := hy.2
    linarith only [ht, hxp, hxq, hfar, abs_nonneg (D p - D q), hh]
  have hfar' : |D q - D p| + 10 * h < d q p := by
    have he : d q p = d p q := corContactDist_symm k N ω q p
    rwa [abs_sub_comm, he]
  have misses {r t x : Vertex 1} (hrs : corInStrip k 0 N r) (hts : corInStrip k 0 N t)
      (hbig : |D r - D t| + 10 * h < d r t)
      (hb : D x ≤ D r + 2 * h - d r x ∨ D r + d r x - h ≤ D x) :
      x ∉ corPlanarBall k N ω h t := by
    intro hx
    have ht := hsum hrs hts hx.1
    have lip {y z : Vertex 1} (hy : corInStrip k 0 N y) (hz : corInStrip k 0 N z) :
        D z ≤ D y + d y z :=
      corContact_arrivalMin_toReal_le_add hk hN ω hS hT hy hz
    have hu := lip hts hx.1
    have hl := lip hx.1 hts
    have he : d x t = d t x := corContactDist_symm k N ω x t
    rw [he] at hl
    have hn : d t x ≤ 2 * h := hx.2
    rcases hb with hb | hb
    · linarith only [hb, ht, hl, hn, hbig, le_abs_self (D r - D t), hh]
    · linarith only [hb, ht, hu, hn, hbig, neg_abs_le (D r - D t), hh]
  have overlap {x : Vertex 1} (hx : corInStrip k 0 N x)
      (hpre : D x ≤ D p + 2 * h - d p x ∨ D x ≤ D q + 2 * h - d q x)
      (htail : D p + d p x - h ≤ D x ∨ D q + d q x - h ≤ D x) : x ∈ B ∪ C := by
    rcases hpre with hp' | hq' <;> rcases htail with hp'' | hq''
    · exact Or.inl ⟨hx, by linarith only [hp', hp'', hh]⟩
    · exfalso
      linarith only [hp', hq'', hsum hpS hqS hx, hfar, le_abs_self (D p - D q), hh]
    · exfalso
      linarith only [hq', hp'', hsum hpS hqS hx, hfar, neg_abs_le (D p - D q), hh]
    · exact Or.inr ⟨hx, by linarith only [hq', hq'', hh]⟩
  let A₁ (x : Vertex 1) := corArrival k N (↑S) G 0 ω x
  let A₂ (x : Vertex 1) := corArrival k N (↑T) H c ω x
  have one {r x : Vertex 1} (hr : corInStrip k 0 N r) (hx : corInStrip k 0 N x)
      (hd : (corTime k 0 N ω r x : EReal) ≤ (h : EReal)) (ht : A₁ x < A₂ x) :
      ∃ i ∈ S, ∃ w : (latticeGraph 1).Walk (corVtx k 0 i) x,
        A₁ (corVtx k 0 i) = (G i : EReal) ∧ (∀ y ∈ w.support, corInStrip k 0 N y) ∧
        (∀ y ∈ w.support, A₁ y < A₂ y) ∧ ∀ y ∈ w.support, D y ≤ D r + 2 * h - d r y := by
    simpa only [add_zero] using cor_prefix_arm hk hN ω hgeo hS hT G H 0 c hr hx hd ht
      (min_eq_left ht.le : corArrivalMin k N (↑S) (↑T) G H c ω x = A₁ x)
      (fun z => min_le_left (A₁ z) (A₂ z))
  have two {r x : Vertex 1} (hr : corInStrip k 0 N r) (hx : corInStrip k 0 N x)
      (hd : (corTime k 0 N ω r x : EReal) ≤ (h : EReal)) (ht : A₂ x < A₁ x) :
      ∃ i ∈ T, ∃ w : (latticeGraph 1).Walk (corVtx k 0 i) x,
        A₂ (corVtx k 0 i) = ((H i + c : ℝ) : EReal) ∧ (∀ y ∈ w.support, corInStrip k 0 N y) ∧
        (∀ y ∈ w.support, A₂ y < A₁ y) ∧ ∀ y ∈ w.support, D y ≤ D r + 2 * h - d r y :=
    cor_prefix_arm hk hN ω hgeo hS hT H G c 0 hr hx hd ht
      (min_eq_right ht.le : corArrivalMin k N (↑S) (↑T) G H c ω x = A₂ x)
      (fun z => min_le_right (A₁ z) (A₂ z))
  obtain ⟨x₁, x₂, hx₁, hx₂, dx₁, dx₂, tx₁, tx₂⟩ := hp.2.2
  obtain ⟨y₁, y₂, hy₁, hy₂, dy₁, dy₂, ty₁, ty₂⟩ := hq.2.2
  obtain ⟨i₁, hi₁, u₁, oi₁, su₁, tu₁, bu₁⟩ := one hpS hx₁ dx₁ tx₁
  obtain ⟨i₂, hi₂, u₂, oi₂, su₂, tu₂, bu₂⟩ := two hpS hx₂ dx₂ tx₂
  obtain ⟨j₁, hj₁, v₁, oj₁, sv₁, tv₁, bv₁⟩ := one hqS hy₁ dy₁ ty₁
  obtain ⟨j₂, hj₂, v₂, oj₂, sv₂, tv₂, bv₂⟩ := two hqS hy₂ dy₂ ty₂
  obtain ⟨e, wp, hwp, hep⟩ := hV p hpS
  obtain ⟨g, wq, hwq, heq⟩ := hV q hqS
  obtain ⟨swp, bwp⟩ := cor_terminal_arm hk hN ω hS hT hp wp hwp hep
  obtain ⟨swq, bwq⟩ := cor_terminal_arm hk hN ω hS hT hq wq hwq heq
  let A : CorPlanarArm k N 0 := ⟨i₁, j₁, x₁, y₁, u₁, v₁⟩
  let E : CorPlanarArm k N 0 := ⟨i₂, j₂, x₂, y₂, u₂, v₂⟩
  let Z : CorPlanarArm k N N := ⟨e, g, p, q, wp.reverse, wq.reverse⟩
  have near {r x : Vertex 1} (hr : corInStrip k 0 N r) (hx : corInStrip k 0 N x)
      (hd : (corTime k 0 N ω r x : EReal) ≤ (h : EReal)) : x ∈ corPlanarBall k N ω h r := by
    have hle : d r x ≤ h :=
      EReal.coe_le_coe_iff.mp ((corContactDist_coe hk hN ω hr hx).le.trans hd)
    exact ⟨hx, by linarith only [hle, hh]⟩
  have center {r : Vertex 1} (hr : corInStrip k 0 N r) : r ∈ corPlanarBall k N ω h r := by
    have hz : corTime k 0 N ω r r = 0 :=
      le_antisymm ((corTimeIn_le_walkCost ω (corWalkIn.nil _ _)).trans_eq (by simp [walkCost]))
        bot_le
    apply near hr hr
    rw [hz, EReal.coe_ennreal_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact hh
  have hAE : Disjoint (A.inside \ (B ∪ C)) (E.inside \ (B ∪ C)) :=
    Set.disjoint_left.mpr fun x hx hy => (hx.1.elim (tu₁ x) (tv₁ x)).not_gt
      (hy.1.elim (tu₂ x) (tv₂ x))
  have prefix_tail (M : CorPlanarArm k N 0)
      (hm : ∀ x ∈ M.inside, D x ≤ D p + 2 * h - d p x ∨ D x ≤ D q + 2 * h - d q x) :
      Disjoint (M.inside \ (B ∪ C)) (Z.inside \ (B ∪ C)) :=
    Set.disjoint_left.mpr fun x hx hy => hx.2
      (overlap (hy.1.elim (swp x) (swq x)) (hm x hx.1)
        (hy.1.elim (fun h => Or.inl (bwp x h)) (fun h => Or.inr (bwq x h))))
  have order {i j : ℤ} (hi : i ∈ S) (hj : j ∈ T)
      (ht₁ : A₁ (corVtx k 0 i) < A₂ (corVtx k 0 i))
      (ht₂ : A₂ (corVtx k 0 j) < A₁ (corVtx k 0 j))
      (ho₁ : A₁ (corVtx k 0 i) = (G i : EReal))
      (ho₂ : A₂ (corVtx k 0 j) = ((H j + c : ℝ) : EReal)) : i < j :=
    corOrderedOffers_lt_of_strict_starts hST ω hi hj ht₁ ht₂ ho₁ ho₂
  exact cor_not_three_contact_arms (B := corPlanarBall k N ω h p)
    (C := corPlanarBall k N ω h q) (by omega) A E Z (fun _ hx => hx.1) (fun _ hx => hx.1)
    (cor_planarBall_finite ω h hgeo hpS (hball p _)) (cor_planarBall_finite ω h hgeo hqS (hball q
      _))
    (cor_planarBall_connected hk hN ω hgeo h hpS) (cor_planarBall_connected hk hN ω hgeo h hqS)
    hBC (fun x hx => hx.elim (su₁ x) (sv₁ x)) (fun x hx => hx.elim (su₂ x) (sv₂ x))
    (fun x hx => hx.elim (swp x) (swq x))
    ⟨near hpS hx₁ dx₁, near hpS hx₂ dx₂, center hpS⟩
    ⟨near hqS hy₁ dy₁, near hqS hy₂ dy₂, center hqS⟩
    ⟨Set.disjoint_left.mpr fun x hx => misses hpS hqS hfar (Or.inl (bu₁ x hx)),
     Set.disjoint_left.mpr fun x hx => misses hpS hqS hfar (Or.inl (bu₂ x hx)),
     Set.disjoint_left.mpr fun x hx => misses hpS hqS hfar (Or.inr (bwp x hx))⟩
    ⟨Set.disjoint_left.mpr fun x hx => misses hqS hpS hfar' (Or.inl (bv₁ x hx)),
     Set.disjoint_left.mpr fun x hx => misses hqS hpS hfar' (Or.inl (bv₂ x hx)),
     Set.disjoint_left.mpr fun x hx => misses hqS hpS hfar' (Or.inr (bwq x hx))⟩ hAE
    (prefix_tail A fun x hx => hx.elim (fun h => Or.inl (bu₁ x h)) (fun h => Or.inr (bv₁ x h)))
    (prefix_tail E fun x hx => hx.elim (fun h => Or.inl (bu₂ x h)) (fun h => Or.inr (bv₂ x h)))
    (lt_min
      (max_lt (order hi₁ hi₂ (tu₁ _ u₁.start_mem_support) (tu₂ _ u₂.start_mem_support) oi₁ oi₂)
        (order hj₁ hi₂ (tv₁ _ v₁.start_mem_support) (tu₂ _ u₂.start_mem_support) oj₁ oi₂))
      (max_lt (order hi₁ hj₂ (tu₁ _ u₁.start_mem_support) (tv₂ _ v₂.start_mem_support) oi₁ oj₂)
        (order hj₁ hj₂ (tv₁ _ v₁.start_mem_support) (tv₂ _ v₂.start_mem_support) oj₁ oj₂)))

end FPPLattice
