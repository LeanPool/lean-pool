/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.Contact.Defs
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarGeometry
import LeanPool.FPPFluctuations.Lattice.Contact.Prefixes
import LeanPool.FPPFluctuations.Lattice.Contact.Bounds
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The planar contact bound for ordered offers and for two ordered single sources. -/

public section

open Set
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

namespace StripCompetition

variable (K : StripCompetition)

private abbrev HasContactGeodesics (ω : Config 1) : Prop :=
  ∀ x y : Vertex 1, InStrip 0 K.N x → InStrip 0 K.N y →
    ∃ γ : (latticeGraph 1).Walk x y, IsStripWalk 0 K.N γ ∧ γ.IsPath ∧
      (walkCost ω γ : ℝ≥0∞) = stripTime 0 K.N ω x y

private structure ContactBranch (N a : ℤ) where
  ordinate : ℤ
  endpoint : Vertex 1
  walk : (latticeGraph 1).Walk (vtx a ordinate) endpoint
  inStrip : ∀ x ∈ walk.support, InStrip 0 N x

private theorem contact_prefix (hN : 2 ≤ K.N) (h₁ : K.I₁.Nonempty) (ω : Config 1)
    (hgeo : K.HasContactGeodesics ω) {c h : ℝ} (hh : 0 ≤ h)
    {p x : Vertex 1} (hp : InStrip 0 K.N p)
    (hd : stripTime 0 K.N ω p x ≤ ENNReal.ofReal h)
    (I : Finset ℤ) (G : ℤ → ℝ)
    (heq : K.D ω c x = famArrival K.N ω I G x)
    (hle : ∀ y, K.D ω c y ≤ famArrival K.N ω I G y) :
    ∃ b : ContactBranch K.N 0, b.endpoint = x ∧ b.ordinate ∈ I ∧
      famArrival K.N ω I G (vtx 0 b.ordinate) = (G b.ordinate : EReal) ∧
      ((G b.ordinate : EReal) + (walkCost ω b.walk : ℝ≥0∞) = famArrival K.N ω I G b.endpoint) ∧
      IsStripWalk 0 K.N b.walk ∧
      ∀ y ∈ b.walk.support,
        (K.D ω c y).toReal ≤ (K.D ω c p).toReal + 2 * h - contactDist K.N ω p y := by
  have hx := contact_inStrip_of_dist_lt_top hp (hd.trans_lt ENNReal.ofReal_lt_top)
  have ht : famArrival K.N ω I G x < ⊤ := by
    rw [← heq, ← contactD_coe hN h₁ ω c hx]
    exact EReal.coe_lt_top _
  obtain ⟨i, hi, _, ha⟩ := exists_famArrival_eq_offer_of_lt_top K.N ω G x ht
  have hs : InStrip 0 K.N (vtx 0 i) := ⟨le_rfl, by change 0 ≤ K.N; omega⟩
  have hstart : famArrival K.N ω I G (vtx 0 i) = (G i : EReal) := by
    refine le_antisymm ?_ ?_
    · simpa only [stripTime_self, EReal.coe_ennreal_zero, add_zero] using
        famArrival_le_offer K.N ω G hi (vtx 0 i)
    · have h := famArrival_le_add K.N ω I G (vtx 0 i) x
      rw [ha, ← contactDist_coe hN ω hs hx] at h
      exact (EReal.addLECancellable_coe _).add_le_add_iff_right.mp h
  obtain ⟨w, hw, _, hc⟩ := hgeo _ _ hs hx
  refine ⟨⟨i, x, w, fun y hy => contact_support_inStrip w hw hs hy⟩, rfl, hi, hstart,
    by rw [hc, ha], hw, ?_⟩
  exact fun y hy => contactD_prefix_bound hN h₁ ω hs hp hx
    ((contactDist_le_iff hN ω hp hx hh).mpr hd) w hw hc (heq.trans ha)
    (fun z => (hle z).trans (famArrival_le_offer K.N ω G hi z)) hy

private theorem contact_branch_one (hN : 2 ≤ K.N) (h₁ : K.I₁.Nonempty) (ω : Config 1)
    (hgeo : K.HasContactGeodesics ω) {c h : ℝ} (hh : 0 ≤ h) {p : Vertex 1}
    (hp : K.IsContact ω c h p) :
    ∃ b : ContactBranch K.N 0, b.ordinate ∈ K.I₁ ∧
      K.A₁ ω (vtx 0 b.ordinate) = (K.G₁ b.ordinate : EReal) ∧
      stripTime 0 K.N ω p b.endpoint ≤ ENNReal.ofReal (2 * h) ∧
      (∀ y ∈ b.walk.support, K.A₁ ω y < K.A₂ ω c y) ∧
      ∀ y ∈ b.walk.support,
        (K.D ω c y).toReal ≤ (K.D ω c p).toReal + 2 * h - contactDist K.N ω p y := by
  obtain ⟨x, hd, hx⟩ := hp.2.1
  obtain ⟨b, hb, hi, hstart, hm, hs, hbound⟩ := K.contact_prefix hN h₁ ω hgeo hh
    (K.contact_inStrip ω hp) hd K.I₁ K.G₁ (min_eq_left hx.le) (fun _ => min_le_left _ _)
  rw [← hb] at hd hx
  exact ⟨b, hi, hstart, hd.trans (ENNReal.ofReal_le_ofReal (by linarith only [hh])),
    fun y hy => K.A₁_lt_A₂_of_mem_support ω c hi b.walk hs hm hx hy, hbound⟩

private theorem contact_branch_two (hN : 2 ≤ K.N) (h₁ : K.I₁.Nonempty) (ω : Config 1)
    (hgeo : K.HasContactGeodesics ω) {c h : ℝ} (hh : 0 ≤ h) {p : Vertex 1}
    (hp : K.IsContact ω c h p) :
    ∃ b : ContactBranch K.N 0, b.ordinate ∈ K.I₂ ∧
      K.A₂ ω c (vtx 0 b.ordinate) = ((K.G₂ b.ordinate + c : ℝ) : EReal) ∧
      stripTime 0 K.N ω p b.endpoint ≤ ENNReal.ofReal (2 * h) ∧
      (∀ y ∈ b.walk.support, K.A₂ ω c y < K.A₁ ω y) ∧
      ∀ y ∈ b.walk.support,
        (K.D ω c y).toReal ≤ (K.D ω c p).toReal + 2 * h - contactDist K.N ω p y := by
  obtain ⟨x, hd, hx⟩ := hp.2.2
  obtain ⟨b, hb, hi, hstart, hm, hs, hbound⟩ := K.contact_prefix hN h₁ ω hgeo hh
    (K.contact_inStrip ω hp) hd K.I₂ (fun i => K.G₂ i + c) (min_eq_right hx.le)
    (fun _ => min_le_right _ _)
  rw [← hb] at hd hx
  exact ⟨b, hi, hstart, hd.trans (ENNReal.ofReal_le_ofReal (by linarith only [hh])),
    fun y hy => K.A₂_lt_A₁_of_mem_support ω c hi b.walk hs hm hx hy, hbound⟩

private theorem contact_branch_terminal (hN : 2 ≤ K.N) (h₁ : K.I₁.Nonempty) (h₂ : K.I₂.Nonempty)
    (ω : Config 1) (hgeo : K.HasContactGeodesics ω)
    {c h : ℝ} {p : Vertex 1} (hp : K.IsContact ω c h p) {j : ℤ}
    (hv : K.V ω p = (stripTime 0 K.N ω p (vtx K.N j) : EReal) + (K.F j : EReal)) :
    ∃ b : ContactBranch K.N K.N, b.endpoint = p ∧
      ∀ y ∈ b.walk.support,
        (K.D ω c p).toReal + contactDist K.N ω p y - h ≤ (K.D ω c y).toReal := by
  have hps := K.contact_inStrip ω hp
  have hj : InStrip 0 K.N (vtx K.N j) := ⟨by change 0 ≤ K.N; omega, le_rfl⟩
  obtain ⟨w, hw, _, hc⟩ := hgeo _ _ hps hj
  refine ⟨⟨j, p, w.reverse, fun y hy => contact_support_inStrip w hw hps
    (by simpa only [Walk.support_reverse, List.mem_reverse] using hy)⟩, rfl, ?_⟩
  intro y hy
  exact contactD_tail_bound hN h₁ h₂ ω hps hp hv w hw hc
    (by simpa only [Walk.support_reverse, List.mem_reverse] using hy)

private def contactBall (ω : Config 1) (h : ℝ) (p : Vertex 1) : Set (Vertex 1) :=
  {x | stripTime 0 K.N ω p x ≤ ENNReal.ofReal (2 * h)}

private theorem contactBall_subset (ω : Config 1) (h : ℝ) {p : Vertex 1}
    (hp : InStrip 0 K.N p) : K.contactBall ω h p ⊆ {x | InStrip 0 K.N x} :=
  fun _ hx => contact_inStrip_of_dist_lt_top hp (hx.trans_lt ENNReal.ofReal_lt_top)

private theorem contactBall_connected (hN : 2 ≤ K.N) (ω : Config 1)
    (hgeo : K.HasContactGeodesics ω) {h : ℝ} (hh : 0 ≤ h)
    {p : Vertex 1} (hp : InStrip 0 K.N p) : IsWalkConnected (K.contactBall ω h p) := by
  have hr : 0 ≤ 2 * h := mul_nonneg (by norm_num) hh
  have route (x : Vertex 1) (hx : x ∈ K.contactBall ω h p) :
      ∃ w : (latticeGraph 1).Walk p x, ∀ y ∈ w.support, y ∈ K.contactBall ω h p := by
    have hxs := K.contactBall_subset ω h hp hx
    obtain ⟨w, hw, _, hc⟩ := hgeo p x hp hxs
    refine ⟨w, fun y hy => ?_⟩
    have hys := contact_support_inStrip w hw hp hy
    have hadd := contactDist_add_of_mem_support hN ω hp hxs w hw hc hy
    have hpx := (contactDist_le_iff hN ω hp hxs hr).mpr hx
    have hn : 0 ≤ contactDist K.N ω y x := ENNReal.toReal_nonneg
    exact (contactDist_le_iff hN ω hp hys hr).mp (by linarith only [hadd, hpx, hn])
  intro x hx y hy
  obtain ⟨u, hu⟩ := route x hx
  obtain ⟨v, hv⟩ := route y hy
  refine ⟨u.reverse.append v, ?_⟩
  intro z hz
  rw [Walk.support_append, List.mem_append, Walk.support_reverse, List.mem_reverse] at hz
  exact hz.elim (hu z) (fun hz => hv z (List.mem_of_mem_tail hz))

private theorem contact_arms_pairwise {α β : Type*} (f : α → Set β) {A B C : α}
    (hab : Disjoint (f A) (f B)) (hac : Disjoint (f A) (f C)) (hbc : Disjoint (f B) (f C)) :
    Pairwise fun i j : Fin 3 => Disjoint (f (![A, B, C] i)) (f (![A, B, C] j)) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
  | exact (hij rfl).elim
  | exact hab
  | exact hac
  | exact hbc
  | exact hab.symm
  | exact hac.symm
  | exact hbc.symm

private def ContactBranch.join {a : ℤ} (u v : ContactBranch K.N a) (e : ℤ)
    (he : (a = 0 ∧ e = -1) ∨ (a = K.N ∧ e = K.N + 1)) : ContactArm K.N :=
  ⟨a, e, u.ordinate, v.ordinate, u.endpoint, v.endpoint, u.walk, v.walk,
    u.inStrip, v.inStrip, he⟩

private theorem contact_stripTime_le_of_ordered_starts (hN : 2 ≤ K.N)
    (h₁ : K.I₁.Nonempty) (h₂ : K.I₂.Nonempty) (ω : Config 1) (hgeo : K.HasContactGeodesics ω)
    (hV : ∀ x : Vertex 1, InStrip 0 K.N x → ∃ j : ℤ,
      K.V ω x = (stripTime 0 K.N ω x (vtx K.N j) : EReal) + (K.F j : EReal))
    (hball : ∀ (x : Vertex 1) (r : ℝ≥0∞), r < ⊤ → {y | stripTime 0 K.N ω x y ≤ r}.Finite)
    {c h : ℝ} (hh : 1 ≤ h) {p q : Vertex 1} (hp : K.IsContact ω c h p)
    (hq : K.IsContact ω c h q)
    (hord : ∀ i ∈ K.I₁, ∀ j ∈ K.I₂, K.A₁ ω (vtx 0 i) < K.A₂ ω c (vtx 0 i) →
      K.A₂ ω c (vtx 0 j) < K.A₁ ω (vtx 0 j) →
      K.A₁ ω (vtx 0 i) = (K.G₁ i : EReal) →
      K.A₂ ω c (vtx 0 j) = ((K.G₂ j + c : ℝ) : EReal) → i < j) :
    stripTime 0 K.N ω p q ≤
      ENNReal.ofReal (|(K.D ω c p).toReal - (K.D ω c q).toReal| + 10 * h) := by
  have hh₀ : 0 ≤ h := by linarith only [hh]
  have hr : 0 ≤ 2 * h := mul_nonneg (by norm_num) hh₀
  have hps := K.contact_inStrip ω hp
  have hqs := K.contact_inStrip ω hq
  let d := contactDist K.N ω
  let D (x : Vertex 1) := (K.D ω c x).toReal
  by_contra hn
  have hfar : |D p - D q| + 10 * h < d p q := by
    apply lt_of_not_ge
    intro ht
    exact hn ((contactDist_le_iff hN ω hps hqs
      (add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) hh₀))).mp ht)
  let B := K.contactBall ω h p
  let C := K.contactBall ω h q
  have hBs := K.contactBall_subset ω h hps
  have hCs := K.contactBall_subset ω h hqs
  have hpb : p ∈ B := by
    change stripTime 0 K.N ω p p ≤ _
    rw [stripTime_self]
    exact bot_le
  have hqc : q ∈ C := by
    change stripTime 0 K.N ω q q ≤ _
    rw [stripTime_self]
    exact bot_le
  have hnear {r x : Vertex 1} (hrs : InStrip 0 K.N r) (hx : x ∈ K.contactBall ω h r) :
      d r x ≤ 2 * h :=
    (contactDist_le_iff hN ω hrs (K.contactBall_subset ω h hrs hx) hr).mpr hx
  have hsum {r t x : Vertex 1} (hrs : InStrip 0 K.N r) (hts : InStrip 0 K.N t)
      (hx : InStrip 0 K.N x) : d r t ≤ d r x + d t x := by
    have ht := contactDist_triangle hN ω hrs hx hts
    rwa [contactDist_symm _ _ x t] at ht
  have habs₁ : D p - D q ≤ |D p - D q| := le_abs_self _
  have habs₂ : D q - D p ≤ |D p - D q| := by linarith only [neg_abs_le (D p - D q)]
  have hBC : Disjoint B C := Set.disjoint_left.mpr fun x hx hy => by
    have ht := hsum hps hqs (hBs hx)
    linarith only [ht, hnear hps hx, hnear hqs hy, hfar, abs_nonneg (D p - D q), hh₀]
  have hfar' : |D q - D p| + 10 * h < d q p := by
    have he : d q p = d p q := contactDist_symm _ _ q p
    rwa [abs_sub_comm, he]
  have misses {r t x : Vertex 1} (hrs : InStrip 0 K.N r) (hts : InStrip 0 K.N t)
      (hbig : |D r - D t| + 10 * h < d r t)
      (hb : D x ≤ D r + 2 * h - d r x ∨ D r + d r x - h ≤ D x) :
      x ∉ K.contactBall ω h t := by
    intro hx
    have hxs := K.contactBall_subset ω h hts hx
    have ht := hsum hrs hts hxs
    have hu := contactD_le_add_dist hN h₁ ω c hts hxs
    have hl := contactD_le_add_dist hN h₁ ω c hxs hts
    rw [contactDist_symm _ _ x t] at hl
    have hn := hnear hts hx
    rcases hb with hb | hb
    · linarith only [hb, ht, hl, hn, hbig, le_abs_self (D r - D t), hh₀]
    · linarith only [hb, ht, hu, hn, hbig, neg_abs_le (D r - D t), hh₀]
  have overlap {x : Vertex 1} (hx : InStrip 0 K.N x)
      (hpre : D x ≤ D p + 2 * h - d p x ∨ D x ≤ D q + 2 * h - d q x)
      (htail : D p + d p x - h ≤ D x ∨ D q + d q x - h ≤ D x) : x ∈ B ∪ C := by
    rcases hpre with hp' | hq' <;> rcases htail with hp'' | hq''
    · exact Or.inl ((contactDist_le_iff hN ω hps hx hr).mp
        (by linarith only [hp', hp'', hh₀]))
    · exfalso
      linarith only [hp', hq'', hsum hps hqs hx, hfar, habs₁, hh₀]
    · exfalso
      linarith only [hq', hp'', hsum hps hqs hx, hfar, habs₂, hh₀]
    · exact Or.inr ((contactDist_le_iff hN ω hqs hx hr).mp
        (by linarith only [hq', hq'', hh₀]))
  obtain ⟨a, ha, hag, hab, hat, had⟩ := K.contact_branch_one hN h₁ ω hgeo hh₀ hp
  obtain ⟨b, hb, hbg, hbc, hbt, hbd⟩ := K.contact_branch_one hN h₁ ω hgeo hh₀ hq
  obtain ⟨u, hu, hug, hub, hut, hud⟩ := K.contact_branch_two hN h₁ ω hgeo hh₀ hp
  obtain ⟨v, hv, hvg, hvc, hvt, hvd⟩ := K.contact_branch_two hN h₁ ω hgeo hh₀ hq
  obtain ⟨j, hj⟩ := hV p hps
  obtain ⟨k, hk⟩ := hV q hqs
  obtain ⟨s, hs, hsd⟩ := K.contact_branch_terminal hN h₁ h₂ ω hgeo hp hj
  obtain ⟨t, ht, htd⟩ := K.contact_branch_terminal hN h₁ h₂ ω hgeo hq hk
  let A := ContactBranch.join K a b (-1) (Or.inl ⟨rfl, rfl⟩)
  let E := ContactBranch.join K u v (-1) (Or.inl ⟨rfl, rfl⟩)
  let T := ContactBranch.join K s t (K.N + 1) (Or.inr ⟨rfl, rfl⟩)
  have hAE : Disjoint (A.inside \ (B ∪ C)) (E.inside \ (B ∪ C)) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have hxt := hx.1.elim (hat x) (hbt x)
    exact hxt.not_gt (hy.1.elim (hut x) (hvt x))
  have prefix_tail (M : ContactArm K.N)
      (hm : ∀ x ∈ M.inside, D x ≤ D p + 2 * h - d p x ∨ D x ≤ D q + 2 * h - d q x) :
      Disjoint (M.inside \ (B ∪ C)) (T.inside \ (B ∪ C)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hx.2 (overlap (hy.1.elim (s.inStrip x) (t.inStrip x)) (hm x hx.1)
      (hy.1.elim (fun h => Or.inl (hsd x h)) (fun h => Or.inr (htd x h))))
  have hAEout : Disjoint A.outside E.outside := by
    apply ContactArm.outside_disjoint_of_max_lt_min
    change max a.ordinate b.ordinate < min u.ordinate v.ordinate
    exact lt_min
      (max_lt (hord _ ha _ hu (hat _ a.walk.start_mem_support) (hut _ u.walk.start_mem_support) hag
        hug)
        (hord _ hb _ hu (hbt _ b.walk.start_mem_support) (hut _ u.walk.start_mem_support) hbg hug))
      (max_lt (hord _ ha _ hv (hat _ a.walk.start_mem_support) (hvt _ v.walk.start_mem_support) hag
        hvg)
        (hord _ hb _ hv (hbt _ b.walk.start_mem_support) (hvt _ v.walk.start_mem_support) hbg hvg))
  have hext : (-1 : ℤ) ≠ K.N + 1 := by omega
  refine ContactArm.not_three_contact_arms ![A, E, T] hBs hCs
    (hball p _ ENNReal.ofReal_lt_top) (hball q _ ENNReal.ofReal_lt_top)
    (K.contactBall_connected hN ω hgeo hh₀ hps) (K.contactBall_connected hN ω hgeo hh₀ hqs)
    hBC ?_ ?_ ?_ ?_
    (contact_arms_pairwise (fun (M : ContactArm K.N) => M.inside \ (B ∪ C)) hAE
      (prefix_tail A fun x hx => hx.elim (fun h => Or.inl (had x h)) (fun h => Or.inr (hbd x h)))
      (prefix_tail E fun x hx => hx.elim (fun h => Or.inl (hud x h)) (fun h => Or.inr (hvd x h))))
    (contact_arms_pairwise ContactArm.outside hAEout
      (ContactArm.outside_disjoint_of_exterior_ne hext)
      (ContactArm.outside_disjoint_of_exterior_ne hext))
  · intro i
    fin_cases i
    · exact hab
    · exact hub
    · change s.endpoint ∈ B
      rw [hs]
      exact hpb
  · intro i
    fin_cases i
    · exact hbc
    · exact hvc
    · change t.endpoint ∈ C
      rw [ht]
      exact hqc
  · intro i
    fin_cases i
    · exact Set.disjoint_left.mpr fun x hx => misses hps hqs hfar (Or.inl (had x hx))
    · exact Set.disjoint_left.mpr fun x hx => misses hps hqs hfar (Or.inl (hud x hx))
    · exact Set.disjoint_left.mpr fun x hx => misses hps hqs hfar (Or.inr (hsd x hx))
  · intro i
    fin_cases i
    · exact Set.disjoint_left.mpr fun x hx => misses hqs hps hfar' (Or.inl (hbd x hx))
    · exact Set.disjoint_left.mpr fun x hx => misses hqs hps hfar' (Or.inl (hvd x hx))
    · exact Set.disjoint_left.mpr fun x hx => misses hqs hps hfar' (Or.inr (htd x hx))

/-- **Lemma `planar`** (lattice.tex Lemma 3.1 l.252–263; aperture.tex eq. `plan` l.233–237), for
ordered families (`I₁ = I₂`, `G₁ − G₂` strictly increasing, aperture.tex eq. `lips`), under the
almost sure regularity of the field: strip geodesics exist, terminal minima are attained, and
strip balls are finite. Two contacts at the same lag satisfy `d(p, q) ≤ |D(p) − D(q)| + 10h`. -/
theorem stripTime_le_of_isContact_of_strictMono (hN : 2 ≤ K.N) (hI : K.I₁ = K.I₂)
    (hIne : K.I₁.Nonempty) (hG : StrictMonoOn (fun i => K.G₁ i - K.G₂ i) K.I₁) (ω : Config 1)
    (hgeo : ∀ x y : Vertex 1, InStrip 0 K.N x → InStrip 0 K.N y →
      ∃ γ : (latticeGraph 1).Walk x y, IsStripWalk 0 K.N γ ∧ γ.IsPath ∧
        ((walkCost ω γ : ℝ≥0∞)) = stripTime 0 K.N ω x y)
    (hV : ∀ x : Vertex 1, InStrip 0 K.N x → ∃ j : ℤ,
      K.V ω x = ((stripTime 0 K.N ω x (vtx K.N j) : ℝ≥0∞) : EReal) + (K.F j : EReal))
    (hball : ∀ (x : Vertex 1) (r : ℝ≥0∞), r < ⊤ → {y | stripTime 0 K.N ω x y ≤ r}.Finite)
    {c h : ℝ} (hh : 1 ≤ h) {p q : Vertex 1} (hp : K.IsContact ω c h p)
    (hq : K.IsContact ω c h q) :
    stripTime 0 K.N ω p q ≤
      ENNReal.ofReal (|(K.D ω c p).toReal - (K.D ω c q).toReal| + 10 * h) := by
  refine K.contact_stripTime_le_of_ordered_starts hN hIne (hI ▸ hIne) ω hgeo hV hball
    hh hp hq ?_
  intro i hi j hj hti htj hgi hgj
  have hi₂ : i ∈ K.I₂ := hI ▸ hi
  have hj₁ : j ∈ K.I₁ := hI.symm ▸ hj
  have hoi : K.A₂ ω c (vtx 0 i) ≤ ((K.G₂ i + c : ℝ) : EReal) := by
    simpa only [A₂, stripTime_self, EReal.coe_ennreal_zero, add_zero] using
      famArrival_le_offer K.N ω (fun k => K.G₂ k + c) hi₂ (vtx 0 i)
  have hoj : K.A₁ ω (vtx 0 j) ≤ (K.G₁ j : EReal) := by
    simpa only [A₁, stripTime_self, EReal.coe_ennreal_zero, add_zero] using
      famArrival_le_offer K.N ω K.G₁ hj₁ (vtx 0 j)
  have hli := hti.trans_le hoi
  have hlj := htj.trans_le hoj
  rw [hgi, EReal.coe_lt_coe_iff] at hli
  rw [hgj, EReal.coe_lt_coe_iff] at hlj
  by_contra! hji
  have hmono := hG.monotoneOn hj₁ hi hji
  change K.G₁ j - K.G₂ j ≤ K.G₁ i - K.G₂ i at hmono
  linarith only [hli, hlj, hmono]

/-- **Lemma `planar`** for two single sources (lattice.tex Lemma 3.1, `I₁ = {i}`, `I₂ = {j}`,
`i < j`): the same conclusion. -/
theorem stripTime_le_of_isContact_of_lt (hN : 2 ≤ K.N) {i j : ℤ} (hij : i < j)
    (hI₁ : K.I₁ = {i}) (hI₂ : K.I₂ = {j}) (ω : Config 1)
    (hgeo : ∀ x y : Vertex 1, InStrip 0 K.N x → InStrip 0 K.N y →
      ∃ γ : (latticeGraph 1).Walk x y, IsStripWalk 0 K.N γ ∧ γ.IsPath ∧
        ((walkCost ω γ : ℝ≥0∞)) = stripTime 0 K.N ω x y)
    (hV : ∀ x : Vertex 1, InStrip 0 K.N x → ∃ j : ℤ,
      K.V ω x = ((stripTime 0 K.N ω x (vtx K.N j) : ℝ≥0∞) : EReal) + (K.F j : EReal))
    (hball : ∀ (x : Vertex 1) (r : ℝ≥0∞), r < ⊤ → {y | stripTime 0 K.N ω x y ≤ r}.Finite)
    {c h : ℝ} (hh : 1 ≤ h) {p q : Vertex 1} (hp : K.IsContact ω c h p)
    (hq : K.IsContact ω c h q) :
    stripTime 0 K.N ω p q ≤
      ENNReal.ofReal (|(K.D ω c p).toReal - (K.D ω c q).toReal| + 10 * h) := by
  refine K.contact_stripTime_le_of_ordered_starts hN (by simp [hI₁]) (by simp [hI₂])
    ω hgeo hV hball hh hp hq ?_
  intro a ha b hb _ _ _ _
  rw [hI₁, Finset.mem_singleton] at ha
  rw [hI₂, Finset.mem_singleton] at hb
  simpa only [ha, hb] using hij

end StripCompetition
end FPPLattice
