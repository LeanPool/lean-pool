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
public import LeanPool.FPPFluctuations.Lattice.Exploration.Defs
public import LeanPool.FPPFluctuations.Lattice.Planar.Defs
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Constructions.Pi
import LeanPool.FPPFluctuations.Lattice.Contact.Prefixes
import LeanPool.FPPFluctuations.Lattice.Contact.Bounds
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Lowering on the old exploration labels and preservation of opposite minimizing prefixes. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory SimpleGraph Set
open scoped NNReal ENNReal

/-- Boolean true selects family one. -/
@[expose] noncomputable def StripCompetition.offered (K : StripCompetition) (typ : Bool)
    (c : ℝ) (i : ℤ) : ℝ :=
  if typ then K.G₁ i else K.G₂ i + c

/-- The independent samples and coins used in predictable lowering. -/
@[expose] noncomputable def apertureDropLaw (F : Measure ℝ≥0) (S : Finset (Edge 1)) :
    Measure ((S → unitInterval) × (S → ℝ≥0)) :=
  (Measure.pi fun _ : S => (volume : Measure unitInterval)).prod (Measure.pi fun _ : S => F)

/-- Direct patch on the old strip exploration labels. A predictable reader realizes this
array almost surely at each tie-free lag. -/
@[expose] noncomputable def StripCompetition.dropConfig (K : StripCompetition) (S : Finset (Edge 1))
    (ε : ℝ) (ω : Config 1) (c : ℝ) (typ : Bool)
    (q : (S → unitInterval) × (S → ℝ≥0)) : Config 1 := by
  classical
  exact fun e => if he : e ∈ S then
    if edgeLabel 0 K.N ω (K.I₁.image (vtx 0)) (fun x => K.G₁ (vtxY x))
        (K.I₂.image (vtx 0)) (fun x => K.G₂ (vtxY x) + c) e = typ ∧
        (q.1 ⟨e, he⟩ : ℝ) < ε
    then min (ω e) (q.2 ⟨e, he⟩) else ω e
  else ω e

/-- The witness allowance remains separate from the route allowance. -/
@[expose] def StripCompetition.HasStrictWitnesses (K : StripCompetition)
    (ω : Config 1) (c h : ℝ) (p : Vertex 1) : Prop :=
  (∃ x, stripTime 0 K.N ω p x ≤ ENNReal.ofReal h ∧ K.A₁ ω x < K.A₂ ω c x) ∧
  (∃ x, stripTime 0 K.N ω p x ≤ ENNReal.ofReal h ∧ K.A₂ ω c x < K.A₁ ω x)

theorem StripCompetition.dropConfig_le (K : StripCompetition) (S : Finset (Edge 1))
    (ε : ℝ) (ω : Config 1) (c : ℝ) (typ : Bool)
    (q : (S → unitInterval) × (S → ℝ≥0)) :
    K.dropConfig S ε ω c typ q ≤ ω := by
  intro e
  unfold dropConfig
  split
  · split
    · exact min_le_left _ _
    · exact le_rfl
  · exact le_rfl

theorem StripCompetition.dropConfig_eq_of_not_mem (K : StripCompetition) (S : Finset (Edge 1))
    (ε : ℝ) (ω : Config 1) (c : ℝ) (typ : Bool)
    (q : (S → unitInterval) × (S → ℝ≥0)) {e : Edge 1} (he : e ∉ S) :
    K.dropConfig S ε ω c typ q e = ω e := by
  simp only [dropConfig, dite_eq_right he]

private theorem drop_label_of_changed (K : StripCompetition) (S : Finset (Edge 1))
    (ε : ℝ) (ω : Config 1) (c : ℝ) (typ : Bool)
    (q : (S → unitInterval) × (S → ℝ≥0)) {e : Edge 1}
    (he : K.dropConfig S ε ω c typ q e ≠ ω e) :
    edgeLabel 0 K.N ω (K.I₁.image (vtx 0)) (fun x => K.G₁ (vtxY x))
      (K.I₂.image (vtx 0)) (fun x => K.G₂ (vtxY x) + c) e = typ := by
  unfold StripCompetition.dropConfig at he
  split at he
  · split at he
    · rename_i h
      exact h.1
    · exact (he rfl).elim
  · exact (he rfl).elim

theorem drop_stripTime_mono {ω₁ ω₂ : Config 1} (h : ω₁ ≤ ω₂)
    (N : ℤ) (x y : Vertex 1) : stripTime 0 N ω₁ x y ≤ stripTime 0 N ω₂ x y := by
  refine le_iInf₂ fun γ hγ => (stripTime_le_walkCost _ _ _ _ hγ).trans ?_
  apply ENNReal.coe_le_coe.mpr
  clear hγ
  induction γ with
  | nil => exact le_rfl
  | cons hadj tail ih => exact add_le_add (h _) ih

private theorem drop_famArrival_mono {ω₁ ω₂ : Config 1} (h : ω₁ ≤ ω₂)
    (N : ℤ) (I : Finset ℤ) (G : ℤ → ℝ) (x : Vertex 1) :
    famArrival N ω₁ I G x ≤ famArrival N ω₂ I G x := by
  refine le_iInf₂ fun i hi => (famArrival_le_offer N ω₁ G hi x).trans ?_
  exact add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (drop_stripTime_mono h _ _ _)) _

private theorem drop_offerTime_image (N : ℤ) (ω : Config 1) (I : Finset ℤ)
    (G : ℤ → ℝ) (x : Vertex 1) :
    offerTime 0 N ω (I.image (vtx 0)) (fun y => G (vtxY y)) x = famArrival N ω I G x := by
  classical
  apply le_antisymm
  · refine le_iInf₂ fun i hi => ?_
    have h := iInf₂_le (vtx 0 i) (Finset.mem_image_of_mem (vtx 0) hi)
      (f := fun s (_ : s ∈ I.image (vtx 0)) =>
        (G (vtxY s) : EReal) + (stripTime 0 N ω s x : EReal))
    exact h
  · refine le_iInf₂ fun s hs => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
    exact famArrival_le_offer N ω G hi x

private theorem drop_label_endpoint (K : StripCompetition) (ω : Config 1) (c : ℝ)
    {u v : Vertex 1}
    (hadj : (latticeGraph 1).Adj u v) (typ : Bool)
    (hlab : edgeLabel 0 K.N ω (K.I₁.image (vtx 0)) (fun x => K.G₁ (vtxY x))
      (K.I₂.image (vtx 0)) (fun x => K.G₂ (vtxY x) + c) ⟨s(u, v), hadj⟩ = typ) :
    ∃ z, (z = u ∨ z = v) ∧ K.D ω c z ≤ K.D ω c u ∧
      (if typ then K.A₁ ω z else K.A₂ ω c z) = K.D ω c z := by
  classical
  have hA (z : Vertex 1) : offerTime 0 K.N ω (K.I₁.image (vtx 0))
      (fun x => K.G₁ (vtxY x)) z = K.A₁ ω z := drop_offerTime_image _ _ _ _ _
  have hB (z : Vertex 1) : offerTime 0 K.N ω (K.I₂.image (vtx 0))
      (fun x => K.G₂ (vtxY x) + c) z = K.A₂ ω c z :=
    drop_offerTime_image K.N ω K.I₂ (fun i => K.G₂ i + c) z
  simp only [edgeLabel, hA, hB, Sym2.mem_iff] at hlab
  cases typ with
  | true =>
    obtain ⟨z, hz, hlt, hmin⟩ := decide_eq_true_eq.mp hlab
    exact ⟨z, hz, hmin u (Or.inl rfl), (min_eq_left hlt.le).symm⟩
  | false =>
    have hnone := decide_eq_false_iff_not.mp hlab
    rcases le_total (K.D ω c u) (K.D ω c v) with h | h
    · have hnot : ¬K.A₁ ω u < K.A₂ ω c u := by
        intro hlt
        exact hnone ⟨u, Or.inl rfl, hlt, fun y hy => by
          rcases hy with rfl | rfl
          · exact le_rfl
          · exact h⟩
      exact ⟨u, Or.inl rfl, le_rfl, (min_eq_right (le_of_not_gt hnot)).symm⟩
    · have hnot : ¬K.A₁ ω v < K.A₂ ω c v := by
        intro hlt
        exact hnone ⟨v, Or.inr rfl, hlt, fun y hy => by
          rcases hy with rfl | rfl
          · exact h
          · exact le_rfl⟩
      exact ⟨v, Or.inr rfl, h, (min_eq_right (le_of_not_gt hnot)).symm⟩

private theorem drop_cons_strip {N : ℤ} {u v x : Vertex 1} {hadj : (latticeGraph 1).Adj u v}
    {tail : (latticeGraph 1).Walk v x} (h : IsStripWalk 0 N (tail.cons hadj)) :
    (⟨s(u, v), hadj⟩ : Edge 1) ∈ stripEdgeSet 0 N ∧ IsStripWalk 0 N tail := by
  exact ⟨h ⟨(u, v), hadj⟩ (by simp [Walk.darts_cons]),
    fun d hd => h d (by simp [Walk.darts_cons, hd])⟩

/-- Split a walk at the first changed edge. -/
theorem drop_exists_first_changed {ω ω' : Config 1} {s₀ x : Vertex 1}
    (γ : (latticeGraph 1).Walk s₀ x)
    (h : ∃ e : Edge 1, (e : Sym2 (Vertex 1)) ∈ γ.edges ∧ ω' e ≠ ω e) :
    ∃ (u v : Vertex 1) (hadj : (latticeGraph 1).Adj u v)
      (pre : (latticeGraph 1).Walk s₀ u) (post : (latticeGraph 1).Walk v x),
      γ = pre.append (post.cons hadj) ∧ walkCost ω' pre = walkCost ω pre ∧
      ω' ⟨s(u, v), hadj⟩ ≠ ω ⟨s(u, v), hadj⟩ := by
  classical
  induction γ with
  | nil => simp at h
  | @cons a b x hadj tail ih =>
    by_cases hc : ω' ⟨s(a, b), hadj⟩ = ω ⟨s(a, b), hadj⟩
    · obtain ⟨e, he, hne⟩ := h
      rw [Walk.edges_cons, List.mem_cons] at he
      rcases he with he | he
      · have he' : e = ⟨s(a, b), hadj⟩ := Subtype.ext he
        exact (hne (he' ▸ hc)).elim
      · obtain ⟨u, v, huv, pre, post, hγ, hp, hn⟩ := ih ⟨e, he, hne⟩
        exact ⟨u, v, huv, pre.cons hadj, post, by rw [Walk.cons_append, ← hγ],
          by rw [walkCost_cons, walkCost_cons, hp, hc], hn⟩
    · exact ⟨a, b, hadj, .nil, tail, rfl, rfl, hc⟩

private theorem drop_D_le_prefix (K : StripCompetition) (ω : Config 1) (c : ℝ)
    (typ : Bool) {i : ℤ} (hi : i ∈ if typ then K.I₁ else K.I₂)
    {x : Vertex 1} (γ : (latticeGraph 1).Walk (vtx 0 i) x) (hγ : IsStripWalk 0 K.N γ) :
    K.D ω c x ≤ ((K.offered typ c i + (walkCost ω γ : ℝ) : ℝ) : EReal) := by
  rw [EReal.coe_add, ← EReal.coe_nnreal_eq_coe_real]
  have h := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (stripTime_le_walkCost _ _ ω γ hγ)
  cases typ
  · exact (min_le_right _ _).trans ((famArrival_le_offer K.N ω (fun j => K.G₂ j + c) hi x).trans
      (add_le_add_right h _))
  · exact (min_le_left _ _).trans ((famArrival_le_offer K.N ω K.G₁ hi x).trans (add_le_add_right h
  _))

private theorem drop_D_eq_prefix (K : StripCompetition) (ω : Config 1) (c : ℝ)
    (hN : 2 ≤ K.N) (h₁ : K.I₁.Nonempty)
    (typ : Bool) {i : ℤ} (hi : i ∈ if typ then K.I₁ else K.I₂)
    {u x : Vertex 1} (pre : (latticeGraph 1).Walk (vtx 0 i) u)
    (post : (latticeGraph 1).Walk u x)
    (hpre : IsStripWalk 0 K.N pre) (hpost : IsStripWalk 0 K.N post)
    (hu : InStrip 0 K.N u)
    (hmin : ((K.offered typ c i + (walkCost ω (pre.append post) : ℝ) : ℝ) : EReal) = K.D ω c x) :
    K.D ω c u = ((K.offered typ c i + (walkCost ω pre : ℝ) : ℝ) : EReal) := by
  refine le_antisymm (drop_D_le_prefix K ω c typ hi pre hpre) ?_
  have hd := K.D_le_D_add ω c u x
  have hc := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (stripTime_le_walkCost _ _ ω post hpost)
  have he := hd.trans (add_le_add_right hc _)
  rw [← hmin, walkCost_append, NNReal.coe_add, ← K.contactD_coe hN h₁ ω c hu,
    EReal.coe_nnreal_eq_coe_real, ← EReal.coe_add, EReal.coe_le_coe_iff] at he
  rw [← K.contactD_coe hN h₁ ω c hu, EReal.coe_le_coe_iff]
  linarith

/-- A new minimizing prefix of the opposite strict type contains no changed edge. -/
theorem walk_eq_of_opposite_minimizing_prefix (K : StripCompetition)
    (S : Finset (Edge 1)) (ε c : ℝ) (ω : Config 1) (typ : Bool)
    (q : (S → unitInterval) × (S → ℝ≥0))
    (hN : 2 ≤ K.N) (h₁ : K.I₁.Nonempty) (_h₂ : K.I₂.Nonempty)
    (_hno : OfferNoTies 0 K.N ω (K.I₁.image (vtx 0)) (fun x => K.G₁ (vtxY x))
      (K.I₂.image (vtx 0)) (fun x => K.G₂ (vtxY x) + c))
    (i : ℤ) (hi : i ∈ if typ then K.I₂ else K.I₁)
    (x : Vertex 1) (γ : (latticeGraph 1).Walk (vtx 0 i) x) (hγ : IsStripWalk 0 K.N γ) :
    let ω' := K.dropConfig S ε ω c typ q
    (if typ then K.A₂ ω' c x < K.A₁ ω' x else K.A₁ ω' x < K.A₂ ω' c x) →
    (((K.offered (!typ) c i + (walkCost ω' γ : ℝ) : ℝ)) : EReal) = K.D ω' c x →
    ∀ e : Edge 1, (e : Sym2 (Vertex 1)) ∈ γ.edges → ω' e = ω e := by
  classical
  let ω' := K.dropConfig S ε ω c typ q
  change _ → _ → ∀ e : Edge 1, (e : Sym2 (Vertex 1)) ∈ γ.edges → ω' e = ω e
  intro hx hmin e he
  by_contra hne
  obtain ⟨u, v, hadj, pre, post, rfl, hcost, hchanged⟩ :=
    drop_exists_first_changed γ ⟨e, he, hne⟩
  have hpre : IsStripWalk 0 K.N pre := fun d hd =>
    hγ d (by rw [Walk.darts_append]; exact List.mem_append_left _ hd)
  have hsuf : IsStripWalk 0 K.N (post.cons hadj) := fun d hd =>
    hγ d (by rw [Walk.darts_append]; exact List.mem_append_right _ hd)
  obtain ⟨hedge, hpost⟩ := drop_cons_strip hsuf
  have hu := hedge.1 u (Sym2.mem_mk_left _ _)
  have hv := hedge.1 v (Sym2.mem_mk_right _ _)
  have hi' : i ∈ if !typ then K.I₁ else K.I₂ := by cases typ <;> exact hi
  have hnew := drop_D_eq_prefix K ω' c hN h₁ (!typ) hi' pre (post.cons hadj)
    hpre hsuf hu hmin
  have hop := drop_D_le_prefix K ω c (!typ) hi' pre hpre
  rw [← hcost, ← hnew] at hop
  let pre' := pre.append ((Walk.nil : (latticeGraph 1).Walk v v).cons hadj)
  have heq : pre'.append post = pre.append (post.cons hadj) := by
    change (pre.append (Walk.nil.cons hadj)).append post = _
    rw [← Walk.append_assoc, Walk.cons_append, Walk.nil_append]
  have hpre' : IsStripWalk 0 K.N pre' := fun d hd =>
    hγ d (by rw [← heq, Walk.darts_append]; exact List.mem_append_left _ hd)
  have hnew' := drop_D_eq_prefix K ω' c hN h₁ (!typ) hi' pre' post
    hpre' hpost hv (heq ▸ hmin)
  have hinc : K.D ω' c u ≤ K.D ω' c v := by
    rw [hnew, hnew', EReal.coe_le_coe_iff]
    dsimp only [pre']
    rw [walkCost_append, NNReal.coe_add]
    exact add_le_add_right (le_add_of_nonneg_right (NNReal.coe_nonneg _)) _
  obtain ⟨z, hz, hminz, hztype⟩ := drop_label_endpoint K ω c hadj typ
    (drop_label_of_changed K S ε ω c typ q hchanged)
  have hzsup : z ∈ (pre.append (post.cons hadj)).support := by
    rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons]
    exact Or.inr (hz.imp id fun hez => by rw [hez]; exact post.start_mem_support)
  have hDz : K.D ω c z ≤ K.D ω' c z :=
    (hminz.trans hop).trans (hz.elim (fun h => h ▸ le_rfl) (fun h => h ▸ hinc))
  have hm := K.dropConfig_le S ε ω c typ q
  rw [EReal.coe_add, ← EReal.coe_nnreal_eq_coe_real] at hmin
  unfold StripCompetition.D at hmin
  cases typ
  · change K.A₁ ω' x < K.A₂ ω' c x at hx
    rw [min_eq_left hx.le] at hmin
    have hzstrict := K.A₁_lt_A₂_of_mem_support ω' c hi _ hγ hmin hx hzsup
    have hle : K.A₂ ω' c z ≤ K.D ω' c z :=
      (drop_famArrival_mono hm K.N K.I₂ (fun i => K.G₂ i + c) z).trans (hztype.le.trans hDz)
    exact hzstrict.not_ge (hle.trans_eq (min_eq_left hzstrict.le))
  · change K.A₂ ω' c x < K.A₁ ω' x at hx
    rw [min_eq_right hx.le] at hmin
    have hzstrict := K.A₂_lt_A₁_of_mem_support ω' c hi _ hγ hmin hx hzsup
    have hle : K.A₁ ω' z ≤ K.D ω' c z :=
      (drop_famArrival_mono hm K.N K.I₁ K.G₁ z).trans (hztype.le.trans hDz)
    exact hzstrict.not_ge (hle.trans_eq (min_eq_right hzstrict.le))

end FPPLattice
