/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Main
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation

/-! Theorem 1.3, both the fractional colouring and the dual estimate of Section 2.
For the gain bound at infinite time one can condition just on the next accepted
edge. At least one of its possible values satisfies the desired loss bound.
Iterate this observation in the induced graph on the surviving vertices. -/

@[expose] public section
namespace EN.Paper

open Finset Samplers
universe u

/-- An induced matching contains no two conflicting edges. -/
def InducedMatching {V : Type u} (G : SimpleGraph V) (M : Finset (Edge G)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, ¬ Conflict G e f

section
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (D : ℕ) (hD : 1 ≤ D) (hm : G.maxDegree ≤ D)

include hD hm in
/-- The weighted average in Proposition 2.2 permits one such choice. -/
theorem gain_step (ineq : MainInequality.{u}) (w : Edge G → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hn : w ≠ 0) :
    ∃ e, 0 < w e ∧ loss G D w e ≤ (5 / 2 : ℝ) * (D : ℝ) ^ 2 * w e := by
  classical
  have hs : 0 ≤ (c₀ : ℝ) * ∑ K : Pattern with K ∉ P5, tK K G w D :=
    mul_nonneg (by norm_num [c₀]) (sum_nonneg fun K _ => tK_nonneg K hm hw)
  have hb : (∑ e, w e * loss G D w e) ≤ (5 / 2 : ℝ) * (D : ℝ) ^ 2 * W₂ G w :=
    (ineq V G D hD hm w hw hn).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_self _ hs) (sq_nonneg _)) (W₂_pos hn).le)
  by_contra! h
  obtain ⟨e,he⟩ : ∃ e, 0 < w e := by
    by_contra! hz
    exact hn (funext fun a => le_antisymm (hz a) (hw a))
  apply (not_lt_of_ge hb)
  rw [W₂, Finset.mul_sum]
  have step (a : Edge G) (ha : 0 < w a) :
      5 / 2 * (D : ℝ) ^ 2 * w a ^ 2 < w a * loss G D w a := by
    linarith only [mul_lt_mul_of_pos_left (h a ha) ha]
  refine sum_lt_sum (fun a _ => ?_) ⟨e,mem_univ e,step e he⟩
  rcases (hw a).eq_or_lt with ha | ha
  · simp [← ha]
  · exact (step a ha).le

/-- A greedy step reduces the vertex count. -/
theorem surviving_card_lt (e : Edge G) :
    Fintype.card {v : V // v ∉ deletionSet G e} < Fintype.card V := by
  obtain ⟨⟨x, y⟩, he⟩ := e
  apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
  intro hs
  obtain ⟨v, hv⟩ := hs y
  apply v.property
  rw [hv]
  exact mem_biUnion.mpr ⟨x, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _),
    (G.mem_neighborFinset _ _).mpr (G.mem_edgeSet.mp he)⟩

/-- Reinsert the chosen edge into any matching of the surviving graph. -/
theorem reinsert (e : Edge G) (S : Set V) (hS : S = {v | v ∉ deletionSet G e})
    (M : Finset (Edge (G.induce S))) (hM : InducedMatching (G.induce S) M) :
    let ι := SimpleGraph.Embedding.induce (G := G) S
    e ∉ M.map ι.mapEdgeSet ∧ InducedMatching G (insert e (M.map ι.mapEdgeSet)) := by
  classical
  intro ι
  have away (f : Edge G) (hf : f ∈ M.map ι.mapEdgeSet) : f ∉ closedConflictSet G e := by
    obtain ⟨a,_,rfl⟩ := mem_map.mp hf
    intro h
    obtain ⟨v,hv⟩ := (mem_filter.mp h).2
    have hv' := survives_mappedEdge G a v (Sym2.mem_toFinset.mp (mem_inter.mp hv).1)
    have hh : v ∈ S := hv'
    rw [hS] at hh
    exact hh (mem_inter.mp hv).2
  constructor
  · intro he
    apply away e he
    obtain ⟨⟨x,y⟩, hp⟩ := e
    exact (mem_closedConflictSet _ _).mpr
      ⟨x,Sym2.mem_mk_left _ _,y,Sym2.mem_mk_right _ _,G.mem_edgeSet.mp hp⟩
  intro a ha b hb hc
  rcases mem_insert.mp ha with rfl | hmA
  · rcases mem_insert.mp hb with rfl | hb
    · exact hc.1 rfl
    · exact away b hb (closedConflict_of_conflict _ hc)
  rcases mem_insert.mp hb with rfl | hb
  · exact away a hmA ((mem_closedConflictSet_comm _ _).mp (closedConflict_of_conflict _ hc))
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hmA
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
  exact hM x hx y hy ((conflict_mapEdgeSet_iff G _ ι x y).mp hc)

include hD hm in
/-- The infinite-time gain estimate for an induced matching. -/
theorem gain (ineq : MainInequality.{u}) (w : Edge G → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ M : Finset (Edge G), InducedMatching G M ∧
      potential G D w ≤ (5 / 2 : ℝ) * (D : ℝ) ^ 2 * ∑ e ∈ M, w e := by
  classical
  suffices all : ∀ n : ℕ, ∀ (W : Type u) [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj], Fintype.card W = n → H.maxDegree ≤ D →
      ∀ z : Edge H → ℝ, (∀ e, 0 ≤ z e) → ∃ M : Finset (Edge H), InducedMatching H M ∧
        potential H D z ≤ (5 / 2 : ℝ) * (D : ℝ) ^ 2 * ∑ e ∈ M, z e from
    all _ V G rfl hm w hw
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ H _ hn hmax z hz
    by_cases zero : z = 0
    · exact ⟨∅,by simp [InducedMatching],by simp [zero,potential]⟩
    obtain ⟨e, _, hstep⟩ := gain_step H D hD hmax ineq z hz zero
    let S : Set W := {v | v ∉ deletionSet H e}
    let ι := SimpleGraph.Embedding.induce (G := H) S
    have hlt : Fintype.card S < n := (surviving_card_lt H e).trans_le hn.le
    obtain ⟨M,hM,hgain⟩ := ih _ hlt S (H.induce S) rfl (induced_maxDegree_le H S D hmax)
      (fun f => z (ι.mapEdgeSet f)) (fun _ => hz _)
    obtain ⟨hnew,hmatch⟩ := reinsert H e S rfl M hM
    refine ⟨_,hmatch,?_⟩
    rw [sum_insert hnew,sum_map,mul_add]
    change potential H D z - potential (H.induce S) D (fun f => z (ι.mapEdgeSet f)) ≤ _ at hstep
    exact (sub_le_iff_le_add.mp hstep).trans (add_le_add_right hgain _)

include hD hm in
omit [DecidableEq V] in
/-- For every nonnegative edge weighting some matching attains the
reciprocal of the fractional bound as a fraction of the total weight. -/
theorem fraction_of_weight (ineq : MainInequality.{u}) (w : Edge G → ℝ)
    (hw : ∀ e, 0 ≤ w e) :
    ∃ M, InducedMatching G M ∧
      (∑ e, w e) ≤ (5 / 4 : ℝ) * (D : ℝ) ^ 2 * ∑ e ∈ M, w e := by
  classical
  obtain ⟨M,h,hgain⟩ := gain G D hD hm ineq w hw
  refine ⟨M,h,?_⟩
  have lower : 2 * ∑ e, w e ≤ potential G D w := by
    rw [mul_sum, potential]
    refine sum_le_sum fun e _ => ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (hw e)
    unfold Φ
    have hs := (edgeSlack_bounds hm e).1
    linarith only [hs,sq_nonneg (edgeSlack G D e)]
  linarith only [hgain,lower]

/-- A colour of weight `w i` is an induced matching `M i`. -/
def HasFractionalStrongColouring (b : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (M : ι → Finset (Edge G)),
    (∀ i, 0 ≤ w i) ∧ (∀ i, InducedMatching G (M i)) ∧
      (∑ i, w i) ≤ b ∧ ∀ e : Edge G, 1 ≤ ∑ i, if e ∈ M i then w i else 0

private noncomputable def incidence (M : Finset (Edge G)) : Edge G → ℝ :=
  fun e => if e ∈ M then 1 else 0

/-- Finite-dimensional separation supplies the required direction of
fractional colouring duality. A negative coordinate of a separating
functional can be discarded because every subset of a matching is a matching. -/
theorem matching_duality (b : ℝ) (hb : 0 < b)
    (h : ∀ z : Edge G → ℝ, (∀ e, 0 ≤ z e) →
      ∃ M, InducedMatching G M ∧ (∑ e, z e) ≤ b * ∑ e ∈ M, z e) :
    HasFractionalStrongColouring G b := by
  classical
  let S : Set (Edge G → ℝ) := {x | ∃ M, InducedMatching G M ∧ incidence G M = x}
  have hfinite : S.Finite := (Set.finite_range (incidence G)).subset (by
    rintro x ⟨M,_,rfl⟩
    exact ⟨M,rfl⟩)
  let x : Edge G → ℝ := fun _ => b⁻¹
  have hx : x ∈ convexHull ℝ S := by
    by_contra hc
    obtain ⟨L,t,ht,hx⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ S)
      (hfinite.isClosed_convexHull ℝ) hc
    let a : Edge G → ℝ := fun e => L (incidence G {e})
    have eval (z : Edge G → ℝ) : L z = ∑ e, z e * a e := by
      have heq : ∑ e, z e • incidence G {e} = z := by
        ext f
        simp [Finset.sum_apply,Pi.smul_apply,incidence]
      calc
        L z = L (∑ e, z e • incidence G {e}) := congrArg L heq.symm
        _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,a]
    let z : Edge G → ℝ := fun e => max (a e) 0
    obtain ⟨M,hM,hz⟩ := h z (fun _ => le_max_right _ _)
    let T := M.filter fun e => 0 < a e
    have hT : InducedMatching G T := fun e he f hf =>
      hM e (mem_filter.mp he).1 f (mem_filter.mp hf).1
    have hsmall := ht (incidence G T) (subset_convexHull ℝ S ⟨T,hT,rfl⟩)
    have hval : L (incidence G T) = ∑ e ∈ M, z e := by
      rw [eval]
      have ht' : (∑ e, incidence G T e * a e) = ∑ e ∈ T, a e := by
        simp [incidence,ite_mul]
      rw [ht']
      unfold T
      rw [sum_filter]
      refine sum_congr rfl fun e _ => ?_
      unfold z
      by_cases he : 0 < a e
      · rw [ite_eq_left he,max_eq_left he.le]
      · rw [ite_eq_right he,max_eq_right (le_of_not_gt he)]
    have hle : L x ≤ L (incidence G T) := by
      rw [eval,hval]
      change (∑ e, b⁻¹ * a e) ≤ _
      rw [← mul_sum,inv_mul_le_iff₀ hb]
      exact (sum_le_sum fun e _ => le_max_left (a e) 0).trans hz
    exact (not_lt_of_ge hle) (hsmall.trans hx)
  obtain ⟨ι,fi,w,z,hw,hsum,hz,hx'⟩ := mem_convexHull_iff_exists_fintype.mp hx
  have hz' (i : ι) : ∃ M, InducedMatching G M ∧ incidence G M = z i := hz i
  choose M hM hinc using hz'
  refine ⟨ι,fi,fun i => b * w i,M,fun i => mul_nonneg hb.le (hw i),hM,?_,?_⟩
  · rw [← mul_sum,hsum,mul_one]
  · intro e
    have he := congrFun hx' e
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,x] at he
    apply le_of_eq
    calc
      (1 : ℝ) = b * b⁻¹ := (mul_inv_cancel₀ hb.ne').symm
      _ = b * ∑ i, w i * z i e := congrArg (b * ·) he.symm
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [← hinc i]
        by_cases hi : e ∈ M i <;> simp [incidence,hi]

include hD hm in
/-- The fractional strong colouring asserted by Theorem 1.3. -/
theorem fractional (ineq : MainInequality.{u}) :
    HasFractionalStrongColouring G ((5 / 4 : ℝ) * (D : ℝ) ^ 2) :=
  matching_duality G _ (by have : 0 < D := hD; positivity)
    (fraction_of_weight G D hD hm ineq)

include hD hm in
omit [DecidableEq V] in
/-- Theorem 1.3 in the linear programming dual formulation of the paper. -/
theorem fractional_dual (ineq : MainInequality.{u}) (w : Edge G → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hM : ∀ M, InducedMatching G M → ∑ e ∈ M, w e ≤ 1) :
    ∑ e, w e ≤ (5 / 4 : ℝ) * (D : ℝ) ^ 2 := by
  classical
  obtain ⟨M,h,hgain⟩ := fraction_of_weight G D hD hm ineq w hw
  exact hgain.trans (by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (hM M h) (show 0 ≤ (5 / 4 : ℝ) * (D : ℝ) ^ 2 by positivity))

include hD hm in
omit [DecidableEq V] in
/-- The strong clique conclusion of Theorem 1.3, using its indicator. -/
theorem strong_clique (ineq : MainInequality.{u}) (C : Finset (Edge G))
    (hC : ∀ e ∈ C, ∀ f ∈ C, e ≠ f → Conflict G e f) :
    (C.card : ℝ) ≤ (5 / 4 : ℝ) * (D : ℝ) ^ 2 := by
  classical
  let w : Edge G → ℝ := fun e => if e ∈ C then 1 else 0
  have hw (e) : 0 ≤ w e := by unfold w; split <;> norm_num
  have hb (M : Finset (Edge G)) (hM : InducedMatching G M) : ∑ e ∈ M, w e ≤ 1 := by
    have hc : (M.filter fun e => e ∈ C).card ≤ 1 := by
      apply card_le_one.mpr
      intro e he f hf
      obtain ⟨heM,heC⟩ := mem_filter.mp he
      obtain ⟨hfM,hfC⟩ := mem_filter.mp hf
      exact Classical.byContradiction fun h => hM e heM f hfM (hC e heC f hfC h)
    simp only [w, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hc
  simpa [w, ← sum_filter] using fractional_dual G D hD hm ineq w hw hb
end
end EN.Paper
