/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScBalShift.Defs
import LeanPool.FPPFluctuations.Lattice.ScTight.Minimum
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime

/-! A common measurable tie rule for unrestricted and restricted two-offer minima. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory Filter Set
open scoped ENNReal

/-- Triples indexing the family, start, and end of an offer. -/
abbrev ScOfferIndex := Bool × ℤ × ℤ

/-- Real-valued scaled cost on strips of length at least two. -/
@[expose] noncomputable def ScStripFrame.twoOfferReal (b : ScStripFrame) (μ : PtNorm 1)
    (N : ℕ) (φ : Fin 2 → ℝ → ℝ) (ξ : ℝ) (z : EuclideanSpace ℝ (Fin 2))
    (v : Config 1 × ℝ) (a : ScOfferIndex) : ℝ :=
  let X := b.startHeight μ a.2.1 - z 0
  let Y := b.endHeight μ N a.2.2 - z 1
  b.reduced μ (vtx 0 a.2.1) (vtx N a.2.2)
      (stripTime 0 N v.1 (vtx 0 a.2.1) (vtx N a.2.2)).toReal +
    ((if a.1 then φ 0 (X + ξ) else φ 0 (X - ξ) + 2 * ξ * v.2) + φ 1 Y)

theorem ScStripFrame.twoOffer_eq_coe_real (b : ScStripFrame) (μ : PtNorm 1)
    (N : ℕ) (hN : 2 ≤ N) (φ : Fin 2 → ℝ → ℝ) (ξ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (v : Config 1 × ℝ) (a : ScOfferIndex) :
    b.twoOffer μ N φ ξ v.2 v.1 z a.1 a.2.1 a.2.2 =
      (b.twoOfferReal μ N φ ξ z v a : EReal) := by
  have hfin := stripTime_lt_top (by exact_mod_cast hN : (0 : ℤ) + 2 ≤ (N : ℤ)) v.1
    (sc_tight_start_inStrip N a.2.1) (sc_tight_end_inStrip N a.2.2)
  simp only [ScStripFrame.twoOffer, ScStripFrame.twoOfferReal,
    b.sc_tight_stripKernel_eq μ N v.1 _ _ hfin.ne, EReal.coe_add]

theorem ScStripFrame.measurable_twoOfferReal (b : ScStripFrame) (μ : PtNorm 1)
    (N : ℕ) (φ : Fin 2 → ℝ → ℝ) (ξ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (a : ScOfferIndex) :
    Measurable (fun v => b.twoOfferReal μ N φ ξ z v a) := by
  have hcost : Measurable (fun v : Config 1 × ℝ =>
      b.reduced μ (vtx 0 a.2.1) (vtx N a.2.2)
        (stripTime 0 N v.1 (vtx 0 a.2.1) (vtx N a.2.2)).toReal) :=
    (((measurable_stripTime 0 N _ _).comp measurable_fst).ennreal_toReal.sub_const _).div_const _
  refine hcost.add ((?_ : Measurable (fun v : Config 1 × ℝ =>
    if a.1 then φ 0 (b.startHeight μ a.2.1 - z 0 + ξ)
    else φ 0 (b.startHeight μ a.2.1 - z 0 - ξ) + 2 * ξ * v.2)).add_const _)
  split
  · exact measurable_const
  · exact measurable_const.add (measurable_const.mul measurable_snd)

private theorem sc_offer_rank_wf : WellFounded (fun a b : ScOfferIndex =>
    Encodable.encode a < Encodable.encode b) :=
  (measure (Encodable.encode : ScOfferIndex → ℕ)).wf

/-- The least encoded minimizer, with a default when the infimum is not attained. -/
noncomputable def scOfferSelect {Ω : Type*} (S : Set ℤ)
    (cost : Ω → ScOfferIndex → ℝ) (v : Ω) : ScOfferIndex := by
  classical
  let A := {a : ScOfferIndex | a.2.1 ∈ S ∧ ∀ t : ScOfferIndex, t.2.1 ∈ S → cost v a ≤ cost v t}
  exact if h : A.Nonempty then sc_offer_rank_wf.min A h else (false, 0, 0)

theorem sc_offer_select_spec {Ω : Type*} (S : Set ℤ)
    (cost : Ω → ScOfferIndex → ℝ) (v : Ω)
    (h : ∃ a : ScOfferIndex, a.2.1 ∈ S ∧ ∀ t : ScOfferIndex, t.2.1 ∈ S → cost v a ≤ cost v t) :
    (scOfferSelect S cost v).2.1 ∈ S ∧
      ∀ t : ScOfferIndex, t.2.1 ∈ S → cost v (scOfferSelect S cost v) ≤ cost v t := by
  let A := {a : ScOfferIndex | a.2.1 ∈ S ∧ ∀ t : ScOfferIndex, t.2.1 ∈ S → cost v a ≤ cost v t}
  have hA : A.Nonempty := h
  have he : scOfferSelect S cost v = sc_offer_rank_wf.min A hA := by
    unfold scOfferSelect
    exact dite_eq_left hA
  rw [he]
  exact sc_offer_rank_wf.min_mem A hA

theorem sc_offer_select_rank_le {Ω : Type*} (S : Set ℤ)
    (cost : Ω → ScOfferIndex → ℝ) (v : Ω) (a : ScOfferIndex)
    (ha : a.2.1 ∈ S ∧ ∀ t : ScOfferIndex, t.2.1 ∈ S → cost v a ≤ cost v t) :
    Encodable.encode (scOfferSelect S cost v) ≤ Encodable.encode a := by
  let A := {a : ScOfferIndex | a.2.1 ∈ S ∧ ∀ t : ScOfferIndex, t.2.1 ∈ S → cost v a ≤ cost v t}
  have h : A.Nonempty := ⟨a, ha⟩
  have he : scOfferSelect S cost v = sc_offer_rank_wf.min A h := by
    unfold scOfferSelect
    exact dite_eq_left h
  rw [he]
  exact le_of_not_gt (sc_offer_rank_wf.not_lt_min _ (show a ∈ A from ha))

theorem measurable_scOfferSelect {Ω : Type*} [MeasurableSpace Ω] (S : Set ℤ)
    (cost : Ω → ScOfferIndex → ℝ) (hc : ∀ a, Measurable (fun v => cost v a)) :
    Measurable (scOfferSelect S cost) := by
  classical
  let E (a : ScOfferIndex) : Set Ω := {v | a.2.1 ∈ S ∧
    ∀ t : ScOfferIndex, t.2.1 ∈ S → cost v a ≤ cost v t}
  have hE (a : ScOfferIndex) : MeasurableSet (E a) := by
    have he : E a = {v : Ω | a.2.1 ∈ S} ∩
        ⋂ t : ScOfferIndex, {v : Ω | t.2.1 ∈ S → cost v a ≤ cost v t} := by
      ext v
      simp only [E, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [he]
    refine measurable_const.setOf.inter (MeasurableSet.iInter fun t => ?_)
    by_cases ht : t.2.1 ∈ S
    · simpa only [ht, true_implies] using measurableSet_le (hc a) (hc t)
    · simp [ht]
  apply measurable_to_countable'
  intro a
  have hfiber : {v | scOfferSelect S cost v = a} =
      (E a ∩ ⋂ t : ScOfferIndex, {v | Encodable.encode t < Encodable.encode a → v ∉ E t}) ∪
        ({v | (false, (0 : ℤ), (0 : ℤ)) = a} ∩ (⋃ t : ScOfferIndex, E t)ᶜ) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff, Set.mem_iUnion]
    by_cases h : ∃ t, v ∈ E t
    · have hspec := sc_offer_select_spec S cost v h
      rw [or_iff_left (by simp only [h, not_true_eq_false, and_false, not_false_eq_true])]
      constructor
      · intro he
        subst a
        exact ⟨hspec, fun t ht htv => (sc_offer_select_rank_le S cost v t htv).not_gt ht⟩
      · rintro ⟨ha, hmin⟩
        apply Encodable.encode_injective
        refine le_antisymm (sc_offer_select_rank_le S cost v a ha) (le_of_not_gt fun hlt => ?_)
        exact hmin _ hlt hspec
    · have he : ¬ {a : ScOfferIndex | a.2.1 ∈ S ∧
          ∀ t : ScOfferIndex, t.2.1 ∈ S → cost v a ≤ cost v t}.Nonempty := h
      simp only [scOfferSelect, dite_eq_right he, h, not_false_eq_true, and_true]
      have hna : v ∉ E a := fun ha => h ⟨a, ha⟩
      simp only [hna, false_and, false_or]
  change MeasurableSet {v | scOfferSelect S cost v = a}
  rw [hfiber]
  refine (hE a |>.inter (MeasurableSet.iInter fun t => ?_)).union
    (measurable_const.setOf.inter (MeasurableSet.iUnion hE).compl)
  by_cases ht : Encodable.encode t < Encodable.encode a
  · simp only [ht, true_implies]
    exact (hE t).compl
  · simp [ht]

theorem sc_offer_select_eq_of_mem {Ω : Type*} {S : Set ℤ}
    (cost : Ω → ScOfferIndex → ℝ) (v : Ω)
    (h : ∃ a : ScOfferIndex, ∀ t, cost v a ≤ cost v t)
    (hm : (scOfferSelect univ cost v).2.1 ∈ S) :
    scOfferSelect S cost v = scOfferSelect univ cost v := by
  have hex : ∃ a : ScOfferIndex, a.2.1 ∈ (univ : Set ℤ) ∧
      ∀ t : ScOfferIndex, t.2.1 ∈ (univ : Set ℤ) → cost v a ≤ cost v t := by
    obtain ⟨a, ha⟩ := h
    exact ⟨a, mem_univ _, fun t _ => ha t⟩
  have hf := (sc_offer_select_spec univ cost v hex).2
  have hs : ∃ a : ScOfferIndex, a.2.1 ∈ S ∧
      ∀ t : ScOfferIndex, t.2.1 ∈ S → cost v a ≤ cost v t :=
    ⟨_, hm, fun t _ => hf t (mem_univ _)⟩
  have hspec := sc_offer_select_spec S cost v hs
  have hle := hspec.2 _ hm
  apply Encodable.encode_injective
  exact le_antisymm (sc_offer_select_rank_le S cost v _ ⟨hm, fun t _ => hf t (mem_univ _)⟩)
    (sc_offer_select_rank_le univ cost v _ ⟨mem_univ _, fun t ht => hle.trans (hf t ht)⟩)

end FPPLattice
