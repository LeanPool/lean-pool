/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LongRoadWalkAgreeAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferBlockWalkExcessAuxBasic

/-!
# Helpers for `offerBlockWalk_excess`: the pathwise cost identity of the alternative walk

Source: Part V, Section 9.3.

* `longShift_int`: the index shift `longShift` of `G` at an end is an integer (it is the difference
of the first cuts of two
  `WindowAgree` walks, `LongRoadWalkAgreeAux`), so `⌊longShift⌋ = longShift` in `offerBlockWalk`.
* `pairEnds_sub`: the two ends of a cut pair are `12 L` apart, so the alternative has at least one
column.
* `offerPrice_eq_excess`: given the minimizing crossings of all columns of the alternative
completion (with `link` equal to
  their cost; `crossingMinimizer_spec`) and the integrality of both shifts, `offerPrice` is the
  `walkExcess` of
  `offerBlockWalk` plus the two primary endpoint gauges. The proof unfolds the walk, extracts its
  pieces, adds the excesses
  (`concatList_excess`, `ColumnWalkExcessAux.segment_excess`) and telescopes the wall gauges
  (`telescope`).
-/

@[expose] public section

open MeasureTheory
open AhlbergHoffman.Strict.R415.P1
open AhlbergHoffman.Strict.Improvement.CopyWindowLocal

namespace AhlbergHoffman.Strict.Improvement.OfferBlockWalkExcessAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The index shift of `G` between the alternative and the primary completion at an end is an
integer (`longRoad_offer_agree`,
`longRoad_offer_agree`: the shift is the difference of the first cuts at level `e - 1`,
  which two `WindowAgree` walks differ by an integer). -/
theorem longShift_int (π : RoadPair P g n) (L : ℕ) (hL : 17 ≤ L)
    (hK : latticeConstant g ≤ n) (m : ℤ) (c : Fin 4)
    (x : World π.U BlockLabel) {e : ℤ} (he : e = (pairEnds L m c).1 ∨ e = (pairEnds L m c).2)
    (hKs : 4 * latticeConstant g ≤ (g.s : ℝ) * n) :
    ∃ κ : ℤ, longShift π L (.offer m c) e x = κ := by
  have hAB : (e : ℝ) - 2 < (e : ℝ) + 2 := by linarith
  obtain ⟨hu, hω⟩ := LongRoadWalkAgreeAux.long_inputs_agree π L hL hKs m c x he
  have hrec := LongRoadWalkAgreeAux.copyWalk_record_eq_of_agree hK π (longRoad g n) hAB.le
    (completionWorld π L .primary x) (completionWorld π L (.offer m c) x) hu hω
  obtain ⟨κ, hκ⟩ := windowAgree_of_record_eq (ω := 0) (ω' := 0) hAB hrec (fun _ _ => rfl)
  refine ⟨κ, ?_⟩
  have h := hκ.cutParameter_eq (t := (e : ℝ) - 1) ⟨by linarith, by linarith⟩
  unfold longShift copyCut
  rw [h]; ring

/-- The two ends of a cut pair are at least `12 L` apart. -/
theorem pairEnds_sub (L : ℕ) (m : ℤ) (c : Fin 4) :
    12 * (L : ℤ) ≤ (pairEnds L m c).2 - (pairEnds L m c).1 := by
  have h₁ : (c.val / 2 : ℕ) ≤ 1 := by have := c.isLt; omega
  have h₃ : ((c.val / 2 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast h₁
  have h₂ : (0 : ℤ) ≤ ((c.val % 2 : ℕ) : ℤ) := by positivity
  have h₄ : (0 : ℤ) ≤ L := by positivity
  unfold pairEnds blockLength blockShift
  push_cast
  have h₅ : (L : ℤ) * ((c.val / 2 : ℕ) : ℤ) ≤ L * 1 := mul_le_mul_of_nonneg_left h₃ h₄
  have h₆ : 0 ≤ (L : ℤ) * ((c.val % 2 : ℕ) : ℤ) := mul_nonneg h₄ h₂
  push_cast at h₅ h₆ ⊢
  nlinarith


/-- The cost identity of the alternative walk (Part V, Section 9.3), pathwise: given the minimizing
crossings of all columns of
the alternative completion (with `link` equal to their cost) and the integrality of the two shifts,
  the price `offerPrice` is the
corrected cost of `offerBlockWalk`. -/
theorem offerPrice_eq_excess (π : RoadPair P g n) (L : ℕ) (hL : 1 ≤ L) (φ : ℝ) (m : ℤ) (c : Fin 4)
    (x : World π.U BlockLabel)
    (hs₁ : ∃ κ : ℤ, longShift π L (.offer m c) (pairEnds L m c).1 x = κ)
    (hs₂ : ∃ κ : ℤ, longShift π L (.offer m c) (pairEnds L m c).2 x = κ)
    (hT : ∀ j : ℤ, ∃ tj : CrossingTriple π φ j (completionWorld π L (.offer m c) x),
      crossingMinimizer π φ j (offerRowIndex (pairEnds L m c).1 j) (completionWorld π L (.offer m c)
      x) = some tj ∧
        link π φ j (offerRowIndex (pairEnds L m c).1 j) (completionWorld π L (.offer m c) x) =
          (linkCost π φ j (offerRowIndex (pairEnds L m c).1 j) (completionWorld π L (.offer m c) x)
            tj.1 tj.2.1 tj.2.2 : EReal))
    (w : AnyWalk) (gt wt gu wu : ℤ)
    (hw : offerBlockWalk π L φ m c x = some w)
    (hpt : primaryNode π L φ (pairEnds L m c).1 x = some (gt, wt))
    (hpu : primaryNode π L φ (pairEnds L m c).2 x = some (gu, wu)) :
    offerPrice π L φ m c x =
      ((AnyWalk.excess f.h n (completionWorld π L (.offer m c) x).1 w +
        gaugeAt π (wall g n φ (pairEnds L m c).1) (completionWorld π L .primary x) (wt : ℝ) -
        gaugeAt π (wall g n φ (pairEnds L m c).2) (completionWorld π L .primary x) (wu : ℝ) : ℝ) :
        EReal) := by
  have hlen := pairEnds_sub L m c
  choose T hTmin hTlink using hT
  obtain ⟨κt, hκt⟩ := hs₁
  obtain ⟨κu, hκu⟩ := hs₂
  rcases hl : offerNode π L φ m c ((pairEnds L m c).1 + 1) x with _ | ⟨gl, wl⟩
  · simp [offerBlockWalk, hpt, hpu, hl] at hw
  rcases hk : offerNode π L φ m c ((pairEnds L m c).2 - 1) x with _ | ⟨gk, wk⟩
  · simp [offerBlockWalk, hpt, hpu, hl, hk] at hw
  simp only [offerBlockWalk, hpt, hpu, hl, hk, hκt, hκu, Int.floor_intCast] at hw
  simp only [hTmin, Option.bind_some, Option.map_some] at hw
  simp only [offerPrice, hpt, hpu, hl, hk, hκt, hκu]
  generalize ht : (pairEnds L m c).1 = t at *
  generalize hu : (pairEnds L m c).2 = u at *
  obtain ⟨M, hM⟩ : ∃ M : ℕ, u = t + 1 + (M + 1) + 1 := ⟨(u - t - 3).toNat, by omega⟩
  subst hM
  have hN : (t + 1 + ((M : ℤ) + 1) + 1 - 1 - (t + 1)).toNat = M + 1 := by omega
  obtain ⟨g₁, hg₁, hw⟩ := Option.bind_eq_some_iff.mp hw
  obtain ⟨g₂, hg₂, hw⟩ := Option.bind_eq_some_iff.mp hw
  obtain ⟨mids, hmids, hw⟩ := Option.bind_eq_some_iff.mp hw
  rw [hN] at hmids
  obtain ⟨v, hv, rfl⟩ := mapM_some _ _ _ hmids
  obtain ⟨wlast, hwlast, hw⟩ := Option.bind_eq_some_iff.mp hw
  have hvi : ∀ i : ℕ, i < M + 1 → ∃ seg : AnyWalk,
      occSegment (copyWalk π (wall g n φ (t + 1 + i)) (completionWorld π L (.offer m c) x))
        (if i = 0 then wl else (T (t + 1 + i - 1)).2.1) (T (t + 1 + i)).1 = some seg ∧
      v i = [seg, (⟨_, _, (T (t + 1 + i)).2.2⟩ : AnyWalk)] := by
    intro i hi
    have h := hv (i : ℤ) (by simpa using hi)
    obtain ⟨ent, hent, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨seg, hseg, h⟩ := Option.bind_eq_some_iff.mp h
    have hent' : ent = if i = 0 then wl else (T (t + 1 + i - 1)).2.1 := by
      by_cases h0 : i = 0
      · simp only [h0, Nat.cast_zero, ite_true] at hent ⊢
        exact (Option.some.inj hent).symm
      · have h0' : ¬ ((i : ℤ) = 0) := by exact_mod_cast h0
        simp only [h0, h0', ite_false] at hent ⊢
        exact (Option.some.inj hent).symm
    refine ⟨seg, hent' ▸ hseg, ?_⟩
    exact (Option.some.inj h).symm
  have e1 : t + 1 + ((M : ℤ) + 1) + 1 - 1 = t + 1 + ((M : ℤ) + 1) := by ring
  have e2 : t + 1 + ((M : ℤ) + 1) + 1 - 1 - 1 = t + 1 + (M : ℤ) := by ring
  rw [e2] at hwlast
  rw [e1] at hwlast hk
  rw [e1]
  have hexc := concatList_excess (n := n) f.h (completionWorld π L (.offer m c) x).1 _ w hw
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
  List.sum_nil,
    sum_flatten_cast] at hexc
  -- the excesses of the pieces
  have hE₁ : AnyWalk.excess f.h n (completionWorld π L (.offer m c) x).1 g₁ =
      forwardExcess f.h n (completionWorld π L (.offer m c) x).1
        (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x)) ((gt : ℝ) + κt) (gl : ℝ) :=
        by
    rw [ColumnWalkExcessAux.segment_excess f.h _ _ hg₁]
    have hle := le_of_occSegment_eq_some hg₁
    push_cast
    exact AccountingAux.RouteProof.signedExcess_of_le f.h n _ _ (by exact_mod_cast hle)
  have hE₂ : AnyWalk.excess f.h n (completionWorld π L (.offer m c) x).1 g₂ =
      forwardExcess f.h n (completionWorld π L (.offer m c) x).1
        (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x)) (gk : ℝ) ((gu : ℝ) + κu) :=
        by
    rw [ColumnWalkExcessAux.segment_excess f.h _ _ hg₂]
    have hle := le_of_occSegment_eq_some hg₂
    push_cast
    exact AccountingAux.RouteProof.signedExcess_of_le f.h n _ _ (by exact_mod_cast hle)
  have hElast : AnyWalk.excess f.h n (completionWorld π L (.offer m c) x).1 wlast =
      signedExcess f.h n (completionWorld π L (.offer m c) x).1
        (copyWalk π (wall g n φ (t + 1 + ((M : ℤ) + 1))) (completionWorld π L (.offer m c) x))
        (((T (t + 1 + (M : ℤ))).2.1 : ℤ) : ℝ) (wk : ℝ) :=
    ColumnWalkExcessAux.segment_excess f.h _ _ hwlast
  have hEmid : ∑ i ∈ Finset.range (M + 1),
        (List.map (AnyWalk.excess f.h n (completionWorld π L (.offer m c) x).1) (v i)).sum =
      ∑ i ∈ Finset.range (M + 1),
        (signedExcess f.h n (completionWorld π L (.offer m c) x).1
          (copyWalk π (wall g n φ (t + 1 + i)) (completionWorld π L (.offer m c) x))
          (if i = 0 then (wl : ℝ) else (((T (t + 1 + i - 1)).2.1 : ℤ) : ℝ)) (((T (t + 1 + i)).1 : ℤ)
          : ℝ) +
          walkExcess f.h n (completionWorld π L (.offer m c) x).1 (T (t + 1 + i)).2.2) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨seg, hseg, hvv⟩ := hvi i (Finset.mem_range.mp hi)
    rw [hvv]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ColumnWalkExcessAux.segment_excess f.h _ _ hseg]
    congr 2
    split_ifs <;> simp
  have key := telescope
    (fun j a b => signedExcess f.h n (completionWorld π L (.offer m c) x).1
      (copyWalk π (wall g n φ j) (completionWorld π L (.offer m c) x)) a b)
    (fun j => gaugeAt π (wall g n φ j) (completionWorld π L (.offer m c) x))
    (fun j a b c' => AccountingAux.RouteProof.signedExcess_add f.h n _ _ a b c')
    (fun j => (((T j).1 : ℤ) : ℝ)) (fun j => (((T j).2.1 : ℤ) : ℝ))
    (fun j => wallCenter π φ j (offerRowIndex t j) (completionWorld π L (.offer m c) x))
    (fun j => wallCenter π φ j (offerRowIndex t (j - 1)) (completionWorld π L (.offer m c) x))
    (fun j => walkExcess f.h n (completionWorld π L (.offer m c) x).1 (T j).2.2)
    (fun j => linkCost π φ j (offerRowIndex t j) (completionWorld π L (.offer m c) x)
      (T j).1 (T j).2.1 (T j).2.2)
    (fun j => by
      simp only [add_sub_cancel_right]
      rfl)
    (wl : ℝ) (t + 1) M (wk : ℝ)
  have hl : ∑ j ∈ Finset.Ico (t + 1) (t + 1 + ((M : ℤ) + 1)),
      link π φ j (offerRowIndex t j) (completionWorld π L (.offer m c) x) =
      ((∑ i ∈ Finset.range (M + 1), linkCost π φ (t + 1 + i) (offerRowIndex t (t + 1 + i))
        (completionWorld π L (.offer m c) x) (T (t + 1 + i)).1 (T (t + 1 + i)).2.1 (T (t + 1 +
        i)).2.2 : ℝ) :
        EReal) := by
    rw [sum_Ico_int, coe_sum, show (t + 1 + ((M : ℤ) + 1) - (t + 1)).toNat = M + 1 by omega]
    exact Finset.sum_congr rfl fun i _ => hTlink _
  have hsum2 (F : ℤ → ℝ) : ∑ j ∈ Finset.Ico (t + 1 + 1) (t + 1 + ((M : ℤ) + 1)), F j =
      ∑ i ∈ Finset.range M, F (t + 1 + ((i : ℤ) + 1)) := by
    rw [sum_Ico_int, show (t + 1 + ((M : ℤ) + 1) - (t + 1 + 1)).toNat = M by omega]
    exact Finset.sum_congr rfl fun i _ => by rw [show t + 1 + 1 + (i : ℤ) = t + 1 + ((i : ℤ) + 1) by
    ring]
  rw [hl, ← EReal.coe_add, ← EReal.coe_add]
  apply congrArg (fun r : ℝ => (r : EReal))
  rw [hsum2, hexc, hE₁, hE₂, hElast, hEmid]
  simp only [correctedCost]
  linarith [key]

end AhlbergHoffman.Strict.Improvement.OfferBlockWalkExcessAux
