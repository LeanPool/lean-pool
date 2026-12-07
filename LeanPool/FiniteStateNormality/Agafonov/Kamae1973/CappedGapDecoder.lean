/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SelectedStartEntropy
public import Mathlib.Data.List.Sort

/-!
# Capped-gap decoding

A selected-start range-indicator word records every selector return before the
right endpoint of a finite window.  Sorting its true offsets therefore recovers
the successive gaps until the first return reaching that endpoint.  This is the
finite decoder in Kamae (1973), statement (4.9), pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

noncomputable section

/-- The increasing list of offsets at which a finite Boolean word is true.
This is the selected-start offset code in Kamae (1973), statement (4.9),
pp. 142–147. -/
def oneOffsets {R : ℕ} (u : Fin R → Bool) : List ℕ :=
  ((Finset.univ.filter fun r : Fin R => u r = true).sort (· ≤ ·)).map
    (fun r => r.val)

/-- The difference between two consecutive decoded true offsets.  This is the
uncapped return-time decoder in Kamae (1973), statement (4.9), pp. 142–147. -/
def decodedGapValue {R : ℕ} (u : Fin R → Bool) (r : ℕ) : ℕ :=
  (oneOffsets u).getD (r + 1) 0 - (oneOffsets u).getD r 0

/-- Decode the first `m` successive true-offset differences and cap each one at
`L`.  This is the finite-alphabet decoder in Kamae (1973), statement (4.9),
pp. 142–147. -/
def decodeCappedGapBlock (L m R : ℕ) (u : Fin R → Bool) :
    Fin m → Fin (L + 1) :=
  fun r =>
    ⟨min (decodedGapValue u r.val) L,
      Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The code is bad when it contains at most `m` true offsets.  This is the
code-measurable bad-span event in Kamae (1973), statement (4.9), pp. 142–147. -/
def spanBadCode (m R : ℕ) (u : Fin R → Bool) : Bool :=
  decide ((oneOffsets u).length ≤ m)

/-- The empirical fraction of selected starts whose next `m` gaps reach the
window endpoint.  This is the bad-span frequency in Kamae (1973), statement
(4.9), pp. 142–147. -/
noncomputable def badSpanFraction (τ : ℕ → ℕ) (N m R : ℕ) : ℝ :=
  (((Finset.range N).filter fun j => R ≤ selectorSpan τ j m).card : ℝ) /
    (N : ℝ)

/-- Return spans from a fixed selected start grow strictly with the number of
gaps.  This is the ordering fact behind the decoder in Kamae (1973), statement
(4.9), pp. 142–147. -/
private theorem selectorSpan_strictMono_from
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (j : ℕ) :
    StrictMono (selectorSpan τ j) := by
  intro a b hab
  unfold selectorSpan
  have hbase : τ j ≤ τ (j + a) :=
    hτ.monotone (by omega)
  have hstep : τ (j + a) < τ (j + b) :=
    hτ (by omega)
  omega

/-- Every finite window endpoint is eventually reached by a return span.  This
is the cofinality fact used by the decoder in Kamae (1973), statement (4.9),
pp. 142–147. -/
private theorem exists_selectorSpan_ge
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (j R : ℕ) :
    ∃ k, R ≤ selectorSpan τ j k := by
  exact
    ⟨R, nat_le_tau (selectorSpan τ j)
      (selectorSpan_strictMono_from τ hτ j) R⟩

/-- The first return index whose span reaches the right endpoint of the window.
This is the cutoff implicit in the finite decoder of Kamae (1973), statement
(4.9), pp. 142–147. -/
private def visibilityCutoff
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (j R : ℕ) : ℕ :=
  Nat.find (exists_selectorSpan_ge τ hτ j R)

/-- The visibility cutoff reaches the endpoint.  This is the defining property
of the cutoff used in Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem visibilityCutoff_spec
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (j R : ℕ) :
    R ≤ selectorSpan τ j (visibilityCutoff τ hτ j R) := by
  unfold visibilityCutoff
  exact Nat.find_spec (exists_selectorSpan_ge τ hτ j R)

/-- Any return index reaching the endpoint lies at or after the visibility
cutoff.  This is the minimality property used in Kamae (1973), statement
(4.9), pp. 142–147. -/
private theorem visibilityCutoff_le_of_span_ge
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (j R : ℕ) {k : ℕ}
    (hk : R ≤ selectorSpan τ j k) :
    visibilityCutoff τ hτ j R ≤ k := by
  unfold visibilityCutoff
  exact Nat.find_min' (exists_selectorSpan_ge τ hτ j R) hk

/-- A return is visible in the half-open word exactly when its index is below
the visibility cutoff.  This is the endpoint convention in Kamae (1973),
statement (4.9), pp. 142–147. -/
private theorem selectorSpan_lt_window_iff
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (j R k : ℕ) :
    selectorSpan τ j k < R ↔ k < visibilityCutoff τ hτ j R := by
  constructor
  · intro hspan
    by_contra hnot
    have hle : visibilityCutoff τ hτ j R ≤ k :=
      Nat.le_of_not_gt hnot
    have hgrowth :
        selectorSpan τ j (visibilityCutoff τ hτ j R) ≤
          selectorSpan τ j k :=
      (selectorSpan_strictMono_from τ hτ j).monotone hle
    have hreach := visibilityCutoff_spec τ hτ j R
    omega
  · intro hk
    by_contra hnot
    have hge : R ≤ selectorSpan τ j k :=
      Nat.le_of_not_gt hnot
    have hle := visibilityCutoff_le_of_span_ge τ hτ j R hge
    omega

/-- The visibility cutoff is at most `m` exactly when the `m`-gap span reaches
the endpoint.  This is the bad-span equivalence in Kamae (1973), statement
(4.9), pp. 142–147. -/
private theorem visibilityCutoff_le_iff_window_reached
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (j R m : ℕ) :
    visibilityCutoff τ hτ j R ≤ m ↔ R ≤ selectorSpan τ j m := by
  constructor
  · intro hm
    exact
      (visibilityCutoff_spec τ hτ j R).trans
        ((selectorSpan_strictMono_from τ hτ j).monotone hm)
  · intro hm
    exact visibilityCutoff_le_of_span_ge τ hτ j R hm

/-- A true offset in a selected-start word is exactly a visible selector span
from that start.  This is the coding identity in Kamae (1973), statement
(4.9), pp. 142–147. -/
private theorem selectedStartWord_eq_true_iff_selectorSpan
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (j R : ℕ) (r : Fin R) :
    selectedStartWord τ j R r = true ↔
      ∃ k, selectorSpan τ j k = r.val := by
  change rangeIndicator τ (τ j + r.val) = true ↔ _
  constructor
  · intro hr
    rcases
        (rangeIndicator_eq_true_iff τ (τ j + r.val)).1 hr with
      ⟨n, hn⟩
    have hjn : j ≤ n := by
      by_contra hnot
      have hnj : n < j := Nat.lt_of_not_ge hnot
      have hstrict : τ n < τ j := hτ hnj
      omega
    refine ⟨n - j, ?_⟩
    unfold selectorSpan
    have hindex : j + (n - j) = n := by omega
    rw [hindex, hn]
    omega
  · rintro ⟨k, hk⟩
    apply (rangeIndicator_eq_true_iff τ (τ j + r.val)).2
    refine ⟨j + k, ?_⟩
    unfold selectorSpan at hk
    have hbase : τ j ≤ τ (j + k) :=
      hτ.monotone (by omega)
    omega

/-- Membership in the sorted true-offset list is membership at a true
coordinate of the word.  This is the finite code support used in Kamae (1973),
statement (4.9), pp. 142–147. -/
private theorem mem_oneOffsets_iff
    {R : ℕ} (u : Fin R → Bool) (a : ℕ) :
    a ∈ oneOffsets u ↔
      ∃ r : Fin R, u r = true ∧ r.val = a := by
  simp [oneOffsets]

/-- Membership in the mapped initial range means being one of the return spans
below the cutoff.  This is the ordered support form used in Kamae (1973),
statement (4.9), pp. 142–147. -/
private theorem mem_selectorSpan_range_iff
    (τ : ℕ → ℕ) (j q a : ℕ) :
    a ∈ (List.range q).map (selectorSpan τ j) ↔
      ∃ k, k < q ∧ selectorSpan τ j k = a := by
  simp

/-- The true-offset list is strictly increasing.  This is the uniqueness side
of the decoder in Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem oneOffsets_sorted
    {R : ℕ} (u : Fin R → Bool) :
    (oneOffsets u).SortedLT := by
  unfold oneOffsets
  have hpair :
      (((Finset.univ.filter fun r : Fin R => u r = true).sort (· ≤ ·)).map
        (fun r => r.val)).Pairwise (· < ·) := by
    exact
      ((Finset.univ.filter fun r : Fin R => u r = true).sortedLT_sort).pairwise.map
        (fun r : Fin R => r.val)
        (fun _ _ h => Fin.val_strictMono h)
  exact hpair.sortedLT

/-- The list of return spans below any finite cutoff is strictly increasing.
This is the ordering side of the decoder in Kamae (1973), statement (4.9),
pp. 142–147. -/
private theorem selectorSpan_range_sorted
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (j q : ℕ) :
    ((List.range q).map (selectorSpan τ j)).SortedLT := by
  have hpair :
      ((List.range q).map (selectorSpan τ j)).Pairwise (· < ·) := by
    exact
      (List.sortedLT_range q).pairwise.map
        (selectorSpan τ j)
        (fun _ _ h => selectorSpan_strictMono_from τ hτ j h)
  exact hpair.sortedLT

/-- The sorted true offsets of a selected-start word are precisely the visible
return spans.  This is the structural decoder identity in Kamae (1973),
statement (4.9), pp. 142–147. -/
private theorem oneOffsets_selectedStartWord_eq_spanRange
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (j R : ℕ) :
    oneOffsets (selectedStartWord τ j R) =
      (List.range (visibilityCutoff τ hτ j R)).map
        (selectorSpan τ j) := by
  refine
    (oneOffsets_sorted (selectedStartWord τ j R)).eq_of_mem_iff
      (selectorSpan_range_sorted τ hτ j
        (visibilityCutoff τ hτ j R)) ?_
  intro a
  rw [mem_oneOffsets_iff (selectedStartWord τ j R) a,
    mem_selectorSpan_range_iff τ j
      (visibilityCutoff τ hτ j R) a]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rcases
        (selectedStartWord_eq_true_iff_selectorSpan τ hτ j R r).1 hr with
      ⟨k, hk⟩
    refine ⟨k, ?_, hk⟩
    apply (selectorSpan_lt_window_iff τ hτ j R k).1
    rw [hk]
    exact r.isLt
  · rintro ⟨k, hk, rfl⟩
    have hspan : selectorSpan τ j k < R :=
      (selectorSpan_lt_window_iff τ hτ j R k).2 hk
    refine ⟨⟨selectorSpan τ j k, hspan⟩, ?_, rfl⟩
    exact
      (selectedStartWord_eq_true_iff_selectorSpan τ hτ j R
        ⟨selectorSpan τ j k, hspan⟩).2 ⟨k, rfl⟩

/-- The number of true offsets in a selected-start word is its visibility
cutoff.  This is the counting form of the decoder in Kamae (1973), statement
(4.9), pp. 142–147. -/
private theorem oneOffsets_selectedStartWord_length
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (j R : ℕ) :
    (oneOffsets (selectedStartWord τ j R)).length =
      visibilityCutoff τ hτ j R := by
  rw [oneOffsets_selectedStartWord_eq_spanRange τ hτ j R]
  simp

/-- Every visible entry of the true-offset list is the corresponding return
span.  This is the indexed decoder identity in Kamae (1973), statement (4.9),
pp. 142–147. -/
private theorem oneOffsets_selectedStartWord_getD
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (j R k : ℕ)
    (hk : k < visibilityCutoff τ hτ j R) :
    (oneOffsets (selectedStartWord τ j R)).getD k 0 =
      selectorSpan τ j k := by
  rw [oneOffsets_selectedStartWord_eq_spanRange τ hτ j R]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hk]
  rfl

/-- Consecutive return spans differ by the intervening selector gap.  This is
the telescoping step of the decoder in Kamae (1973), statement (4.9),
pp. 142–147. -/
private theorem selectorSpan_succ_sub_eq_selectorGap
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (j k : ℕ) :
    selectorSpan τ j (k + 1) - selectorSpan τ j k =
      selectorGap τ (j + k) := by
  rw [selectorSpan_eq_sum_gap τ hτ j (k + 1),
    selectorSpan_eq_sum_gap τ hτ j k,
    Finset.sum_range_succ]
  omega

/-- Before the endpoint cutoff, the decoded offset difference is the exact
selector gap.  This is the good-event decoding step in Kamae (1973), statement
(4.9), pp. 142–147. -/
private theorem decodedGapValue_selectedStartWord_of_lt
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (j R k : ℕ)
    (hk : k + 1 < visibilityCutoff τ hτ j R) :
    decodedGapValue (selectedStartWord τ j R) k =
      selectorGap τ (j + k) := by
  unfold decodedGapValue
  rw [oneOffsets_selectedStartWord_getD τ hτ j R (k + 1) hk,
    oneOffsets_selectedStartWord_getD τ hτ j R k (by omega)]
  exact selectorSpan_succ_sub_eq_selectorGap τ hτ j k

/-- A selected-start code is bad exactly when its `m`-gap return span reaches
or crosses the half-open window endpoint.  This is the code-measurable bad-event
identity in Kamae (1973), statement (4.9), pp. 142–147. -/
theorem spanBadCode_selectedStartWord
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (j m R : ℕ) :
    spanBadCode m R (selectedStartWord τ j R) = true ↔
      R ≤ selectorSpan τ j m := by
  unfold spanBadCode
  rw [oneOffsets_selectedStartWord_length τ hτ j R]
  simpa using visibilityCutoff_le_iff_window_reached τ hτ j R m

/-- On the good event, the selected-start word recovers all first `m` capped
selector gaps.  This is the finite decoder conclusion in Kamae (1973),
statement (4.9), pp. 142–147. -/
theorem decodeCappedGapBlock_selectedStartWord
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (L j m R : ℕ)
    (hgood : spanBadCode m R (selectedStartWord τ j R) = false) :
    decodeCappedGapBlock L m R (selectedStartWord τ j R) =
      cappedGapBlock τ L j m := by
  have hspan : selectorSpan τ j m < R := by
    by_contra hnot
    have hbad :
        spanBadCode m R (selectedStartWord τ j R) = true :=
      (spanBadCode_selectedStartWord τ hτ j m R).2
        (Nat.le_of_not_gt hnot)
    simp [hgood] at hbad
  have hmcut : m < visibilityCutoff τ hτ j R :=
    (selectorSpan_lt_window_iff τ hτ j R m).1 hspan
  funext r
  apply Fin.ext
  change
    min (decodedGapValue (selectedStartWord τ j R) r.val) L =
      min (selectorGap τ (j + r.val)) L
  rw [decodedGapValue_selectedStartWord_of_lt τ hτ j R r.val (by omega)]

end

end Agafonov.Kamae1973
