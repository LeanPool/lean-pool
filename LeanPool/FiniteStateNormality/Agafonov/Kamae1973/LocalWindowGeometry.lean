/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CappedGapGeometry

/-!
# Local selected-window geometry

Cumulative capped gaps encode the selected offsets in a finite input window.
The prefix sums are strictly increasing when the encoded gaps are positive, and
an offset lying below the cap agrees with the corresponding exact selector
return.  This is the finite local-geometry step in the proof of Kamae (1973),
statement (4.9), pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open scoped BigOperators

/-- The offset of the `r`-th selected position from an anchored input-window
start, computed from the future capped gaps.  This is the cumulative-offset
quantity in the local-geometry step of Kamae (1973), statement (4.9),
pp. 142–147. -/
def localSelectedOffset {q : ℕ}
    (a : Fin q) (γ : Fin q → Fin (q + 1)) (r : Fin q) : ℕ :=
  a.val + ∑ s : Fin r.val, (γ ⟨s.val + 1, by omega⟩).val

/-- An input-window offset is selected when it is one of the cumulative offsets
encoded by the future capped gaps.  This is the finite selected-offset predicate
in Kamae (1973), statement (4.9), pp. 142–147. -/
def isLocalSelectedOffset {q : ℕ}
    (a : Fin q) (γ : Fin q → Fin (q + 1)) (ell : Fin q) : Prop :=
  ∃ r : Fin q, localSelectedOffset a γ r = ell.val

/-- The natural-number summand underlying a cumulative local offset. -/
private def localGapValue {q : ℕ}
    (γ : Fin q → Fin (q + 1)) (s : ℕ) : ℕ :=
  if h : s + 1 < q then (γ ⟨s + 1, h⟩).val else 0

/-- Rewrite a finite-indexed local offset as an ordinary range prefix sum. -/
private theorem localSelectedOffset_eq_prefixSum {q : ℕ}
    (a : Fin q) (γ : Fin q → Fin (q + 1)) (r : Fin q) :
    localSelectedOffset a γ r =
      a.val + ∑ s ∈ Finset.range r.val, localGapValue γ s := by
  unfold localSelectedOffset
  rw [Finset.sum_fin_eq_sum_range]
  apply congrArg (fun t : ℕ => a.val + t)
  apply Finset.sum_congr rfl
  intro s hs
  have hslt : s < r.val := Finset.mem_range.mp hs
  have hsindex : s + 1 < q := by
    have hrlt : r.val < q := r.isLt
    omega
  rw [dite_eq_left hslt]
  simp [localGapValue, hsindex]

/-- Positive summands make the ordinary prefix-sum function strictly increasing
below the finite alphabet bound. -/
private theorem localGapPrefix_strict {q : ℕ}
    (γ : Fin q → Fin (q + 1))
    (hγ : ∀ r, 0 < (γ r).val)
    {n m : ℕ} (hnm : n < m) (hmq : m < q) :
    (∑ s ∈ Finset.range n, localGapValue γ s) <
      ∑ s ∈ Finset.range m, localGapValue γ s := by
  induction m generalizing n with
  | zero =>
      omega
  | succ m ih =>
      rw [Finset.sum_range_succ]
      have hmindex : m + 1 < q := by
        omega
      have hmpositive : 0 < localGapValue γ m := by
        simpa [localGapValue, hmindex] using hγ ⟨m + 1, hmindex⟩
      by_cases hnmiddle : n = m
      · subst n
        omega
      · have hnlt : n < m := by
          omega
        have hprefix := ih (n := n) hnlt (by omega)
        omega

/-- Positive encoded gaps give distinct, strictly ordered selected offsets.
This is the uniqueness component of the local-window geometry in Kamae (1973),
statement (4.9), pp. 142–147. -/
theorem localSelectedOffset_strictMono
    {q : ℕ} (a : Fin q) (γ : Fin q → Fin (q + 1))
    (hγ : ∀ r, 0 < (γ r).val) :
    StrictMono (localSelectedOffset a γ) := by
  intro i j hij
  rw [localSelectedOffset_eq_prefixSum a γ i,
    localSelectedOffset_eq_prefixSum a γ j]
  have hijval : i.val < j.val := hij
  have hprefix := localGapPrefix_strict γ hγ hijval j.isLt
  omega

/-- A strictly increasing natural sequence advances by at least the number of
index steps. -/
private theorem strictMono_value_add_le
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (k n : ℕ) :
    τ k + n ≤ τ (k + n) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hstep : τ (k + n) + 1 ≤ τ (k + (n + 1)) := by
        exact Nat.succ_le_of_lt (hτ (by omega))
      omega

/-- For a positive selected index, the local capped-gap sum is the range sum of
caps beginning with the exact gap after that selected position. -/
private theorem localSelectedOffset_eq_cappedGapSum
    (τ : ℕ → ℕ) {q k : ℕ} (hk : 0 < k)
    (a r : Fin q) :
    localSelectedOffset a
        (fun s => cappedGap τ q (k - 1 + s.val)) r =
      a.val + ∑ s ∈ Finset.range r.val,
        (cappedGap τ q (k + s)).val := by
  unfold localSelectedOffset
  rw [Finset.sum_fin_eq_sum_range]
  apply congrArg (fun t : ℕ => a.val + t)
  apply Finset.sum_congr rfl
  intro s hs
  rw [dite_eq_left (Finset.mem_range.mp hs)]
  have hindex : k - 1 + (s + 1) = k + s := by
    omega
  change (cappedGap τ q (k - 1 + (s + 1))).val =
    (cappedGap τ q (k + s)).val
  rw [hindex]

/-- A capped gap strictly below its cap is the corresponding exact selector gap. -/
private theorem cappedGap_eq_selectorGap_of_lt_cap
    (τ : ℕ → ℕ) {q j : ℕ}
    (hlt : (cappedGap τ q j).val < q) :
    (cappedGap τ q j).val = selectorGap τ j := by
  rw [cappedGap_val] at hlt ⊢
  by_cases hle : selectorGap τ j ≤ q
  · exact min_eq_left hle
  · have hqle : q ≤ selectorGap τ j := by
      omega
    rw [min_eq_right hqle] at hlt
    omega

/-- Capping can only shorten a cumulative exact selector return. -/
private theorem localSelectedOffset_le_add_selectorSpan
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {q k : ℕ} (hk : 0 < k) (a r : Fin q) :
    localSelectedOffset a
        (fun s => cappedGap τ q (k - 1 + s.val)) r ≤
      a.val + selectorSpan τ k r.val := by
  rw [localSelectedOffset_eq_cappedGapSum τ hk a r,
    selectorSpan_eq_sum_gap τ hτ k r.val]
  have hsum :
      (∑ s ∈ Finset.range r.val, (cappedGap τ q (k + s)).val) ≤
        ∑ s ∈ Finset.range r.val, selectorGap τ (k + s) := by
    apply Finset.sum_le_sum
    intro s hs
    rw [cappedGap_val]
    exact min_le_left _ _
  omega

/-- If a cumulative capped return remains inside the length-`q` window, then no
used gap was actually capped, so the cumulative offset is the exact selector
span. -/
private theorem localSelectedOffset_eq_add_selectorSpan_of_lt
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {q k : ℕ} (hk : 0 < k) (a r : Fin q)
    (hlt : localSelectedOffset a
      (fun s => cappedGap τ q (k - 1 + s.val)) r < q) :
    localSelectedOffset a
        (fun s => cappedGap τ q (k - 1 + s.val)) r =
      a.val + selectorSpan τ k r.val := by
  rw [localSelectedOffset_eq_cappedGapSum τ hk a r] at hlt ⊢
  rw [selectorSpan_eq_sum_gap τ hτ k r.val]
  apply congrArg (fun t : ℕ => a.val + t)
  apply Finset.sum_congr rfl
  intro s hs
  have hterm :
      (cappedGap τ q (k + s)).val ≤
        ∑ t ∈ Finset.range r.val, (cappedGap τ q (k + t)).val := by
    exact Finset.single_le_sum
      (f := fun t : ℕ => (cappedGap τ q (k + t)).val)
      (fun t _ => Nat.zero_le _)
      hs
  have hcaplt : (cappedGap τ q (k + s)).val < q := by
    omega
  exact cappedGap_eq_selectorGap_of_lt_cap τ hcaplt

/-- The predecessor test identifies the first selected point of an anchored
window, and the future capped gaps determine exactly all selected offsets in
that window.  This is the local finite-geometry identity in Kamae (1973),
statement (4.9), pp. 142–147. -/
theorem cappedGaps_determine_selected_offsets
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {q : ℕ} (_hq : 0 < q)
    {k : ℕ} (hk : 0 < k) (a ell : Fin q)
    (hstart : a.val ≤ τ k)
    (hfirst : a.val < selectorGap τ (k - 1)) :
    rangeIndicator τ (τ k - a.val + ell.val) = true ↔
      isLocalSelectedOffset a
        (fun r => cappedGap τ q (k - 1 + r.val)) ell := by
  rw [rangeIndicator_eq_true_iff]
  constructor
  · rintro ⟨j, hj⟩
    have hkpred : k - 1 + 1 = k := by
      omega
    unfold selectorGap at hfirst
    rw [hkpred] at hfirst
    have hprevle : τ (k - 1) ≤ τ k :=
      hτ.monotone (by omega)
    have hprevtarget : τ (k - 1) < τ k - a.val + ell.val := by
      omega
    have hprevj : τ (k - 1) < τ j := by
      rw [hj]
      exact hprevtarget
    have hkj : k ≤ j := by
      by_contra hnot
      have hjle : j ≤ k - 1 := by
        omega
      have htaule : τ j ≤ τ (k - 1) := hτ.monotone hjle
      omega
    have hell : ell.val < q := ell.isLt
    have hjphysical : τ j < τ k + q := by
      rw [hj]
      omega
    have hphysicalbound : τ k + q ≤ τ (k + q) :=
      strictMono_value_add_le τ hτ k q
    have htaujlt : τ j < τ (k + q) :=
      lt_of_lt_of_le hjphysical hphysicalbound
    have hjlt : j < k + q := by
      by_contra hnot
      have hle : k + q ≤ j := by
        omega
      have htaule : τ (k + q) ≤ τ j := hτ.monotone hle
      omega
    have hrlt : j - k < q := by
      omega
    let r : Fin q := ⟨j - k, hrlt⟩
    have hkr : k + r.val = j := by
      dsimp [r]
      omega
    have htaukle : τ k ≤ τ j := hτ.monotone hkj
    have htargetge : τ k ≤ τ k - a.val + ell.val := by
      simpa only [hj] using htaukle
    have hoffset : a.val + selectorSpan τ k r.val = ell.val := by
      unfold selectorSpan
      rw [hkr, hj]
      omega
    have hlocalle :=
      localSelectedOffset_le_add_selectorSpan τ hτ hk a r
    have hlocallt :
        localSelectedOffset a
          (fun s => cappedGap τ q (k - 1 + s.val)) r < q := by
      calc
        localSelectedOffset a
            (fun s => cappedGap τ q (k - 1 + s.val)) r ≤
          a.val + selectorSpan τ k r.val := hlocalle
        _ = ell.val := hoffset
        _ < q := ell.isLt
    change ∃ r : Fin q,
      localSelectedOffset a
        (fun s => cappedGap τ q (k - 1 + s.val)) r = ell.val
    refine ⟨r, ?_⟩
    exact
      (localSelectedOffset_eq_add_selectorSpan_of_lt
        τ hτ hk a r hlocallt).trans hoffset
  · intro hlocal
    change (∃ r : Fin q,
      localSelectedOffset a
        (fun s => cappedGap τ q (k - 1 + s.val)) r = ell.val) at hlocal
    rcases hlocal with ⟨r, hr⟩
    refine ⟨k + r.val, ?_⟩
    have hlocallt :
        localSelectedOffset a
          (fun s => cappedGap τ q (k - 1 + s.val)) r < q := by
      calc
        localSelectedOffset a
            (fun s => cappedGap τ q (k - 1 + s.val)) r = ell.val := hr
        _ < q := ell.isLt
    have hlocaleq :=
      localSelectedOffset_eq_add_selectorSpan_of_lt
        τ hτ hk a r hlocallt
    have hoffset : a.val + selectorSpan τ k r.val = ell.val :=
      hlocaleq.symm.trans hr
    have htaukle : τ k ≤ τ (k + r.val) :=
      hτ.monotone (by omega)
    have htarget : τ k - a.val + ell.val = τ (k + r.val) := by
      unfold selectorSpan at hoffset
      omega
    exact htarget.symm

end Agafonov.Kamae1973
