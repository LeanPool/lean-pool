/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.BoundaryCostCredits
public import LeanPool.BurnsideX.ART.Semicanonical.FiniteBudget
public import LeanPool.BurnsideX.Proof.Turns.CutFamilies

/-! # Constructed boundary transport for an arbitrary selected affected family -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Construct the actual old credits and the residual charges for any
selected family of counted affected occurrences. No bound on the changed
middle or on the residual surcharge is assumed by this transport theorem. -/
theorem exists_boundary_transport_budget (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (P D u E S Q : List (Fin m × Bool))
    (hwordA : A.toWord = P ++ D ++ u ++ E ++ S)
    (hwordB : B.toWord = P ++ Q ++ S)
    (hturned : IsMaximalRankOccurrence n r A (P ++ D) u (E ++ S))
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hcounted : (78 : ℚ) * a.toWord.length ≤ u.length)
    (selected : Finset ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
        FreeGroup (Fin m)))
    (hselected : selected ⊆
      (finite_maximal_rank_occurrences_at_least n r (by omega) hr B 78
          (by norm_num)).toFinset.filter
        (fun p => P.length ≤ p.1.1.length + p.1.2.1.length ∧ p.1.1.length ≤ P.length + Q.length)) :
    let weight := fun p : (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m) => (p.1.2.1.length : ℚ) / p.2.toWord.length;
    let old := (finite_maximal_rank_occurrences_at_least n r (by omega) hr A 78
        (by norm_num)).toFinset.filter
      (fun p => P.length ≤ p.1.1.length + p.1.2.1.length ∧
        p.1.1.length ≤ P.length + (D ++ u ++ E).length);
    let leftMeasure := fun p : (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m) => ((P.length - p.1.1.length : ℕ) : ℚ) / p.2.toWord.length;
    let middleMeasure := fun p : (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m) => ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
        max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length;
    let rightMeasure := fun p : (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m) => ((p.1.1.length + p.1.2.1.length - (P.length + Q.length) : ℕ) : ℚ) /
          p.2.toWord.length;
    ∃ cx cz : ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) × FreeGroup
        (Fin m)) → ℚ,
      (∀ p ∈ selected, cx p < 78 ∧ cz p < 78 ∧ cx p ≤ leftMeasure p ∧ cz p ≤ rightMeasure p) ∧
      selected.sum weight + (u.length : ℚ) / a.toWord.length ≤ old.sum weight +
        selected.sum (fun p => cx p + middleMeasure p + cz p) := by
  classical
  intro resultWeight resultOld resultLeft resultMiddle resultRight
  let Occ := (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) × FreeGroup (Fin m)
  let family (C : FreeGroup (Fin m)) :=
    (finite_maximal_rank_occurrences_at_least n r (by omega) hr C 78 (by norm_num)).toFinset
  let T := D ++ u ++ E
  let affected (C : FreeGroup (Fin m)) (V : List (Fin m × Bool)) := (family C).filter
    (fun p => P.length ≤ p.1.1.length + p.1.2.1.length ∧ p.1.1.length ≤ P.length + V.length)
  let old := affected A T
  let fresh := selected
  let weight (p : Occ) : ℚ := (p.1.2.1.length : ℚ) / p.2.toWord.length
  let turned : Occ := ((P ++ D, u, E ++ S), a)
  let useLeft (p : Occ) := p.1.1.length + 78 * p.2.toWord.length ≤ P.length
  let useRight (p : Occ) := P.length + Q.length + 78 * p.2.toWord.length ≤
    p.1.1.length + p.1.2.1.length
  let leftMeasure (p : Occ) : ℚ := ((P.length - p.1.1.length : ℕ) : ℚ) / p.2.toWord.length
  let rightMeasure (p : Occ) : ℚ :=
    ((p.1.1.length + p.1.2.1.length - (P.length + Q.length) : ℕ) : ℚ) / p.2.toWord.length
  let middleMeasure (p : Occ) : ℚ :=
    ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
      max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length
  have hwA : A.toWord = P ++ T ++ S := by simpa only [T, List.append_assoc] using hwordA
  have data (C : FreeGroup (Fin m)) (p : Occ) (hp : p ∈ family C) :=
    (finite_maximal_rank_occurrences_at_least n r (by omega) hr C 78
        (by norm_num)).mem_toFinset.mp hp
  have newData (p : Occ) (hp : p ∈ fresh) := data B p (Finset.mem_filter.mp (hselected hp)).1
  have newPos (p : Occ) (hp : p ∈ fresh) := (Finset.mem_filter.mp (hselected hp)).2
  have periodPos (p : Occ) (hp : p ∈ fresh) : 0 < p.2.toWord.length :=
    List.length_pos_iff.mpr (fun h =>
      (root_properties_of_pow_mem_relators n r (by omega) hr p.2 (newData p hp).2.1).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp h))
  have hturnedOld : turned ∈ old := by
    apply Finset.mem_filter.mpr
    refine ⟨(finite_maximal_rank_occurrences_at_least n r (by omega) hr A 78
      (by norm_num)).mem_toFinset.mpr ⟨hturned, ha, K, hu, hcounted⟩, ?_⟩
    dsimp only [turned, T]
    simp only [List.length_append]
    omega
  have leftExists (p : Occ) (hp : p ∈ fresh) (hl : useLeft p) :
      ∃ q : Occ, q ∈ old ∧ q ≠ turned ∧ leftMeasure p ≤ weight q ∧ q.1.1.length < P.length := by
    obtain ⟨hmax, hb, J, hperiod, _⟩ := newData p hp
    exact exists_prefix_cost_credit m n hm hn hbound r hr hprev A B P T Q S hwA hwordB
      turned p (by dsimp only [turned]; simp only [List.length_append]; omega)
      hmax hb J hperiod (newPos p hp).1 hl
  have rightExists (p : Occ) (hp : p ∈ fresh) (hright : useRight p) :
      ∃ q : Occ, q ∈ old ∧ q ≠ turned ∧ rightMeasure p ≤ weight q ∧
        P.length + T.length < q.1.1.length + q.1.2.1.length := by
    obtain ⟨hmax, hb, J, hperiod, _⟩ := newData p hp
    exact exists_suffix_cost_credit m n hm hn hbound r hr hprev A B P T Q S hwA hwordB
      turned p (by dsimp only [turned, T]; simp only [List.length_append]; omega)
      hmax hb J hperiod (newPos p hp).2 hright
  have pickLeft (p : Occ) : ∃ q : Occ, p ∈ fresh ∧ useLeft p →
      q ∈ old ∧ q ≠ turned ∧ leftMeasure p ≤ weight q ∧ q.1.1.length < P.length := by
    by_cases h : p ∈ fresh ∧ useLeft p
    · obtain ⟨q, hq⟩ := leftExists p h.1 h.2
      exact ⟨q, fun _ => hq⟩
    · exact ⟨turned, fun hp => False.elim (h hp)⟩
  have pickRight (p : Occ) : ∃ q : Occ, p ∈ fresh ∧ useRight p →
      q ∈ old ∧ q ≠ turned ∧ rightMeasure p ≤ weight q ∧
        P.length + T.length < q.1.1.length + q.1.2.1.length := by
    by_cases h : p ∈ fresh ∧ useRight p
    · obtain ⟨q, hq⟩ := rightExists p h.1 h.2
      exact ⟨q, fun _ => hq⟩
    · exact ⟨turned, fun hp => False.elim (h hp)⟩
  let left (p : Occ) := Classical.choose (pickLeft p)
  let right (p : Occ) := Classical.choose (pickRight p)
  have leftSpec (p : Occ) (hp : p ∈ fresh) (hl : useLeft p) :=
    Classical.choose_spec (pickLeft p) ⟨hp, hl⟩
  have rightSpec (p : Occ) (hp : p ∈ fresh) (hright : useRight p) :=
    Classical.choose_spec (pickRight p) ⟨hp, hright⟩
  let cx (p : Occ) : ℚ := if useLeft p then 0 else leftMeasure p
  let cz (p : Occ) : ℚ := if useRight p then 0 else rightMeasure p
  let surcharge (p : Occ) := cx p + middleMeasure p + cz p
  have hcharges : ∀ p ∈ fresh, cx p < 78 ∧ cz p < 78 ∧
      cx p ≤ leftMeasure p ∧ cz p ≤ rightMeasure p := by
    intro p hp
    have hden : (0 : ℚ) < p.2.toWord.length := Nat.cast_pos.mpr (periodPos p hp)
    have hl0 : 0 ≤ leftMeasure p := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hr0 : 0 ≤ rightMeasure p := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hl : cx p < 78 ∧ cx p ≤ leftMeasure p := by
      by_cases h : useLeft p
      · simpa only [cx, ite_eq_left h] using And.intro (by norm_num : (0 : ℚ) < 78) hl0
      · have hshort : P.length - p.1.1.length < 78 * p.2.toWord.length := by
          dsimp only [useLeft] at h
          have hpos := periodPos p hp
          omega
        have hlt : leftMeasure p < 78 := by
          apply (div_lt_iff₀ hden).mpr
          exact_mod_cast hshort
        simpa only [cx, ite_eq_right h] using And.intro hlt (le_refl (leftMeasure p))
    have hr' : cz p < 78 ∧ cz p ≤ rightMeasure p := by
      by_cases h : useRight p
      · simpa only [cz, ite_eq_left h] using And.intro (by norm_num : (0 : ℚ) < 78) hr0
      · have hshort : p.1.1.length + p.1.2.1.length - (P.length + Q.length) <
            78 * p.2.toWord.length := by
          dsimp only [useRight] at h
          have hpos := periodPos p hp
          omega
        have hlt : rightMeasure p < 78 := by
          apply (div_lt_iff₀ hden).mpr
          exact_mod_cast hshort
        simpa only [cz, ite_eq_right h] using And.intro hlt (le_refl (rightMeasure p))
    exact ⟨hl.1, hr'.1, hl.2, hr'.2⟩
  have hbudget : fresh.sum weight + weight turned ≤ old.sum weight + fresh.sum surcharge := by
    apply cost_budget_of_two_partial_credit_maps old fresh turned hturnedOld left right
      useLeft useRight weight weight surcharge
    · intro p _
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · intro p hp hl
      exact ⟨(leftSpec p hp hl).1, (leftSpec p hp hl).2.1⟩
    · intro p hp hright
      exact ⟨(rightSpec p hp hright).1, (rightSpec p hp hright).2.1⟩
    · intro p hp q hq hlp hlq _
      obtain ⟨hm₁, hb, J, hu', _⟩ := newData p hp
      obtain ⟨hm₂, hc, N, hv, _⟩ := newData q hq
      exact (long_prefix_cut_family_subsingleton m n hm hn hbound r hprev B P.length)
        ⟨hm₁, hb, J, hu', by dsimp only [useLeft] at hlp; omega, (newPos p hp).1⟩
        ⟨hm₂, hc, N, hv, by dsimp only [useLeft] at hlq; omega, (newPos q hq).1⟩
    · intro p hp q hq hrp hrq _
      obtain ⟨hm₁, hb, J, hu', _⟩ := newData p hp
      obtain ⟨hm₂, hc, N, hv, _⟩ := newData q hq
      exact (long_suffix_cut_family_subsingleton m n hm hn hbound r hprev B (P.length + Q.length))
        ⟨hm₁, hb, J, hu', by dsimp only [useRight] at hrp; omega, (newPos p hp).2⟩
        ⟨hm₂, hc, N, hv, by dsimp only [useRight] at hrq; omega, (newPos q hq).2⟩
    · intro p hp q hq hlp hrq heq
      have hlstart := (leftSpec p hp hlp).2.2.2
      have hrend := (rightSpec q hq hrq).2.2.2
      change (left p).1.1.length < P.length at hlstart
      change P.length + T.length < (right q).1.1.length + (right q).1.2.1.length at hrend
      rw [← heq] at hrend
      have hmax := (data A (left p) (Finset.mem_filter.mp (leftSpec p hp hlp).1).1).1
      obtain ⟨hL, _, _⟩ := hmax.eq_of_interval_containment A
        (left p).1.1 (left p).1.2.1 (left p).1.2.2 (P ++ D) u (E ++ S) hturned
        (by simp only [List.length_append]; omega)
        (by dsimp only [T] at hrend; simp only [List.length_append] at hrend ⊢; omega)
      have hlen := congrArg List.length hL
      rw [List.length_append] at hlen
      omega
    · intro p hp
      have hl : leftMeasure p ≤ (if useLeft p then weight (left p) else 0) + cx p := by
        by_cases h : useLeft p
        · simpa only [cx, ite_eq_left h, add_zero] using (leftSpec p hp h).2.2.1
        · simp only [cx, ite_eq_right h, zero_add, le_refl]
      have hr' : rightMeasure p ≤ (if useRight p then weight (right p) else 0) + cz p := by
        by_cases h : useRight p
        · simpa only [cz, ite_eq_left h, add_zero] using (rightSpec p hp h).2.2.1
        · simp only [cz, ite_eq_right h, zero_add, le_refl]
      have hlength : p.1.2.1.length = (P.length - p.1.1.length) +
          (min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
            max p.1.1.length P.length) +
          (p.1.1.length + p.1.2.1.length - (P.length + Q.length)) := by
        have hpos := newPos p hp
        omega
      have hw : weight p = leftMeasure p + middleMeasure p + rightMeasure p := by
        dsimp only [weight, leftMeasure, middleMeasure, rightMeasure]
        rw [← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add, ← hlength]
      rw [hw]
      calc
        _ ≤ ((if useLeft p then weight (left p) else 0) + cx p) + middleMeasure p +
            ((if useRight p then weight (right p) else 0) + cz p) :=
          add_le_add (add_le_add hl le_rfl) hr'
        _ = _ := by dsimp only [surcharge]; ring
  exact ⟨cx, cz, hcharges, hbudget⟩

end BurnsideX.Proof
