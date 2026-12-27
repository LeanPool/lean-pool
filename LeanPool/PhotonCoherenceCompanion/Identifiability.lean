/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PhotonCoherenceCompanion.Interpolation

/-!
# Identifiability and falsification

Scalar summaries do not identify a finite packet.  Permuting
modes preserves mass, purity, linear coherence, and squared
coherence while moving the occupied mode; flipping a sign
preserves squared coherence while reversing linear
coherence; and a truncated packet can meet a budget that the
full packet breaks.  Any claimed coherence floor must
therefore say which summary it constrains, and a floor
stated for the wrong summary is not evidence about the
packet.

The same bounds read backwards are falsification tests.  A
purity above one refutes mass-one nonnegative weights; a
purity above a cap at mass one forces some weight above the
cap; a linear sum too large for the mode count and budget
refutes the budget.  These are the exact finite checks a
reviewer can run against a claimed floor, offered as a
companion to Fierthraix's proposal in LeanPool issue #1550.
No physical packet is identified or measured here.
-/

namespace LeanPool.PhotonCoherenceCompanion

public section

/-! ## Explicit packets

Two-mode packets with exact rational values.  Every number
below is also checked by the accompanying exact-fraction
gate, independently of Lean. -/

/-- Unit weight concentrated on mode `k`. -/
@[expose] def spikePacket (k i : Nat) : Rat :=
  if i = k then 1 else 0

/-- Mass one spread evenly over the first two modes. -/
@[expose] def spreadTwoPacket (i : Nat) : Rat :=
  if i < 2 then 1 / 2 else 0

theorem spikePacket_self (k : Nat) : spikePacket k k = 1 := by
  simp [spikePacket]

theorem spikePacket_of_ne {k i : Nat} (h : i ≠ k) :
    spikePacket k i = 0 := by
  simp [spikePacket, h]

theorem mass_spike_zero_two : mass (spikePacket 0) 2 = 1 := by
  simp [mass, sumTo, spikePacket]; grind

theorem purity_spike_zero_two :
    purity (spikePacket 0) 2 = 1 := by
  simp [purity, sumTo, spikePacket]; grind

theorem mass_spike_one_two : mass (spikePacket 1) 2 = 1 := by
  simp [mass, sumTo, spikePacket]; grind

theorem purity_spike_one_two :
    purity (spikePacket 1) 2 = 1 := by
  simp [purity, sumTo, spikePacket]; grind

theorem coherenceSq_spike_zero_two :
    coherenceSq (spikePacket 0) 2 = 1 := by
  simp [coherenceSq, sumTo, spikePacket]; grind

theorem coherenceSq_spike_one_two :
    coherenceSq (spikePacket 1) 2 = 1 := by
  simp [coherenceSq, sumTo, spikePacket]; grind

theorem coherenceSum_spike_zero_two :
    coherenceSum (spikePacket 0) 2 = 1 := by
  simp [coherenceSum, sumTo, spikePacket]; grind

theorem coherenceSum_spike_one_two :
    coherenceSum (spikePacket 1) 2 = 1 := by
  simp [coherenceSum, sumTo, spikePacket]; grind

theorem mass_spread_two : mass spreadTwoPacket 2 = 1 := by
  simp [mass, sumTo, spreadTwoPacket]
  grind

theorem purity_spread_two :
    purity spreadTwoPacket 2 = 1 / 2 := by
  simp [purity, sumTo, spreadTwoPacket]
  grind

theorem coherenceSq_spread_two :
    coherenceSq spreadTwoPacket 2 = 1 / 2 := by
  simp [coherenceSq, sumTo, spreadTwoPacket]
  grind

theorem coherenceSum_spread_two :
    coherenceSum spreadTwoPacket 2 = 1 := by
  simp [coherenceSum, sumTo, spreadTwoPacket]
  grind

theorem spread_two_floor_equality :
    coherenceSum spreadTwoPacket 2
        * coherenceSum spreadTwoPacket 2
      = (2 : Rat) * coherenceSq spreadTwoPacket 2 := by
  rw [coherenceSum_spread_two, coherenceSq_spread_two]
  grind

theorem spread_two_purity_floor_equality :
    (2 : Rat) * purity spreadTwoPacket 2 = 1 := by
  rw [purity_spread_two]
  grind

theorem spike_purity_gt_spread_purity :
    purity spreadTwoPacket 2 < purity (spikePacket 0) 2 := by
  rw [purity_spread_two, purity_spike_zero_two]
  grind

theorem neg_spike_coherenceSq :
    coherenceSq (fun i => -spikePacket 0 i) 2 = 1 := by
  rw [coherenceSq_neg, coherenceSq_spike_zero_two]

theorem neg_spike_coherenceSum :
    coherenceSum (fun i => -spikePacket 0 i) 2 = -1 := by
  rw [coherenceSum_neg, coherenceSum_spike_zero_two]

/-- Main result: the scalar summaries do not identify the
packet.  Two mass-one packets share mass, purity, linear
coherence, and squared coherence while occupying different
modes; and two packets share squared coherence while their
linear coherence sums differ in sign.  A floor on any one
summary therefore cannot, by itself, pin down the packet. -/
theorem identifiability_counterexample :
    (∃ a b : Nat -> Rat,
      mass a 2 = mass b 2 ∧ purity a 2 = purity b 2
        ∧ coherenceSum a 2 = coherenceSum b 2
        ∧ coherenceSq a 2 = coherenceSq b 2
        ∧ a 0 ≠ b 0)
    ∧ (∃ c d : Nat -> Rat,
      coherenceSq c 2 = coherenceSq d 2
        ∧ coherenceSum c 2 ≠ coherenceSum d 2) := by
  constructor
  · refine ⟨spikePacket 0, spikePacket 1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [mass_spike_zero_two, mass_spike_one_two]
    · rw [purity_spike_zero_two, purity_spike_one_two]
    · rw [coherenceSum_spike_zero_two,
        coherenceSum_spike_one_two]
    · rw [coherenceSq_spike_zero_two,
        coherenceSq_spike_one_two]
    · simp [spikePacket]
  · refine ⟨spikePacket 0, fun i => -spikePacket 0 i,
      ?_, ?_⟩
    · rw [coherenceSq_spike_zero_two, neg_spike_coherenceSq]
    · rw [coherenceSum_spike_zero_two,
        neg_spike_coherenceSum]
      grind

theorem same_mass_different_purity :
    mass (spikePacket 0) 2 = mass spreadTwoPacket 2
      ∧ purity (spikePacket 0) 2 ≠ purity spreadTwoPacket 2 := by
  rw [mass_spike_zero_two, mass_spread_two,
    purity_spike_zero_two, purity_spread_two]
  constructor
  · rfl
  · grind

theorem same_linear_sum_different_coherenceSq :
    coherenceSum (spikePacket 0) 2
        = coherenceSum spreadTwoPacket 2
      ∧ coherenceSq spreadTwoPacket 2
        < coherenceSq (spikePacket 0) 2 := by
  rw [coherenceSum_spike_zero_two, coherenceSum_spread_two,
    coherenceSq_spread_two, coherenceSq_spike_zero_two]
  constructor
  · rfl
  · grind

/-- Truncation can hide a budget violation: at rank one the
second-mode spike is invisible and meets budget zero, while
the full packet has squared coherence one.  Budget checks
must state the rank at which they were made. -/
theorem truncated_budget_does_not_imply_full :
    WithinBudget (truncPacket (spikePacket 1) 1) 2 0
      ∧ ¬ WithinBudget (spikePacket 1) 2 0 := by
  constructor
  · unfold WithinBudget
    rw [coherenceSq_trunc_eq_of_le (by omega : 1 <= 2)]
    simp [coherenceSq, sumTo, spikePacket]; grind
  · unfold WithinBudget
    rw [coherenceSq_spike_one_two]
    grind

theorem truncation_gap_spike_one_rank_one :
    truncationGap (spikePacket 1) 1 2 = 1 := by
  have hsplit := rank_truncation_gap_eq_tail
    (spikePacket 1) 1 2
  rw [coherenceSq_spike_one_two,
    coherenceSq_trunc_eq_of_le (by omega : 1 <= 2)] at hsplit
  simp [coherenceSq, sumTo, spikePacket] at hsplit
  grind

theorem packets_agreeing_on_head_same_truncation
    {a b : Nat -> Rat} {r n : Nat}
    (h : ∀ i, i < r -> a i = b i) :
    coherenceSq (truncPacket a r) n
      = coherenceSq (truncPacket b r) n := by
  apply coherenceSq_ext
  intro i _
  by_cases hi : i < r
  · rw [truncPacket_of_lt hi, truncPacket_of_lt hi, h i hi]
  · rw [truncPacket_of_ge (by omega),
      truncPacket_of_ge (by omega)]

/-! ## Falsification: bounds read backwards -/

/-- Main result: purity above one falsifies the mass-one
nonnegative-weight hypothesis.  There is no reconciliation
by adding modes or reinterpreting the summary; at least one
of the stated hypotheses is wrong. -/
theorem purity_gt_one_falsifies_mass_one {w : Nat -> Rat}
    {n : Nat} (h : 1 < purity w n) :
    ¬ ((∀ i, i < n -> 0 <= w i) ∧ mass w n = 1) := by
  intro hboth
  have hle := mass_one_purity_le_one hboth.1 hboth.2
  grind

theorem cap_falsified_by_purity {w : Nat -> Rat} {n : Nat}
    {cap : Rat}
    (hw : ∀ i, i < n -> 0 <= w i)
    (hmass : mass w n = 1)
    (h : cap < purity w n) :
    ∃ i, i < n ∧ cap < w i := by
  by_cases hex : ∃ i, i < n ∧ cap < w i
  · exact hex
  · exfalso
    have hcap : ∀ i, i < n -> w i <= cap := by
      intro i hi
      by_cases hle : w i <= cap
      · exact hle
      · exact absurd ⟨i, hi, by grind⟩ hex
    have hle := (spectral_cap_purity_le hw hcap).2 hmass
    grind

theorem budget_falsified_by_linear_sum {c : Nat -> Rat}
    {n : Nat} {budget : Rat}
    (h : (n : Rat) * budget
      < coherenceSum c n * coherenceSum c n) :
    ¬ WithinBudget c n budget := by
  intro hwithin
  unfold WithinBudget at hwithin
  have hle := linear_sum_sq_le_of_budget hwithin
  grind

theorem floor_falsified_by_small_purity {w : Nat -> Rat}
    {n : Nat}
    (h : (n : Rat) * purity w n < 1) :
    mass w n ≠ 1 := by
  intro hmass
  have hfloor := purity_floor_mass_one hmass
  grind

theorem interior_weight_falsifies_maximal_purity
    {w : Nat -> Rat} {n i : Nat} (hi : i < n)
    (hw : ∀ j, j < n -> 0 <= w j)
    (hmass : mass w n = 1)
    (hpos : 0 < w i) (hlt : w i < 1) :
    purity w n ≠ 1 := by
  have h := purity_lt_one_of_interior_weight hi hw hmass
    hpos hlt
  grind

theorem rank_capture_falsified_by_gap {c : Nat -> Rat}
    {r n i : Nat} (hri : r <= i) (hin : i < n)
    (hci : c i ≠ 0) :
    truncationGap c r n ≠ 0 := by
  have hpos := truncation_gap_pos_iff.mpr ⟨i, hri, hin, hci⟩
  grind

theorem budget_falsified_by_single_mode {c : Nat -> Rat}
    {n i : Nat} {budget : Rat} (hi : i < n)
    (h : budget < c i * c i) :
    ¬ WithinBudget c n budget :=
  single_mode_breaks_budget hi h

theorem interpolation_endpoint_budget_necessary
    {a b : Nat -> Rat} {budget : Rat} {n : Nat}
    (h : ¬ WithinBudget a n budget) :
    ¬ (∀ t, 0 <= t -> t <= 1 ->
      WithinBudget (mixPacket a b t) n budget) := by
  intro hall
  apply h
  have h0 := hall 0 (by grind) (by grind)
  unfold WithinBudget at h0 ⊢
  have hext : coherenceSq (mixPacket a b 0) n
      = coherenceSq a n :=
    coherenceSq_ext (fun i _ => mixPacket_zero a b i)
  rw [hext] at h0
  exact h0

/-! ## Capstone -/

/-- Main result: the finite companion in one statement.
A mass-one nonnegative weight packet has purity sandwiched
between the mode-count floor and one; squared coherence
splits exactly into kept part plus truncation gap; a budget
met at both interpolation endpoints is met between them; a
broken budget stays broken under every extension; and the
flat packet meets the coherence floor with equality.  This
collects finite analogues only and claims none of
Fierthraix's original budget or sharp-rank theorems. -/
theorem capstone_finite_coherence_floor
    {w c a b : Nat -> Rat} {n r : Nat} {t budget : Rat}
    (hw : ∀ i, i < n -> 0 <= w i)
    (hmass : mass w n = 1)
    (ht0 : 0 <= t) (ht1 : t <= 1)
    (ha : WithinBudget a n budget)
    (hb : WithinBudget b n budget) :
    (1 <= (n : Rat) * purity w n ∧ purity w n <= 1)
    ∧ coherenceSq c n
        = coherenceSq (truncPacket c r) n
          + truncationGap c r n
    ∧ WithinBudget (mixPacket a b t) n budget
    ∧ (budget < coherenceSq c n ->
        ∀ m, n <= m -> budget < coherenceSq c m)
    ∧ (∀ x : Rat,
        coherenceSum (fun _ => x) n
            * coherenceSum (fun _ => x) n
          = (n : Rat) * coherenceSq (fun _ => x) n) := by
  refine ⟨purity_sandwich_mass_one hw hmass,
    rank_truncation_gap_eq_tail c r n,
    interpolation_budget_preserved ht0 ht1 ha hb,
    fun h => budget_extension_obstruction h,
    fun x => flat_packet_floor_equality x n⟩

end

end LeanPool.PhotonCoherenceCompanion
