/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PhotonCoherenceCompanion.Spectral

/-!
# Rank truncation and coherence budgets

Keeping the first `r` modes of a finite packet and dropping
the rest is the finite analogue of a rank-`r` truncation,
with the mode order declared rather than optimized.  This
module proves the exact accounting: squared coherence splits
into kept part plus truncation gap, the gap shrinks as rank
grows, the gap is positive exactly when a dropped mode is
occupied, and a packet captured at rank `r` obeys the
coherence floor with `r` in place of the ambient mode count.

Budgets bound squared coherence.  A larger budget is easier
to meet, truncation never breaks a budget, and extending a
packet never repairs a broken one.  No claim is made that
first-`r`-modes truncation is the optimal rank-`r`
approximation, and Fierthraix's sharp-rank result in the
background proposal is neither restated nor claimed here.
-/

namespace LeanPool.PhotonCoherenceCompanion

public section

/-! ## Truncated and dropped packets -/

/-- Keep the first `r` modes, zero the rest. -/
@[expose] def truncPacket (c : Nat -> Rat) (r i : Nat) : Rat :=
  if i < r then c i else 0

/-- Zero the first `r` modes, keep the rest: exactly what a
rank-`r` truncation discards. -/
@[expose] def droppedPacket (c : Nat -> Rat) (r i : Nat) : Rat :=
  if i < r then 0 else c i

/-- Squared coherence discarded by rank-`r` truncation,
read on the first `n` modes. -/
@[expose] def truncationGap (c : Nat -> Rat) (r n : Nat) : Rat :=
  coherenceSq (droppedPacket c r) n

/-- A coherence budget: squared coherence at most `budget`
on the first `n` modes. -/
@[expose] def WithinBudget (c : Nat -> Rat) (n : Nat)
    (budget : Rat) : Prop :=
  coherenceSq c n <= budget

theorem truncPacket_of_lt {c : Nat -> Rat} {r i : Nat}
    (h : i < r) : truncPacket c r i = c i := by
  simp [truncPacket, h]

theorem truncPacket_of_ge {c : Nat -> Rat} {r i : Nat}
    (h : r <= i) : truncPacket c r i = 0 := by
  simp [truncPacket, show ¬ i < r by omega]

theorem droppedPacket_of_lt {c : Nat -> Rat} {r i : Nat}
    (h : i < r) : droppedPacket c r i = 0 := by
  simp [droppedPacket, h]

theorem droppedPacket_of_ge {c : Nat -> Rat} {r i : Nat}
    (h : r <= i) : droppedPacket c r i = c i := by
  simp [droppedPacket, show ¬ i < r by omega]

theorem trunc_add_dropped (c : Nat -> Rat) (r i : Nat) :
    truncPacket c r i + droppedPacket c r i = c i := by
  by_cases h : i < r
  · rw [truncPacket_of_lt h, droppedPacket_of_lt h]; grind
  · rw [truncPacket_of_ge (by omega),
      droppedPacket_of_ge (by omega)]; grind

theorem sq_eq_trunc_sq_add_dropped_sq (c : Nat -> Rat)
    (r i : Nat) :
    c i * c i
      = truncPacket c r i * truncPacket c r i
        + droppedPacket c r i * droppedPacket c r i := by
  by_cases h : i < r
  · rw [truncPacket_of_lt h, droppedPacket_of_lt h]; grind
  · rw [truncPacket_of_ge (by omega),
      droppedPacket_of_ge (by omega)]; grind

/-- Main result: exact truncation accounting.  Squared
coherence is the kept part plus the gap, with nothing lost
or double-counted, at every rank and mode count. -/
theorem rank_truncation_gap_eq_tail (c : Nat -> Rat)
    (r n : Nat) :
    coherenceSq c n
      = coherenceSq (truncPacket c r) n
        + truncationGap c r n := by
  show sumTo (fun i => c i * c i) n
      = sumTo (fun i => truncPacket c r i * truncPacket c r i) n
        + sumTo (fun i =>
            droppedPacket c r i * droppedPacket c r i) n
  rw [← sumTo_add]
  apply sumTo_ext
  intro i _
  exact sq_eq_trunc_sq_add_dropped_sq c r i

theorem truncationGap_nonneg (c : Nat -> Rat) (r n : Nat) :
    0 <= truncationGap c r n :=
  coherenceSq_nonneg _ n

theorem coherenceSq_trunc_le_full (c : Nat -> Rat)
    (r n : Nat) :
    coherenceSq (truncPacket c r) n <= coherenceSq c n := by
  rw [rank_truncation_gap_eq_tail c r n]
  have h := truncationGap_nonneg c r n
  grind

theorem truncationGap_le_full (c : Nat -> Rat) (r n : Nat) :
    truncationGap c r n <= coherenceSq c n := by
  rw [rank_truncation_gap_eq_tail c r n]
  have h := coherenceSq_nonneg (truncPacket c r) n
  grind

theorem truncationGap_zero_rank (c : Nat -> Rat) (n : Nat) :
    truncationGap c 0 n = coherenceSq c n := by
  apply sumTo_ext
  intro i _
  rw [droppedPacket_of_ge (Nat.zero_le i)]

theorem truncPacket_zero_rank (c : Nat -> Rat) (n : Nat) :
    coherenceSq (truncPacket c 0) n = 0 := by
  rw [coherenceSq_eq_zero_iff]
  intro i _
  exact truncPacket_of_ge (Nat.zero_le i)

theorem truncationGap_eq_zero_of_rank_ge {c : Nat -> Rat}
    {r n : Nat} (h : n <= r) :
    truncationGap c r n = 0 := by
  rw [truncationGap, coherenceSq_eq_zero_iff]
  intro i hi
  exact droppedPacket_of_lt (by omega)

theorem coherenceSq_trunc_eq_full_of_rank_ge
    {c : Nat -> Rat} {r n : Nat} (h : n <= r) :
    coherenceSq (truncPacket c r) n = coherenceSq c n := by
  have hgap : truncationGap c r n = 0 :=
    truncationGap_eq_zero_of_rank_ge h
  have hsplit := rank_truncation_gap_eq_tail c r n
  grind

theorem truncationGap_eq_zero_iff {c : Nat -> Rat}
    {r n : Nat} :
    truncationGap c r n = 0
      ↔ ∀ i, r <= i -> i < n -> c i = 0 := by
  constructor
  · intro h i hri hin
    have h1 : droppedPacket c r i = 0 :=
      term_eq_zero_of_coherenceSq_eq_zero hin h
    rw [droppedPacket_of_ge hri] at h1
    exact h1
  · intro h
    rw [truncationGap, coherenceSq_eq_zero_iff]
    intro i hi
    by_cases hri : i < r
    · exact droppedPacket_of_lt hri
    · rw [droppedPacket_of_ge (by omega)]
      exact h i (by omega) hi

/-- Main result: the truncation gap is positive exactly
when some dropped mode is occupied.  Rank is therefore not
a free parameter: claiming capture at rank `r` while a
later mode carries amplitude is refuted by a positive gap. -/
theorem truncation_gap_pos_iff {c : Nat -> Rat}
    {r n : Nat} :
    0 < truncationGap c r n
      ↔ ∃ i, r <= i ∧ i < n ∧ c i ≠ 0 := by
  constructor
  · intro hpos
    by_cases hex : ∃ i, r <= i ∧ i < n ∧ c i ≠ 0
    · exact hex
    · exfalso
      have hgap : truncationGap c r n = 0 := by
        rw [truncationGap_eq_zero_iff]
        intro i hri hin
        by_cases hci : c i = 0
        · exact hci
        · exact absurd ⟨i, hri, hin, hci⟩ hex
      grind
  · intro hex
    obtain ⟨i, hri, hin, hci⟩ := hex
    have hterm : droppedPacket c r i ≠ 0 := by
      rw [droppedPacket_of_ge hri]
      exact hci
    exact coherenceSq_pos_of_term_ne hin hterm

theorem dropped_sq_le_of_rank_le {c : Nat -> Rat}
    {r s i : Nat} (hrs : r <= s) :
    droppedPacket c s i * droppedPacket c s i
      <= droppedPacket c r i * droppedPacket c r i := by
  by_cases hi : i < r
  · rw [droppedPacket_of_lt hi,
      droppedPacket_of_lt (by omega)]
    grind
  · by_cases his : i < s
    · rw [droppedPacket_of_lt his,
        droppedPacket_of_ge (by omega)]
      have h := sq_nonneg (c i)
      grind
    · rw [droppedPacket_of_ge (by omega),
        droppedPacket_of_ge (by omega)]
      grind

/-- Main result: the truncation gap is antitone in rank.
Raising the rank can only shrink what is discarded, and
the kept squared coherence grows correspondingly. -/
theorem truncation_gap_antitone {c : Nat -> Rat}
    {r s n : Nat} (hrs : r <= s) :
    truncationGap c s n <= truncationGap c r n
      ∧ coherenceSq (truncPacket c r) n
        <= coherenceSq (truncPacket c s) n := by
  constructor
  · exact sumTo_le_of_pointwise
      (fun i _ => dropped_sq_le_of_rank_le hrs)
  · have h1 := rank_truncation_gap_eq_tail c r n
    have h2 := rank_truncation_gap_eq_tail c s n
    have hgap : truncationGap c s n <= truncationGap c r n :=
      sumTo_le_of_pointwise
        (fun i _ => dropped_sq_le_of_rank_le hrs)
    grind

theorem truncationGap_mono_n (c : Nat -> Rat) (r : Nat)
    {n m : Nat} (hnm : n <= m) :
    truncationGap c r n <= truncationGap c r m :=
  coherenceSq_mono_n _ hnm

theorem coherenceSq_trunc_mono_n (c : Nat -> Rat) (r : Nat)
    {n m : Nat} (hnm : n <= m) :
    coherenceSq (truncPacket c r) n
      <= coherenceSq (truncPacket c r) m :=
  coherenceSq_mono_n _ hnm

/-- Reading a truncated packet on more modes than its rank
adds only zeros: kept coherence is already complete at
mode count `r`. -/
theorem coherenceSq_trunc_eq_of_le {c : Nat -> Rat}
    {r n : Nat} (h : r <= n) :
    coherenceSq (truncPacket c r) n = coherenceSq c r := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    apply coherenceSq_ext
    intro i hi
    exact truncPacket_of_lt hi
  | succ k ih =>
    have hstep : r + (k + 1) = (r + k) + 1 := by omega
    rw [hstep, coherenceSq_succ, ih (by omega),
      truncPacket_of_ge (by omega : r <= r + k)]
    grind

theorem coherenceSum_trunc_eq_of_le {c : Nat -> Rat}
    {r n : Nat} (h : r <= n) :
    coherenceSum (truncPacket c r) n = coherenceSum c r := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    apply coherenceSum_ext
    intro i hi
    exact truncPacket_of_lt hi
  | succ k ih =>
    have hstep : r + (k + 1) = (r + k) + 1 := by omega
    rw [hstep, coherenceSum_succ, ih (by omega),
      truncPacket_of_ge (by omega : r <= r + k)]
    grind

theorem mass_trunc_eq_of_le {w : Nat -> Rat}
    {r n : Nat} (h : r <= n) :
    mass (truncPacket w r) n = mass w r :=
  coherenceSum_trunc_eq_of_le h

theorem mass_trunc_le_mass {w : Nat -> Rat} {r n : Nat}
    (hw : ∀ i, i < n -> 0 <= w i) :
    mass (truncPacket w r) n <= mass w n := by
  apply sumTo_le_of_pointwise
  intro i hi
  by_cases hri : i < r
  · rw [truncPacket_of_lt hri]; grind
  · rw [truncPacket_of_ge (by omega)]
    exact hw i hi

theorem purity_trunc_le_purity (w : Nat -> Rat) (r n : Nat) :
    purity (truncPacket w r) n <= purity w n :=
  coherenceSq_trunc_le_full w r n

/-- Main result: a packet captured at rank `r` (zero gap)
obeys the coherence floor with `r` modes, however large
the ambient mode count is.  Effective rank, not ambient
dimension, sets the floor for a captured packet. -/
theorem rank_capture_floor {c : Nat -> Rat} {r n : Nat}
    (hrn : r <= n)
    (hgap : truncationGap c r n = 0) :
    coherenceSum c n * coherenceSum c n
      <= (r : Rat) * coherenceSq c n := by
  have hsum : coherenceSum c n = coherenceSum c r := by
    have h1 : coherenceSum c n
        = coherenceSum (truncPacket c r) n := by
      apply coherenceSum_ext
      intro i hi
      by_cases hri : i < r
      · rw [truncPacket_of_lt hri]
      · rw [truncPacket_of_ge (by omega)]
        have hall := (truncationGap_eq_zero_iff.mp hgap)
        exact hall i (by omega) hi
    rw [h1, coherenceSum_trunc_eq_of_le hrn]
  have hsq : coherenceSq c n = coherenceSq c r := by
    have hsplit := rank_truncation_gap_eq_tail c r n
    rw [hgap] at hsplit
    rw [coherenceSq_trunc_eq_of_le hrn] at hsplit
    grind
  rw [hsum, hsq]
  exact coherence_floor_of_linear_sum c r

/-! ## Budgets -/

theorem withinBudget_of_coherenceSq_le {c : Nat -> Rat}
    {n : Nat} {budget : Rat}
    (h : coherenceSq c n <= budget) :
    WithinBudget c n budget := h

theorem coherenceSq_le_of_withinBudget {c : Nat -> Rat}
    {n : Nat} {budget : Rat}
    (h : WithinBudget c n budget) :
    coherenceSq c n <= budget := h

theorem withinBudget_nonneg_budget {c : Nat -> Rat}
    {n : Nat} {budget : Rat}
    (h : WithinBudget c n budget) :
    0 <= budget := by
  have h1 := coherenceSq_nonneg c n
  unfold WithinBudget at h
  grind

/-- Main result: budget monotonicity in both directions
that are safe.  Enlarging the budget preserves admissibility,
and truncating a packet preserves admissibility at the same
budget.  The converse directions fail in general and are
refuted by explicit packets in the identifiability module. -/
theorem budget_monotone {c : Nat -> Rat} {n r : Nat}
    {budget budget' : Rat}
    (h : WithinBudget c n budget) :
    (budget <= budget' -> WithinBudget c n budget')
      ∧ WithinBudget (truncPacket c r) n budget := by
  constructor
  · intro hle
    unfold WithinBudget at h ⊢
    grind
  · unfold WithinBudget at h ⊢
    have h1 := coherenceSq_trunc_le_full c r n
    grind

theorem withinBudget_trunc_of_within {c : Nat -> Rat}
    {n r : Nat} {budget : Rat}
    (h : WithinBudget c n budget) :
    WithinBudget (truncPacket c r) n budget :=
  (budget_monotone (r := r) (budget' := budget) h).2

theorem withinBudget_mono_budget {c : Nat -> Rat}
    {n : Nat} {budget budget' : Rat}
    (h : WithinBudget c n budget) (hle : budget <= budget') :
    WithinBudget c n budget' :=
  (budget_monotone (r := 0) h).1 hle

theorem withinBudget_of_pointwise_sq_le {c d : Nat -> Rat}
    {n : Nat} {budget : Rat}
    (hpoint : ∀ i, i < n -> c i * c i <= d i * d i)
    (h : WithinBudget d n budget) :
    WithinBudget c n budget := by
  unfold WithinBudget at h ⊢
  have h1 := coherenceSq_le_of_pointwise_sq hpoint
  grind

theorem withinBudget_scale {c : Nat -> Rat} {n : Nat}
    {a budget : Rat}
    (h : WithinBudget c n budget) :
    WithinBudget (fun i => a * c i) n ((a * a) * budget) := by
  unfold WithinBudget at h ⊢
  rw [coherenceSq_scale]
  exact Rat.mul_le_mul_of_nonneg_left h (sq_nonneg a)

theorem budget_slack_eq_gap {c : Nat -> Rat} {r n : Nat}
    {budget : Rat} :
    WithinBudget c n budget
      ↔ truncationGap c r n
        <= budget - coherenceSq (truncPacket c r) n := by
  unfold WithinBudget
  have hsplit := rank_truncation_gap_eq_tail c r n
  constructor <;> intro h <;> grind

theorem not_withinBudget_of_gap_gt_slack {c : Nat -> Rat}
    {r n : Nat} {budget : Rat}
    (h : budget - coherenceSq (truncPacket c r) n
      < truncationGap c r n) :
    ¬ WithinBudget c n budget := by
  intro hwithin
  have h1 := (budget_slack_eq_gap (r := r)).mp hwithin
  grind

/-- Main result: a broken budget cannot be repaired by
adding modes.  Once squared coherence exceeds the budget
on `n` modes, every extension to more modes still exceeds
it, because squared terms only accumulate.  This is the
falsification direction: an observed excess at finite mode
count refutes the budget for the whole packet. -/
theorem budget_extension_obstruction {c : Nat -> Rat}
    {n : Nat} {budget : Rat}
    (h : budget < coherenceSq c n) :
    ∀ m, n <= m -> budget < coherenceSq c m := by
  intro m hnm
  have h1 := coherenceSq_mono_n c hnm
  grind

theorem not_withinBudget_extension {c : Nat -> Rat}
    {n m : Nat} {budget : Rat} (hnm : n <= m)
    (h : ¬ WithinBudget c n budget) :
    ¬ WithinBudget c m budget := by
  intro hwithin
  unfold WithinBudget at h hwithin
  have h1 := coherenceSq_mono_n c hnm
  apply h
  grind

theorem withinBudget_of_extension {c : Nat -> Rat}
    {n m : Nat} {budget : Rat} (hnm : n <= m)
    (h : WithinBudget c m budget) :
    WithinBudget c n budget := by
  unfold WithinBudget at h ⊢
  have h1 := coherenceSq_mono_n c hnm
  grind

theorem single_mode_breaks_budget {c : Nat -> Rat}
    {n i : Nat} {budget : Rat} (hi : i < n)
    (h : budget < c i * c i) :
    ¬ WithinBudget c n budget := by
  intro hwithin
  unfold WithinBudget at hwithin
  have h1 : c i * c i <= coherenceSq c n :=
    term_sq_le_coherenceSq hi
  grind

theorem gap_gt_budget_breaks {c : Nat -> Rat}
    {r n : Nat} {budget : Rat}
    (h : budget < truncationGap c r n) :
    ¬ WithinBudget c n budget := by
  intro hwithin
  have h1 := (budget_slack_eq_gap (r := r)).mp hwithin
  have h2 := coherenceSq_nonneg (truncPacket c r) n
  grind

end

end LeanPool.PhotonCoherenceCompanion
