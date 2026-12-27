/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DesiProtocol.Splits

/-!
# Blinded epoch holdout

Candidate model only. Claims only what is proved here.

A blinded holdout works only if the verdict is a function of the
blinded summary alone, the epoch split is a genuine partition,
and the verdict is locked before unblinding. This module proves
each piece: verdict invariance under equal blinded summaries,
the epoch partition by a cutoff (disjoint, covering, counts
adding, every holdout epoch strictly after every training
epoch), margin stability of the holdout decision under score
drift, the degrees-of-freedom fence against refitting on the
holdout, and peeking bias: reporting the best score over
repeated peeks is at most the first peek's score, so sequential
peeking without a registered stopping rule flatters exactly as
best-split selection does.

Blinding here is abstract: a map from datasets to summaries.
No DESI data are entered and no claim is made about any actual
blinding procedure in the DESI collaboration; the theorems state
what any such procedure must satisfy for the protocol verdict to
mean what it says.

Declared counts are chosen-fit inputs, not derived. Sources:
DESI DR2, arXiv:2503.14738 and arXiv:2503.14739; Planck 2018,
arXiv:1807.06209; Joseph Bolle, DESI prediction note,
https://doi.org/10.5281/zenodo.24614099 (CC BY), main paper
https://doi.org/10.5281/zenodo.24525538 (CC BY); this code is
Apache-2.0. Greg D. Partin's C19 work is distinct context; no
C19 result is used here.
-/

namespace LeanPool.DesiProtocol

public section

/-- A blinded verdict: the decision factors through a blinding
map from datasets to summaries. Anything the summary does not
carry cannot move the verdict. -/
@[expose] def blindedVerdict {Dataset Summary : Type}
    (blind : Dataset → Summary) (decide : Summary → Decision)
    (data : Dataset) : Decision :=
  decide (blind data)

/-- MAIN. Blinded verdict invariance: two datasets with the same
blinded summary receive the same verdict, however different the
unblinded data are. This is the entire content of blinding, and
it fails the moment the verdict reads anything else. -/
theorem blinded_verdict_invariance {Dataset Summary : Type}
    {blind : Dataset → Summary} {decide : Summary → Decision}
    {d1 d2 : Dataset} (h : blind d1 = blind d2) :
    blindedVerdict blind decide d1
      = blindedVerdict blind decide d2 := by
  unfold blindedVerdict; rw [h]

/-- Contrapositive reading: if two datasets receive different
verdicts, their blinded summaries already differed. The summary
is where every verdict difference must live. -/
theorem blinded_verdict_diff_summary {Dataset Summary : Type}
    {blind : Dataset → Summary} {decide : Summary → Decision}
    {d1 d2 : Dataset}
    (h : blindedVerdict blind decide d1
      ≠ blindedVerdict blind decide d2) :
    blind d1 ≠ blind d2 :=
  fun heq => h (blinded_verdict_invariance heq)

/-- Blinding that identifies two datasets is many-to-one by
design: distinct data, one summary, one verdict. -/
theorem blinding_many_to_one_example :
    blindedVerdict (fun n : Nat => n % 2)
        (fun r => if r = 0 then Decision.accept else .abstain) 2
      = blindedVerdict (fun n : Nat => n % 2)
        (fun r => if r = 0 then Decision.accept else .abstain) 4
      ∧ (2 : Nat) ≠ 4 := by
  constructor
  · apply blinded_verdict_invariance; rfl
  · decide

/-- Epochs at or before the cutoff: the training epochs. -/
@[expose] def earlyEpochs (cutoff : Rat) (epochs : List Rat) :
    List Rat :=
  epochs.filter (fun e => e ≤ cutoff)

/-- Epochs after the cutoff: the holdout epochs. -/
@[expose] def lateEpochs (cutoff : Rat) (epochs : List Rat) :
    List Rat :=
  epochs.filter (fun e => ¬ e ≤ cutoff)

theorem mem_earlyEpochs {cutoff e : Rat} {epochs : List Rat} :
    e ∈ earlyEpochs cutoff epochs ↔ e ∈ epochs ∧ e ≤ cutoff := by
  unfold earlyEpochs
  simp [List.mem_filter]

theorem mem_lateEpochs {cutoff e : Rat} {epochs : List Rat} :
    e ∈ lateEpochs cutoff epochs ↔ e ∈ epochs ∧ cutoff < e := by
  unfold lateEpochs
  simp [List.mem_filter, not_le]

/-- The epoch split is disjoint: no epoch is both training and
holdout. -/
theorem epoch_split_disjoint (cutoff : Rat) (epochs : List Rat) :
    DisjointLists (earlyEpochs cutoff epochs)
      (lateEpochs cutoff epochs) := by
  intro e hearly hlate
  have h1 := (mem_earlyEpochs.mp hearly).2
  have h2 := (mem_lateEpochs.mp hlate).2
  linarith

/-- The epoch split covers: every epoch is training or holdout,
with no third category. -/
theorem epoch_split_covers {cutoff e : Rat} {epochs : List Rat}
    (h : e ∈ epochs) :
    e ∈ earlyEpochs cutoff epochs
      ∨ e ∈ lateEpochs cutoff epochs := by
  by_cases hle : e ≤ cutoff
  · exact Or.inl (mem_earlyEpochs.mpr ⟨h, hle⟩)
  · exact Or.inr (mem_lateEpochs.mpr ⟨h, lt_of_not_ge hle⟩)

/-- Every holdout epoch is strictly after every training epoch:
the holdout tests extrapolation in epoch, not interpolation. -/
theorem epoch_holdout_after_train {cutoff a b : Rat}
    {epochs : List Rat}
    (ha : a ∈ earlyEpochs cutoff epochs)
    (hb : b ∈ lateEpochs cutoff epochs) : a < b := by
  have h1 := (mem_earlyEpochs.mp ha).2
  have h2 := (mem_lateEpochs.mp hb).2
  linarith

theorem filter_length_add {α : Type} {p : α → Prop}
    [DecidablePred p] (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x => ¬ p x)).length
      = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [decide_not] at ih
    by_cases hp : p x
    · simp [hp]; omega
    · simp [hp]; omega

/-- MAIN. Epoch partition counts add: training epochs plus
holdout epochs is the whole epoch list. Combined with
disjointness and coverage, the cutoff split is a genuine
partition, and its sizes are known before any score is read. -/
theorem epoch_partition_counts (cutoff : Rat)
    (epochs : List Rat) :
    (earlyEpochs cutoff epochs).length
        + (lateEpochs cutoff epochs).length
      = epochs.length := by
  unfold earlyEpochs lateEpochs
  exact filter_length_add epochs

/-- Moving the cutoff later can only grow the training set:
epochs migrate from holdout to training, never back. A cutoff
chosen after seeing scores is therefore a one-way ratchet and
must be registered in advance. -/
theorem earlyEpochs_mono_cutoff {c c' e : Rat}
    {epochs : List Rat} (hcc : c ≤ c')
    (h : e ∈ earlyEpochs c epochs) :
    e ∈ earlyEpochs c' epochs := by
  rw [mem_earlyEpochs] at h ⊢
  exact ⟨h.1, le_trans h.2 hcc⟩

theorem lateEpochs_antimono_cutoff {c c' e : Rat}
    {epochs : List Rat} (hcc : c ≤ c')
    (h : e ∈ lateEpochs c' epochs) :
    e ∈ lateEpochs c epochs := by
  rw [mem_lateEpochs] at h ⊢
  exact ⟨h.1, lt_of_le_of_lt hcc h.2⟩

/-- Holdout degrees of freedom with pinned parameters: nothing
is fitted on the holdout, so every holdout point counts. -/
theorem holdout_dof_pinned (holdoutPoints : Nat) :
    holdoutPoints - 0 = holdoutPoints := Nat.sub_zero _

/-- Refitting the declared six parameters on a holdout of at
most six points leaves zero residual degrees of freedom: the
holdout stops testing and starts fitting. -/
theorem holdout_refit_dof_fence {holdoutPoints : Nat}
    (h : holdoutPoints ≤ declaredParams) :
    holdoutPoints - declaredParams = 0 := by
  have h6 : holdoutPoints ≤ 6 := h
  show holdoutPoints - 6 = 0; omega

/-- MAIN. Holdout margin stability: if the holdout score is
known up to drift `u`, the registered margin is at least the
drift, and the nominal score clears the threshold by margin
plus drift, then every drifted score still accepts; the mirror
statement holds for rejection. Margin smaller than drift
decides on noise. -/
theorem holdout_margin_stability {s s' t m u : Rat}
    (hm : 0 < m) (hu : absRat (s' - s) ≤ u) :
    (s ≤ t - m - u → marginDecision s' t m = .accept)
      ∧ (t + m + u ≤ s → marginDecision s' t m = .reject) :=
  ⟨fun h => marginDecision_stable_accept hu h,
    fun h => marginDecision_stable_reject hm hu h⟩

/-- Peeking bias: the best score over repeated peeks is at most
the first peek's score. A stopping rule registered in advance
is the only thing separating a holdout from a search. -/
theorem peeking_bias {scores : List Rat} {first : Rat}
    (h : first ∈ scores) : listMin scores ≤ first :=
  listMin_le_of_mem h (by
    intro hempty; rw [hempty] at h; simp at h)

theorem peeking_strict_example :
    listMin [5, 4, 9] < 5 ∧ listMin [5, 4, 9] = 4 := by
  constructor <;> decide

/-- The verdict must be locked before unblinding, and the pin
before that: the protocol time chain is pin, then lock, then
unblind, each strictly before the next. -/
theorem protocol_time_chain {pinTime lockTime unblindTime : Nat}
    (h1 : pinnedBefore pinTime lockTime)
    (h2 : pinnedBefore lockTime unblindTime) :
    pinnedBefore pinTime unblindTime :=
  pinnedBefore_trans h1 h2

theorem unblind_before_lock_not_blinded
    {lockTime unblindTime : Nat} (h : unblindTime ≤ lockTime) :
    ¬ pinnedBefore lockTime unblindTime :=
  not_pinnedBefore_of_le h

/-- The holdout gate passes only when blinding, partition, and
lock order all hold; any one missing blocks acceptance. -/
theorem holdout_gate_pass_requires_all
    {blinded partitioned locked : Gate}
    (h : decisionOf [blinded, partitioned, locked] = .accept) :
    blinded = .pass ∧ partitioned = .pass ∧ locked = .pass := by
  have hall := decisionOf_accept_iff.mp h
  exact ⟨hall blinded (by simp), hall partitioned (by simp),
    hall locked (by simp)⟩

end

end LeanPool.DesiProtocol
