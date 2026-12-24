/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.PredictableTime

/-!
# Accessible and totally inaccessible stopping times (Jacod 1979, before Proposition 1.10)

J. Jacod, *Calcul stochastique et problèmes de martingales*, Lecture Notes in Mathematics 714,
Springer (1979), doi:10.1007/BFb0064907, calls a stopping time `T` *totally inaccessible* when
$`P(T = S < \infty) = 0`$ for every predictable time `S`. Unlike stopping and predictable times,
this notion depends on the probability `P`. He then quotes from C. Dellacherie, *Capacités et
processus stochastiques*, Springer (1972), III T 41, the decomposition of a stopping time into a
totally inaccessible part and an *accessible* part, whose graph lies in a countable union of
graphs of predictable times. Neither notion is in Mathlib or Tau Ceti.

Predictable times are Jacod's, `MeasureTheory.IsPredictableTime` (the interval
$`[\![0,S[\![`$ is predictable). The restriction $`T_A`$ of `T` to `A ⊆ Ω` (equal to `T` on `A`
and to `+∞` elsewhere) is written `A.piecewise T fun _ ↦ ⊤`.

## Main definitions

* `MeasureTheory.IsTotallyInaccessibleTime 𝓕 P T`: `T` is a stopping time and
  `P {ω | T ω = S ω ∧ T ω ≠ ⊤} = 0` for every predictable time `S`.
* `MeasureTheory.IsAccessibleTime 𝓕 P T`: `T` is a stopping time and there are predictable
  times `S n` with, for `P`-almost every `ω`, `T ω ≠ ⊤ → ∃ n, S n ω = T ω` (the graph of `T` lies
  in `⋃ n, [S n]` up to an evanescent set).

## Main results

* `MeasureTheory.IsStoppingTime.exists_totallyInaccessible_accessible`: **the decomposition**
  (Dellacherie III T 41, as quoted by Jacod): for a finite measure and every stopping time `T`
  there is `A ∈ 𝓕_T`, `A ⊆ {T < ∞}`, with `T_A` totally inaccessible and the graph of
  `T_{Aᶜ}` contained, at every `ω`, in a countable union of graphs of predictable times.
  `MeasureTheory.IsStoppingTime.exists_isTotallyInaccessibleTime_isAccessibleTime` states it
  with `IsAccessibleTime`.
* `MeasureTheory.ae_eq_of_isTotallyInaccessibleTime_of_isAccessibleTime`: such an `A` is unique
  up to a `P`-null set.
* `MeasureTheory.IsTotallyInaccessibleTime.ae_eq_top_of_isAccessibleTime`: a time that is both
  accessible and totally inaccessible is almost surely infinite.

## Implementation notes

No usual condition is needed: neither completeness nor right continuity of the filtration, nor
the section theorem. The decomposition is proved by exhaustion. Among countable families `S` of
predictable times, the measure of `{ω | T ω ≠ ⊤ ∧ ∃ n, S n ω = T ω}` has a supremum, attained
by the union of a maximising sequence of families (`Nat.unpair` merges them). `Aᶜ` is that
maximal set together with `{T = ∞}`; on `A` a predictable time meeting `T` with positive
probability would enlarge the maximal family, which is impossible because `P` is finite. The set
`{T = S}` is in `𝓕_T` by Mathlib's `IsStoppingTime.measurableSet_eq_stopping_time`.

## References

* J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714 (1979),
  doi:10.1007/BFb0064907, Chapter I, §1.b, before Proposition 1.10.
* C. Dellacherie, *Capacités et processus stochastiques*, Springer (1972), III T 41.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace MeasureTheory

variable {Ω ι : Type*} {m : MeasurableSpace Ω}

/-- A stopping time `T` is *totally inaccessible* for `P` (J. Jacod, *Calcul stochastique et
problèmes de martingales*, LNM 714, Springer 1979, doi:10.1007/BFb0064907, Chapter I, before
Proposition 1.10) if `P(T = S < ∞) = 0` for every predictable time `S`. -/
structure IsTotallyInaccessibleTime [Preorder ι] [OrderBot ι] (𝓕 : Filtration ι m)
    (P : Measure Ω) (T : Ω → WithTop ι) : Prop where
  /-- A totally inaccessible time is a stopping time. -/
  isStoppingTime : IsStoppingTime 𝓕 T
  /-- `T` meets no predictable time at a finite time with positive probability. -/
  measure_eq_zero : ∀ S : Ω → WithTop ι, IsPredictableTime 𝓕 S →
    P {ω | T ω = S ω ∧ T ω ≠ ⊤} = 0

/-- A stopping time `T` is *accessible* for `P` (C. Dellacherie, *Capacités et processus
stochastiques*, Springer 1972, Chapter III; the accessible part in J. Jacod, *Calcul stochastique
et problèmes de martingales*, LNM 714, 1979, before Proposition 1.10) if its graph lies, up to a
`P`-evanescent set, in a countable union of graphs of predictable times. -/
structure IsAccessibleTime [Preorder ι] [OrderBot ι] (𝓕 : Filtration ι m) (P : Measure Ω)
    (T : Ω → WithTop ι) : Prop where
  /-- An accessible time is a stopping time. -/
  isStoppingTime : IsStoppingTime 𝓕 T
  /-- Predictable times whose graphs cover the graph of `T` almost surely. -/
  exists_isPredictableTime : ∃ S : ℕ → Ω → WithTop ι, (∀ n, IsPredictableTime 𝓕 (S n)) ∧
    ∀ᵐ ω ∂P, T ω ≠ ⊤ → ∃ n, S n ω = T ω

section Preorder

variable [Preorder ι] [OrderBot ι] {𝓕 : Filtration ι m} {P : Measure Ω} {T : Ω → WithTop ι}

/-- The time identically `+∞` is predictable: $`[\![0,\infty[\![`$ is everything. -/
theorem isPredictableTime_top : IsPredictableTime 𝓕 (fun _ : Ω ↦ (⊤ : WithTop ι)) := by
  simp only [IsPredictableTime, WithTop.coe_lt_top, ofPred_true]
  exact @MeasurableSet.univ _ 𝓕.predictable

omit [OrderBot ι] in
/-- The restriction $`T_A`$ of a stopping time to `A ∈ 𝓕_T` is a stopping time:
`{T_A ≤ i} = A ∩ {T ≤ i}`. A private copy of Tau Ceti main's `IsStoppingTime.piecewise_top`,
which the pinned Tau Ceti does not have yet, until the next bump. -/
private theorem isStoppingTime_piecewise_top (hT : IsStoppingTime 𝓕 T) {A : Set Ω}
    [DecidablePred (· ∈ A)] (hA : MeasurableSet[hT.measurableSpace] A) :
    IsStoppingTime 𝓕 (A.piecewise T fun _ ↦ ⊤) := by
  intro i
  have he : {ω | A.piecewise T (fun _ ↦ (⊤ : WithTop ι)) ω ≤ i} = A ∩ {ω | T ω ≤ i} := by
    ext ω
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [he]
  exact hA.2 i

/-- If `T_A` is totally inaccessible and `T_{A'ᶜ}` is accessible, with `A ⊆ {T < ∞}`, then
`A \ A'` is `P`-null: on it the predictable times covering `T_{A'ᶜ}` meet `T_A`. -/
private theorem measure_diff_eq_zero {A A' : Set Ω} [DecidablePred (· ∈ A)]
    [DecidablePred (· ∈ A')] (hA : A ⊆ {ω | T ω ≠ ⊤})
    (hi : IsTotallyInaccessibleTime 𝓕 P (A.piecewise T fun _ ↦ ⊤))
    (ha' : IsAccessibleTime 𝓕 P (A'ᶜ.piecewise T fun _ ↦ ⊤)) : P (A \ A') = 0 := by
  obtain ⟨S, hS, hcov⟩ := ha'.exists_isPredictableTime
  have hnull (n : ℕ) : ∀ᵐ ω ∂P, ¬ (A.piecewise T (fun _ ↦ ⊤) ω = S n ω ∧
      A.piecewise T (fun _ ↦ ⊤) ω ≠ ⊤) :=
    measure_eq_zero_iff_ae_notMem.1 (hi.measure_eq_zero _ (hS n))
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hcov, ae_all_iff.2 hnull] with ω hω hn hωd
  obtain ⟨hωA, hωA'⟩ := hωd
  have h₁ : A'ᶜ.piecewise T (fun _ ↦ ⊤) ω = T ω := piecewise_eq_of_mem _ _ _ hωA'
  have h₂ : A.piecewise T (fun _ ↦ ⊤) ω = T ω := piecewise_eq_of_mem _ _ _ hωA
  obtain ⟨n, hn'⟩ := hω (h₁ ▸ hA hωA)
  exact hn n ⟨by rw [h₂, hn', h₁], h₂ ▸ hA hωA⟩

/-- **Uniqueness of the decomposition** (C. Dellacherie, *Capacités et processus stochastiques*,
1972, III T 41, as quoted in J. Jacod, LNM 714, 1979, before Proposition 1.10): two sets
`A, A' ⊆ {T < ∞}` such that `T_A`, `T_{A'}` are totally inaccessible and `T_{Aᶜ}`, `T_{A'ᶜ}`
are accessible are equal up to a `P`-null set. No measurability of `A` or `A'` is needed. -/
theorem ae_eq_of_isTotallyInaccessibleTime_of_isAccessibleTime {A A' : Set Ω}
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ A')] (hA : A ⊆ {ω | T ω ≠ ⊤})
    (hA' : A' ⊆ {ω | T ω ≠ ⊤})
    (hi : IsTotallyInaccessibleTime 𝓕 P (A.piecewise T fun _ ↦ ⊤))
    (ha : IsAccessibleTime 𝓕 P (Aᶜ.piecewise T fun _ ↦ ⊤))
    (hi' : IsTotallyInaccessibleTime 𝓕 P (A'.piecewise T fun _ ↦ ⊤))
    (ha' : IsAccessibleTime 𝓕 P (A'ᶜ.piecewise T fun _ ↦ ⊤)) : A =ᵐ[P] A' :=
  ae_eq_set.2 ⟨measure_diff_eq_zero hA hi ha', measure_diff_eq_zero hA' hi' ha⟩

/-- A stopping time that is both totally inaccessible and accessible is almost surely `+∞`. -/
theorem IsTotallyInaccessibleTime.ae_eq_top_of_isAccessibleTime
    (hi : IsTotallyInaccessibleTime 𝓕 P T) (ha : IsAccessibleTime 𝓕 P T) :
    ∀ᵐ ω ∂P, T ω = ⊤ := by
  obtain ⟨S, hS, hcov⟩ := ha.exists_isPredictableTime
  have hnull (n : ℕ) : ∀ᵐ ω ∂P, ¬ (T ω = S n ω ∧ T ω ≠ ⊤) :=
    measure_eq_zero_iff_ae_notMem.1 (hi.measure_eq_zero _ (hS n))
  filter_upwards [hcov, ae_all_iff.2 hnull] with ω hω hn
  by_contra hT
  obtain ⟨n, hn'⟩ := hω hT
  exact hn n ⟨hn'.symm, hT⟩

end Preorder

section LinearOrder

variable [LinearOrder ι] [OrderBot ι] {𝓕 : Filtration ι m} {P : Measure Ω} {T : Ω → WithTop ι}

/-- A predictable time is accessible: its graph is covered by itself. -/
theorem IsPredictableTime.isAccessibleTime (hT : IsPredictableTime 𝓕 T) :
    IsAccessibleTime 𝓕 P T :=
  ⟨hT.isStoppingTime, fun _ ↦ T, fun _ ↦ hT, Eventually.of_forall fun _ _ ↦ ⟨0, rfl⟩⟩

/-- A predictable time that is totally inaccessible is almost surely `+∞`. -/
theorem IsTotallyInaccessibleTime.ae_eq_top_of_isPredictableTime
    (hi : IsTotallyInaccessibleTime 𝓕 P T) (hT : IsPredictableTime 𝓕 T) :
    ∀ᵐ ω ∂P, T ω = ⊤ :=
  hi.ae_eq_top_of_isAccessibleTime hT.isAccessibleTime

end LinearOrder

section NNReal

variable {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} {T : Ω → WithTop ℝ≥0}

/-- The event `{T < ∞}` is in `𝓕_T`: it is `⋃ n, {T ≤ n}`. -/
theorem IsStoppingTime.measurableSet_ne_top' (hT : IsStoppingTime 𝓕 T) :
    MeasurableSet[hT.measurableSpace] {ω | T ω ≠ ⊤} :=
  hT.measurable (measurableSet_singleton ⊤).compl

/-- The set where `T` is finite and meets one of the times `S n`. -/
private abbrev meetSet (T : Ω → WithTop ℝ≥0) (S : ℕ → Ω → WithTop ℝ≥0) : Set Ω :=
  {ω | T ω ≠ ⊤ ∧ ∃ n, S n ω = T ω}

private theorem measurableSet_meetSet (hT : IsStoppingTime 𝓕 T) {S : ℕ → Ω → WithTop ℝ≥0}
    (hS : ∀ n, IsPredictableTime 𝓕 (S n)) :
    MeasurableSet[hT.measurableSpace] (meetSet T S) := by
  have he : meetSet T S = {ω | T ω ≠ ⊤} ∩ ⋃ n, {ω | T ω = S n ω} := by
    ext ω
    simp only [meetSet, mem_ofPred_eq, mem_inter_iff, mem_iUnion, eq_comm]
  rw [he]
  exact hT.measurableSet_ne_top'.inter (MeasurableSet.iUnion fun n ↦
    hT.measurableSet_eq_stopping_time (hS n).isStoppingTime)

/-- A countable family of predictable times meeting `T` on a set of maximal measure. -/
private theorem exists_forall_measure_meetSet_le (T : Ω → WithTop ℝ≥0)
    (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) :
    ∃ S : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsPredictableTime 𝓕 (S n)) ∧
      ∀ S' : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsPredictableTime 𝓕 (S' n)) →
        P (meetSet T S') ≤ P (meetSet T S) := by
  set V : Set ℝ≥0∞ := (fun S ↦ P (meetSet T S)) '' {S | ∀ n, IsPredictableTime 𝓕 (S n)}
  have hV : V.Nonempty := ⟨_, ⟨fun _ _ ↦ ⊤, fun _ ↦ isPredictableTime_top, rfl⟩⟩
  obtain ⟨u, -, hu, huV⟩ := exists_seq_tendsto_sSup hV (OrderTop.bddAbove V)
  choose S hS hSu using huV
  refine ⟨fun j ↦ S j.unpair.1 j.unpair.2, fun j ↦ hS _ _, fun S' hS' ↦ ?_⟩
  have hle : P (meetSet T S') ≤ sSup V := le_sSup ⟨S', hS', rfl⟩
  refine hle.trans (le_of_tendsto' hu fun k ↦ ?_)
  rw [← hSu k]
  have hsub : meetSet T (S k) ⊆ meetSet T fun j ↦ S j.unpair.1 j.unpair.2 := by
    rintro ω ⟨hω, n, hn⟩
    exact ⟨hω, Nat.pair k n, by simp only [Nat.unpair_pair, hn]⟩
  exact measure_mono hsub

open scoped Classical in
/-- **The decomposition of a stopping time into its totally inaccessible and accessible parts**
(C. Dellacherie, *Capacités et processus stochastiques*, Springer 1972, III T 41, as quoted in
J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714, Springer 1979,
doi:10.1007/BFb0064907, before Proposition 1.10): for a finite measure `P`, every stopping time
`T` has a set `A ∈ 𝓕_T`, `A ⊆ {T < ∞}`, such that `T_A` is totally inaccessible and the graph of
`T_{Aᶜ}` is contained in a countable union of graphs of predictable times, at every `ω`.

No usual condition is assumed. The proof is an exhaustion (see the module docstring). -/
theorem IsStoppingTime.exists_totallyInaccessible_accessible [IsFiniteMeasure P]
    (hT : IsStoppingTime 𝓕 T) :
    ∃ A : Set Ω, MeasurableSet[hT.measurableSpace] A ∧ A ⊆ {ω | T ω ≠ ⊤} ∧
      IsTotallyInaccessibleTime 𝓕 P (A.piecewise T fun _ ↦ ⊤) ∧
      ∃ S : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsPredictableTime 𝓕 (S n)) ∧
        ∀ ω ∉ A, T ω ≠ ⊤ → ∃ n, S n ω = T ω := by
  obtain ⟨S, hS, hmax⟩ := exists_forall_measure_meetSet_le T 𝓕 P
  have hB := measurableSet_meetSet hT hS
  -- `A` is kept opaque, so that `T_A` uses the classical decidability of the statement.
  obtain ⟨A, hA_def⟩ : ∃ A, A = {ω | T ω ≠ ⊤} \ meetSet T S := ⟨_, rfl⟩
  have hmem (ω : Ω) : ω ∈ A ↔ T ω ≠ ⊤ ∧ ω ∉ meetSet T S := by rw [hA_def]; rfl
  have hA : MeasurableSet[hT.measurableSpace] A := hA_def ▸ hT.measurableSet_ne_top'.diff hB
  refine ⟨A, hA, fun ω hω ↦ ((hmem ω).1 hω).1,
    ⟨isStoppingTime_piecewise_top hT hA, fun R hR ↦ ?_⟩, S, hS, ?_⟩
  · -- `{T_A = R < ∞}` is `A ∩ {T = R}`; adding `R` to the maximal family shows it is null.
    have hC : {ω | A.piecewise T (fun _ ↦ ⊤) ω = R ω ∧ A.piecewise T (fun _ ↦ ⊤) ω ≠ ⊤} =
        A ∩ {ω | T ω = R ω} := by
      ext ω
      by_cases hω : ω ∈ A
      · simp only [mem_ofPred_eq, piecewise_eq_of_mem _ _ _ hω, mem_inter_iff, hω, true_and]
        exact ⟨And.left, fun h ↦ ⟨h, ((hmem ω).1 hω).1⟩⟩
      · simp [hω]
    rw [hC]
    let S' : ℕ → Ω → WithTop ℝ≥0 := fun n ↦ match n with
      | 0 => R
      | k + 1 => S k
    have hS' : ∀ n, IsPredictableTime 𝓕 (S' n) := by
      rintro (_ | n)
      exacts [hR, hS n]
    have hsub : meetSet T S ∪ A ∩ {ω | T ω = R ω} ⊆ meetSet T S' := by
      rintro ω (⟨hω, n, hn⟩ | ⟨hωA, hωR⟩)
      · exact ⟨hω, n + 1, hn⟩
      · exact ⟨((hmem ω).1 hωA).1, 0, hωR.symm⟩
    have hdisj : Disjoint (meetSet T S) (A ∩ {ω | T ω = R ω}) :=
      disjoint_left.2 fun ω hω hω' ↦ ((hmem ω).1 hω'.1).2 hω
    have h := (measure_union' hdisj (hT.measurableSpace_le _ hB)).symm.trans_le
      ((measure_mono hsub).trans (hmax S' hS'))
    exact le_antisymm (ENNReal.le_of_add_le_add_left (measure_ne_top _ _)
      (by simpa only [add_zero] using h)) bot_le
  · intro ω hω hTω
    by_contra h
    exact hω ((hmem ω).2 ⟨hTω, fun hm ↦ h hm.2⟩)

open scoped Classical in
/-- **The decomposition** (Dellacherie III T 41, quoted in Jacod 1979 before Proposition 1.10),
with `IsAccessibleTime`: for a finite measure, every stopping time `T` has a set `A ∈ 𝓕_T`,
`A ⊆ {T < ∞}`, with `T_A` totally inaccessible and `T_{Aᶜ}` accessible. Such an `A` is unique up
to a null set, `ae_eq_of_isTotallyInaccessibleTime_of_isAccessibleTime`. -/
theorem IsStoppingTime.exists_isTotallyInaccessibleTime_isAccessibleTime [IsFiniteMeasure P]
    (hT : IsStoppingTime 𝓕 T) :
    ∃ A : Set Ω, MeasurableSet[hT.measurableSpace] A ∧ A ⊆ {ω | T ω ≠ ⊤} ∧
      IsTotallyInaccessibleTime 𝓕 P (A.piecewise T fun _ ↦ ⊤) ∧
      IsAccessibleTime 𝓕 P (Aᶜ.piecewise T fun _ ↦ ⊤) := by
  obtain ⟨A, hA, hAT, hi, S, hS, hcov⟩ := hT.exists_totallyInaccessible_accessible (P := P)
  refine ⟨A, hA, hAT, hi, isStoppingTime_piecewise_top hT hA.compl, S, hS,
    Eventually.of_forall fun ω hω ↦ ?_⟩
  by_cases hωA : ω ∈ Aᶜ
  · rw [piecewise_eq_of_mem _ _ _ hωA] at hω ⊢
    exact hcov ω hωA hω
  · exact absurd (piecewise_eq_of_notMem _ _ _ hωA) hω

end NNReal

end MeasureTheory
