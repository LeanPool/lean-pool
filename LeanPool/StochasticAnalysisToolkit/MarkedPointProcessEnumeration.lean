/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessIntensity

/-!
# Listing selected marked points in increasing order

Let `τᵢ` be countably many random times with marks `ζᵢ`, given in no particular order, and let `sᵢ`
be the event that the point `i` is selected. This file lists the selected points in increasing
order. This merges several point processes, and it removes some of their points.

## Main definitions and results

* `enumTime`, `enumMark`: the selected points, in increasing order.
* `IsAdaptedFamily`: the points and their selection are observable for a filtration.
* `IsAdaptedFamily.measurableSet_enumTime_le`: the times of the list are stopping times.
* `tsum_enumPoint`: a sum over the list is the sum over the selected points.
* `IsAdaptedFamily.hasPredictableIntensity`: the predictable intensity of the list.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory.MarkedPointProcess

variable {Ω E : Type*}

/-- The point `i` is a first selected point after the time `a`. -/
def IsNextPoint (τ : ℕ → Ω → ℝ≥0∞) (s : ℕ → Set Ω) (a : ℝ≥0∞) (ω : Ω) (i : ℕ) : Prop :=
  ω ∈ s i ∧ a < τ i ω ∧ τ i ω < ⊤ ∧ ∀ j, ω ∈ s j → a < τ j ω → τ i ω ≤ τ j ω

open Classical in
/-- The first selected point after the time `a`. Its time is `∞` if there is none. -/
noncomputable def nextPoint (τ : ℕ → Ω → ℝ≥0∞) (ζ : ℕ → Ω → E) (s : ℕ → Set Ω)
    (a : ℝ≥0∞) (ω : Ω) : ℝ≥0∞ × E :=
  if h : ∃ i, IsNextPoint τ s a ω i then (τ (Nat.find h) ω, ζ (Nat.find h) ω)
  else (⊤, ζ 0 ω)

/-- The selected points, listed in increasing order. -/
noncomputable def enumPoint (τ : ℕ → Ω → ℝ≥0∞) (ζ : ℕ → Ω → E) (s : ℕ → Set Ω) :
    ℕ → Ω → ℝ≥0∞ × E
  | 0, ω => nextPoint τ ζ s 0 ω
  | n + 1, ω => nextPoint τ ζ s (enumPoint τ ζ s n ω).1 ω

/-- The times of the selected points, listed in increasing order. -/
noncomputable def enumTime (τ : ℕ → Ω → ℝ≥0∞) (ζ : ℕ → Ω → E) (s : ℕ → Set Ω)
    (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  (enumPoint τ ζ s n ω).1

/-- The marks of the selected points, listed in the order of the times. -/
noncomputable def enumMark (τ : ℕ → Ω → ℝ≥0∞) (ζ : ℕ → Ω → E) (s : ℕ → Set Ω)
    (n : ℕ) (ω : Ω) : E :=
  (enumPoint τ ζ s n ω).2

section Path

variable {τ : ℕ → Ω → ℝ≥0∞} {ζ : ℕ → Ω → E} {s : ℕ → Set Ω}

theorem nextPoint_eq {a : ℝ≥0∞} {ω : Ω} {i : ℕ} (h : IsNextPoint τ s a ω i)
    (h' : ∀ j < i, ¬ IsNextPoint τ s a ω j) : nextPoint τ ζ s a ω = (τ i ω, ζ i ω) := by
  classical
  have hex : ∃ i, IsNextPoint τ s a ω i := ⟨i, h⟩
  have e : Nat.find hex = i := (Nat.find_eq_iff hex).2 ⟨h, h'⟩
  rw [nextPoint, dite_eq_left hex, e]

theorem exists_nextPoint_eq {a : ℝ≥0∞} {ω : Ω} (h : (nextPoint τ ζ s a ω).1 ≠ ⊤) :
    ∃ i, IsNextPoint τ s a ω i ∧ (∀ j < i, ¬ IsNextPoint τ s a ω j) ∧
      nextPoint τ ζ s a ω = (τ i ω, ζ i ω) := by
  classical
  by_cases hex : ∃ i, IsNextPoint τ s a ω i
  · exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj,
      nextPoint_eq (Nat.find_spec hex) fun j hj => Nat.find_min hex hj⟩
  · exact absurd (by rw [nextPoint, dite_eq_right hex]) h

theorem lt_nextPoint (a : ℝ≥0∞) (ω : Ω) :
    a < (nextPoint τ ζ s a ω).1 ∨ (nextPoint τ ζ s a ω).1 = ⊤ := by
  by_cases h : (nextPoint τ ζ s a ω).1 = ⊤
  · exact .inr h
  · obtain ⟨i, hi, -, e⟩ := exists_nextPoint_eq h
    rw [e]
    exact .inl hi.2.1

theorem enumTime_pos (n : ℕ) (ω : Ω) : 0 < enumTime τ ζ s n ω := by
  cases n with
  | zero => exact (lt_nextPoint 0 ω).elim id fun h => by simp [enumTime, enumPoint, h]
  | succ n =>
    exact (lt_nextPoint (enumPoint τ ζ s n ω).1 ω).elim bot_le.trans_lt fun h => by
      simp [enumTime, enumPoint, h]

theorem enumTime_increasing (n : ℕ) (ω : Ω) :
    enumTime τ ζ s n ω < enumTime τ ζ s (n + 1) ω ∨ enumTime τ ζ s (n + 1) ω = ⊤ :=
  lt_nextPoint _ ω

/-- A finite time of the list is the time of a selected point. -/
theorem exists_enumPoint_eq {n : ℕ} {ω : Ω} (h : enumTime τ ζ s n ω ≠ ⊤) :
    ∃ i, ω ∈ s i ∧ enumTime τ ζ s n ω = τ i ω ∧ enumMark τ ζ s n ω = ζ i ω := by
  cases n with
  | zero =>
    obtain ⟨i, hi, -, e⟩ := exists_nextPoint_eq h
    exact ⟨i, hi.1, congrArg Prod.fst e, congrArg Prod.snd e⟩
  | succ n =>
    obtain ⟨i, hi, -, e⟩ := exists_nextPoint_eq h
    exact ⟨i, hi.1, congrArg Prod.fst e, congrArg Prod.snd e⟩

theorem enumTime_lt {ω : Ω} {n m : ℕ} (hnm : n < m) (hm : enumTime τ ζ s m ω ≠ ⊤) :
    enumTime τ ζ s n ω < enumTime τ ζ s m ω := by
  have hmono : Monotone fun n => enumTime τ ζ s n ω :=
    monotone_nat_of_le_succ fun n => (enumTime_increasing n ω).elim le_of_lt fun h => h ▸ le_top
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  exact (hmono (Nat.lt_succ_iff.1 hnm)).trans_lt ((enumTime_increasing m ω).resolve_right hm)

/-- The first selected point after the time `a` is not later than a selected point `i` after `a`, if
finitely many selected points are not later than `i`. -/
theorem nextPoint_le {ω : Ω} {a : ℝ≥0∞} {i : ℕ} (hfin : {j | ω ∈ s j ∧ τ j ω ≤ τ i ω}.Finite)
    (hi : ω ∈ s i) (ha : a < τ i ω) (ht : τ i ω ≠ ⊤) : (nextPoint τ ζ s a ω).1 ≤ τ i ω := by
  classical
  have hF : ({j | ω ∈ s j ∧ τ j ω ≤ τ i ω} ∩ {j | a < τ j ω}).Finite := hfin.inter_of_left _
  obtain ⟨j, ⟨⟨h1, h2⟩, h3⟩, hj⟩ := hF.exists_minimalFor (fun j => τ j ω) _ ⟨i, ⟨hi, le_rfl⟩, ha⟩
  have hn : IsNextPoint τ s a ω j := by
    refine ⟨h1, h3, h2.trans_lt (lt_top_iff_ne_top.2 ht), fun k hk hak => ?_⟩
    by_contra hcon
    push Not at hcon
    exact absurd (hj ⟨⟨hk, hcon.le.trans h2⟩, hak⟩ hcon.le) (not_le.2 hcon)
  have hex : ∃ i, IsNextPoint τ s a ω i := ⟨j, hn⟩
  rw [nextPoint, dite_eq_left hex]
  exact (Nat.find_spec hex).2.2.2 i hi ha

/-- A selected point with a finite time is in the list, if finitely many selected points are not
later. -/
theorem exists_enumTime_eq {ω : Ω} {i : ℕ} (hfin : {j | ω ∈ s j ∧ τ j ω ≤ τ i ω}.Finite)
    (hpos : 0 < τ i ω) (hi : ω ∈ s i) (ht : τ i ω ≠ ⊤) :
    ∃ n, enumTime τ ζ s n ω = τ i ω := by
  by_contra hcon
  push Not at hcon
  have hlt : ∀ n, enumTime τ ζ s n ω < τ i ω := by
    intro n
    induction n with
    | zero => exact lt_of_le_of_ne (nextPoint_le hfin hi hpos ht) (hcon 0)
    | succ n ih => exact lt_of_le_of_ne (nextPoint_le hfin hi ih ht) (hcon (n + 1))
  have hne : ∀ n, enumTime τ ζ s n ω ≠ ⊤ := fun n => (hlt n).ne_top
  choose f hf1 hf2 hf3 using fun n => exists_enumPoint_eq (hne n)
  have hinj : Function.Injective f := fun n m hnm => by
    have e : enumTime τ ζ s n ω = enumTime τ ζ s m ω := by rw [hf2, hf2, hnm]
    rcases lt_trichotomy n m with h | h | h
    · exact absurd e (enumTime_lt h (hne m)).ne
    · exact h
    · exact absurd e (enumTime_lt h (hne n)).ne'
  exact Set.infinite_range_of_injective hinj (hfin.subset (range_subset_iff.2 fun n =>
    ⟨hf1 n, hf2 n ▸ (hlt n).le⟩))

open Classical in
/-- **A sum over the list** is the sum over the selected points. The points up to the time `t` must
be distinct, and finitely many of them come before a given one. They may accumulate at a finite
time. -/
theorem tsum_enumPoint {ω : Ω} {t : ℝ≥0∞} (ht : t ≠ ⊤) (hpos : ∀ i, 0 < τ i ω)
    (hfin : ∀ i, ω ∈ s i → τ i ω ≤ t → {j | ω ∈ s j ∧ τ j ω ≤ τ i ω}.Finite)
    (hinj : ∀ i j, ω ∈ s i → ω ∈ s j → τ i ω ≤ t → τ i ω = τ j ω → i = j)
    {M : Type*} [AddCommMonoid M] [TopologicalSpace M] (F : ℝ≥0∞ → E → M) :
    ∑' n, (if enumTime τ ζ s n ω ≤ t then F (enumTime τ ζ s n ω) (enumMark τ ζ s n ω) else 0) =
      ∑' i, (if τ i ω ≤ t then if ω ∈ s i then F (τ i ω) (ζ i ω) else 0 else 0) := by
  symm
  have key : ∀ i, τ i ω ≤ t → ω ∈ s i → ∃ n, enumTime τ ζ s n ω = τ i ω ∧
      enumMark τ ζ s n ω = ζ i ω := fun i h1 h2 => by
    have hi := ne_top_of_le_ne_top ht h1
    obtain ⟨n, hn⟩ := exists_enumTime_eq (ζ := ζ) (hfin i h2 h1) (hpos i) h2 hi
    obtain ⟨j, h3, hj, hj'⟩ := exists_enumPoint_eq (n := n) (ζ := ζ) (hn ▸ hi)
    exact ⟨n, hn, by rw [hj', hinj i j h2 h3 h1 (hn.symm.trans hj)]⟩
  have hsupp : ∀ i, (if τ i ω ≤ t then if ω ∈ s i then F (τ i ω) (ζ i ω) else 0 else 0) ≠ 0 →
      τ i ω ≤ t ∧ ω ∈ s i := fun i hi => by
    split_ifs at hi with h1 h2
    exacts [⟨h1, h2⟩, absurd rfl hi, absurd rfl hi]
  choose! f hf hf' using key
  refine (tsum_eq_tsum_of_ne_zero_bij (fun i => f i.val) (fun i j hij => Subtype.ext ?_) ?_ ?_).symm
  · obtain ⟨h1, h2⟩ := hsupp i.val i.property
    obtain ⟨h3, h4⟩ := hsupp j.val j.property
    exact hinj _ _ h2 h4 h1
      (by rw [← hf _ h1 h2, ← hf _ h3 h4]; exact congrArg (enumTime τ ζ s · ω) hij)
  · intro n hn
    rw [Function.mem_support] at hn
    have h1 : enumTime τ ζ s n ω ≤ t := by
      by_contra h
      exact hn (ite_eq_right h)
    have h1' := ne_top_of_le_ne_top ht h1
    obtain ⟨i, hi, e, e'⟩ := exists_enumPoint_eq h1'
    rw [ite_eq_left h1, e, e'] at hn
    have h2 : τ i ω ≤ t := e ▸ h1
    refine ⟨⟨i, ?_⟩, ?_⟩
    · rw [Function.mem_support, ite_eq_left h2, ite_eq_left hi]
      exact hn
    · have e2 := hf i h2 hi
      change f i = n
      rcases lt_trichotomy (f i) n with h | h | h
      · exact absurd (e2.trans e.symm) (enumTime_lt h h1').ne
      · exact h
      · exact absurd (e2.trans e.symm)
          (enumTime_lt h (by rw [e2]; exact ne_top_of_le_ne_top ht h2)).ne'
  · rintro ⟨i, hi⟩
    obtain ⟨h1, h2⟩ := hsupp i hi
    simp only [hf i h1 h2, hf' i h1 h2, h1, h2, ite_true]

end Path

section Adapted

variable {mΩ : MeasurableSpace Ω} [MeasurableSpace E]

/-- The points `(τᵢ, ζᵢ)` and their selection are observable for the filtration `𝓕`. -/
structure IsAdaptedFamily (𝓕 : Filtration ℝ≥0∞ mΩ) (τ : ℕ → Ω → ℝ≥0∞) (ζ : ℕ → Ω → E)
    (s : ℕ → Set Ω) : Prop where
  /-- the times are stopping times -/
  time : ∀ i t, MeasurableSet[𝓕 t] {ω | τ i ω ≤ t}
  /-- the marks are known when the points occur -/
  mark : ∀ i t A, t ≠ ⊤ → MeasurableSet A → MeasurableSet[𝓕 t] {ω | τ i ω ≤ t ∧ ζ i ω ∈ A}
  /-- the selection is known when the points occur -/
  sel : ∀ i t, t ≠ ⊤ → MeasurableSet[𝓕 t] {ω | τ i ω ≤ t ∧ ω ∈ s i}

/-- The events `{f < g ≤ t}` for two stopping times. -/
theorem measurableSet_lt_le {𝓕 : Filtration ℝ≥0∞ mΩ} {f g : Ω → ℝ≥0∞}
    (hf : ∀ t, MeasurableSet[𝓕 t] {ω | f ω ≤ t}) (hg : ∀ t, MeasurableSet[𝓕 t] {ω | g ω ≤ t})
    (t : ℝ≥0∞) : MeasurableSet[𝓕 t] {ω | f ω < g ω ∧ g ω ≤ t} := by
  have key : ∀ {h : Ω → ℝ≥0∞}, (∀ t, MeasurableSet[𝓕 t] {ω | h ω ≤ t}) →
      Measurable[𝓕 t] fun ω => min (h ω) t := fun {h} hh => by
    let m : MeasurableSpace Ω := 𝓕 t
    refine measurable_of_Iic fun a => ?_
    by_cases hta : t ≤ a
    · convert @MeasurableSet.univ _ (𝓕 t) using 1
      ext ω
      simp [hta]
    · convert 𝓕.mono (not_le.1 hta).le _ (hh a) using 1
      ext ω
      simp [hta]
  have e : {ω | f ω < g ω ∧ g ω ≤ t} = {ω | min (f ω) t < min (g ω) t} ∩ {ω | g ω ≤ t} := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff]
    refine and_congr_left fun h => ?_
    rw [min_eq_left h, min_lt_iff]
    exact ⟨.inl, fun h' => h'.elim id fun h'' => absurd h (not_le.2 h'')⟩
  rw [e]
  exact (@measurableSet_lt _ _ _ _ _ (𝓕 t) _ _ _ _ _ (key hf) (key hg)).inter (hg t)

namespace IsAdaptedFamily

variable {𝓕 : Filtration ℝ≥0∞ mΩ} {τ : ℕ → Ω → ℝ≥0∞} {ζ : ℕ → Ω → E} {s : ℕ → Set Ω}
  (H : IsAdaptedFamily 𝓕 τ ζ s)

include H

theorem measurableSet_isNextPoint {a : Ω → ℝ≥0∞} (ha : ∀ t, MeasurableSet[𝓕 t] {ω | a ω ≤ t})
    (i : ℕ) {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    MeasurableSet[𝓕 t] {ω | IsNextPoint τ s (a ω) ω i ∧ τ i ω ≤ t} := by
  have e : {ω | IsNextPoint τ s (a ω) ω i ∧ τ i ω ≤ t} =
      ({ω | τ i ω ≤ t ∧ ω ∈ s i} ∩ {ω | a ω < τ i ω ∧ τ i ω ≤ t}) \
        ⋃ j, ({ω | τ j ω ≤ t ∧ ω ∈ s j} ∩ {ω | a ω < τ j ω ∧ τ j ω ≤ t}) ∩
          {ω | τ j ω < τ i ω ∧ τ i ω ≤ t} := by
    ext ω
    simp only [IsNextPoint, mem_ofPred_eq, Set.mem_sdiff, mem_inter_iff, mem_iUnion, not_exists,
      not_and]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
      exact ⟨⟨⟨h5, h1⟩, h2, h5⟩, fun j h6 h7 _ => (h4 j h6.1.2 h6.2.1).not_gt h7⟩
    · rintro ⟨⟨⟨h5, h1⟩, h2, -⟩, h4⟩
      refine ⟨⟨h1, h2, h5.trans_lt (lt_top_iff_ne_top.2 ht), fun j hj hj' => ?_⟩, h5⟩
      by_contra hcon
      push Not at hcon
      exact h4 j ⟨⟨hcon.le.trans h5, hj⟩, hj', hcon.le.trans h5⟩ hcon h5
  rw [e]
  exact ((H.sel i t ht).inter (measurableSet_lt_le ha (H.time i) t)).diff
    (MeasurableSet.iUnion fun j => ((H.sel j t ht).inter
      (measurableSet_lt_le ha (H.time j) t)).inter (measurableSet_lt_le (H.time j) (H.time i) t))

theorem measurableSet_nextPoint {a : Ω → ℝ≥0∞} (ha : ∀ t, MeasurableSet[𝓕 t] {ω | a ω ≤ t})
    {t : ℝ≥0∞} (ht : t ≠ ⊤) {A : Set E} (hA : MeasurableSet A) :
    MeasurableSet[𝓕 t]
      {ω | (nextPoint τ ζ s (a ω) ω).1 ≤ t ∧ (nextPoint τ ζ s (a ω) ω).2 ∈ A} := by
  have e : {ω | (nextPoint τ ζ s (a ω) ω).1 ≤ t ∧ (nextPoint τ ζ s (a ω) ω).2 ∈ A} =
      ⋃ i, ({ω | IsNextPoint τ s (a ω) ω i ∧ τ i ω ≤ t} \
        ⋃ j ∈ Finset.range i, {ω | IsNextPoint τ s (a ω) ω j ∧ τ j ω ≤ t}) ∩
          {ω | τ i ω ≤ t ∧ ζ i ω ∈ A} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, Set.mem_sdiff, Finset.mem_range,
      not_exists, not_and, exists_prop]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨i, hi, hi', e⟩ := exists_nextPoint_eq (ne_top_of_le_ne_top ht h1)
      rw [e] at h1 h2
      exact ⟨i, ⟨⟨hi, h1⟩, fun j hj h => absurd h (hi' j hj)⟩, h1, h2⟩
    · rintro ⟨i, ⟨⟨hi, h1⟩, h3⟩, -, h2⟩
      rw [nextPoint_eq hi fun j hj h => h3 j hj h ((h.2.2.2 i hi.1 hi.2.1).trans h1)]
      exact ⟨h1, h2⟩
  rw [e]
  exact MeasurableSet.iUnion fun i => ((H.measurableSet_isNextPoint ha i ht).diff
    (Finset.measurableSet_biUnion _ fun j _ => H.measurableSet_isNextPoint ha j ht)).inter
      (H.mark i t A ht hA)

/-- **The times of the list are stopping times.** -/
theorem measurableSet_enumTime_le (n : ℕ) (t : ℝ≥0∞) :
    MeasurableSet[𝓕 t] {ω | enumTime τ ζ s n ω ≤ t} := by
  have key : ∀ {a : Ω → ℝ≥0∞}, (∀ t, MeasurableSet[𝓕 t] {ω | a ω ≤ t}) → ∀ t,
      MeasurableSet[𝓕 t] {ω | (nextPoint τ ζ s (a ω) ω).1 ≤ t} := fun {a} ha t => by
    rcases eq_or_ne t ⊤ with rfl | ht
    · simp
    · simpa using H.measurableSet_nextPoint ha ht MeasurableSet.univ
  induction n generalizing t with
  | zero => exact key (a := fun _ => 0) (fun t => by simp) t
  | succ n ih => exact key ih t

/-- The marks of the list are known when the points occur. -/
theorem measurableSet_enumMark (n : ℕ) (t : ℝ≥0∞) (A : Set E) (ht : t ≠ ⊤) (hA : MeasurableSet A) :
    MeasurableSet[𝓕 t] {ω | enumTime τ ζ s n ω ≤ t ∧ enumMark τ ζ s n ω ∈ A} := by
  cases n with
  | zero => exact H.measurableSet_nextPoint (a := fun _ => 0) (fun t => by simp) ht hA
  | succ n => exact H.measurableSet_nextPoint (H.measurableSet_enumTime_le n) ht hA

/-- **The intensity of the list.** Let `λ` be predictable. If the sums of the predictable functions
over the selected points up to the time `r` have the means given by `λ`, then the list has the
predictable intensity `λ` on `[0, r]`. -/
theorem hasPredictableIntensity {P : Measure Ω} {ν : Measure E} {lam : (ℝ≥0∞ × Ω) × E → ℝ≥0} {r : ℝ}
    (hpos : ∀ i ω, 0 < τ i ω) (hlam : Measurable[predictableMark 𝓕] lam)
    (hfin : ∀ᵐ ω ∂P, ∀ i, ω ∈ s i → τ i ω ≤ ENNReal.ofReal r →
      {j | ω ∈ s j ∧ τ j ω ≤ τ i ω}.Finite)
    (hinj : ∀ᵐ ω ∂P, ∀ i j, ω ∈ s i → ω ∈ s j → τ i ω ≤ ENNReal.ofReal r → τ i ω = τ j ω → i = j)
    (hint : ∀ G : (ℝ≥0∞ × Ω) × E → ℝ≥0∞, Measurable[predictableMark 𝓕] G →
      ∫⁻ ω, ∑' i, (if τ i ω ≤ ENNReal.ofReal r then
          (s i).indicator (fun ω => G ((τ i ω, ω), ζ i ω)) ω else 0) ∂P =
        ∫⁻ ω, ∫⁻ q, G ((ENNReal.ofReal q.1, ω), q.2) * lam ((ENNReal.ofReal q.1, ω), q.2)
          ∂((volume.restrict (Ioc 0 r)).prod ν) ∂P) :
    HasPredictableIntensity P 𝓕 (enumTime τ ζ s) (enumMark τ ζ s) ν lam r := by
  classical
  refine ⟨enumTime_pos, enumTime_increasing, H.measurableSet_enumTime_le, H.measurableSet_enumMark,
    hlam, fun G hG => ?_⟩
  rw [← hint G hG]
  refine lintegral_congr_ae ?_
  filter_upwards [hfin, hinj] with ω h1 h2
  refine (tsum_enumPoint ENNReal.ofReal_ne_top (hpos · ω) h1 h2 fun t z => G ((t, ω), z)).trans ?_
  exact tsum_congr fun i => by simp only [indicator_apply]

end IsAdaptedFamily

end Adapted

end ProbabilityTheory.MarkedPointProcess
