/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.UnitInterval
public import LeanPool.TopologyByExample.Theorems.Connectedness
public import LeanPool.TopologyByExample.Theorems.Disconnectedness
public import LeanPool.TopologyByExample.Theorems.GridProperties
public import LeanPool.TopologyByExample.Theorems.Paracompactness

/-!
# The Khalimsky sequence interval

This file constructs `TopologyByExample.KhalimskySequenceInterval`, a ZFC example of a `T₀`,
connected, scattered, paracompact (hence countably metacompact) space that is neither compact,
nor normal, nor strongly connected.

Let `Σ` be the set of all convergent sequences in `I = [0, 1]`, and let `M = Σ × Option ℕ` be the
disjoint union of one-point compactifications of `ℕ`, indexed by `Σ`, with the canonical map
`fM : M → I` sending `(σ, some n)` to `σ n` and `(σ, none)` to `lim σ`. The carrier is the
disjoint union of:

* a top copy of `I`: `top t` (`t ∈ I`),
* a copy of `M`: `seq σ i` (`σ ∈ Σ`, `i : Option ℕ`), and
* a double-ended Khalimsky line `ℤ` for each point of `M`: `line σ i k` (`k ∈ ℤ`).

A set `U` is open if:
1. on each line `L(σ, i)`, every odd point `2k + 1 ∈ U` forces its even neighbours `2k, 2k + 2 ∈ U`;
2. `top t ∈ U` forces a right tail `k ≥ 2K` of `L(σ, i)` to lie in `U` for every `(σ, i)` with
   `fM σ i = t`;
3. `seq σ i ∈ U` forces a left tail `k ≤ -2K` of `L(σ, i)` to lie in `U`;
4. `seq σ none ∈ U` forces `seq σ (some n) ∈ U` for all sufficiently large `n`.

The projection to `I` sending `top t ↦ t` and both `seq σ i` and `line σ i k` to `fM σ i` is
continuous and surjective, so the space is not strongly connected. Because each line is connected
and `fM : M → I` is a sequential quotient onto the connected space `I`, the space is connected.
Refining any open cover by right tails around `top t`, left tails around `seq σ i`, and finitely
many Khalimsky basic open sets on the middle of each line gives a locally finite open refinement,
proving paracompactness.

## Main statements

* `TopologyByExample.KhalimskySequenceInterval.scatteredSpace`
* `TopologyByExample.KhalimskySequenceInterval.preconnectedSpace`
* `TopologyByExample.KhalimskySequenceInterval.paracompactSpace`
* `TopologyByExample.KhalimskySequenceInterval.not_stronglyConnectedSpace`
* `TopologyByExample.KhalimskySequenceInterval.not_normalSpace`

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

/-- A convergent sequence in `[0, 1]` together with its limit. -/
structure ConvergentUnitSeq : Type where
  /-- The terms of the sequence. -/
  seq : ℕ → unitInterval
  /-- The limit of the sequence in `[0, 1]`. -/
  lim : unitInterval
  /-- Convergence of `seq` to `lim`. -/
  tendsto : Tendsto seq atTop (𝓝 lim)

/-- The canonical projection from `ConvergentUnitSeq × Option ℕ` to `[0, 1]`. -/
def ConvergentUnitSeq.eval (σ : ConvergentUnitSeq) : Option ℕ → unitInterval
  | some n => σ.seq n
  | none => σ.lim

/-- The carrier of the Khalimsky sequence interval. -/
inductive KhalimskySequenceInterval : Type
  | top (t : unitInterval)
  | seq (σ : ConvergentUnitSeq) (i : Option ℕ)
  | line (σ : ConvergentUnitSeq) (i : Option ℕ) (k : ℤ)

namespace KhalimskySequenceInterval

/-- Open sets of `KhalimskySequenceInterval`: Khalimsky-open on each `ℤ`-line, containing right
tails of all lines in the fibre at each `top t`, left tails at each `seq σ i`, and sequence tails
at each `seq σ none`. -/
instance instTopologicalSpace : TopologicalSpace KhalimskySequenceInterval where
  IsOpen U :=
    (∀ σ i (k : ℤ), line σ i (2 * k + 1) ∈ U →
      line σ i (2 * k) ∈ U ∧ line σ i (2 * k + 2) ∈ U) ∧
    (∀ t, top t ∈ U → ∀ σ i, σ.eval i = t →
      ∃ K : ℕ, ∀ k : ℤ, (2 * (K : ℤ)) ≤ k → line σ i k ∈ U) ∧
    (∀ σ i, seq σ i ∈ U →
      ∃ K : ℕ, ∀ k : ℤ, k ≤ -(2 * (K : ℤ)) → line σ i k ∈ U) ∧
    (∀ σ, seq σ none ∈ U →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → seq σ (some n) ∈ U)
  isOpen_univ :=
    ⟨fun _ _ _ _ ↦ ⟨mem_univ _, mem_univ _⟩,
     fun _ _ _ _ _ ↦ ⟨0, fun _ _ ↦ mem_univ _⟩,
     fun _ _ _ ↦ ⟨0, fun _ _ ↦ mem_univ _⟩,
     fun _ _ ↦ ⟨0, fun _ _ ↦ mem_univ _⟩⟩
  isOpen_inter U₁ U₂ h₁ h₂ :=
    ⟨fun σ i k hk ↦
      ⟨⟨(h₁.1 σ i k hk.1).1, (h₂.1 σ i k hk.2).1⟩,
       ⟨(h₁.1 σ i k hk.1).2, (h₂.1 σ i k hk.2).2⟩⟩,
     fun t ht σ i hfeq ↦ by
       obtain ⟨K₁, hK₁⟩ := h₁.2.1 t ht.1 σ i hfeq
       obtain ⟨K₂, hK₂⟩ := h₂.2.1 t ht.2 σ i hfeq
       refine ⟨max K₁ K₂, fun k hk ↦ ⟨hK₁ k ?_, hK₂ k ?_⟩⟩ <;> omega,
     fun σ i hi ↦ by
       obtain ⟨K₁, hK₁⟩ := h₁.2.2.1 σ i hi.1
       obtain ⟨K₂, hK₂⟩ := h₂.2.2.1 σ i hi.2
       refine ⟨max K₁ K₂, fun k hk ↦ ⟨hK₁ k ?_, hK₂ k ?_⟩⟩ <;> omega,
     fun σ hσ ↦ by
       obtain ⟨N₁, hN₁⟩ := h₁.2.2.2 σ hσ.1
       obtain ⟨N₂, hN₂⟩ := h₂.2.2.2 σ hσ.2
       refine ⟨max N₁ N₂, fun n hn ↦ ⟨hN₁ n ?_, hN₂ n ?_⟩⟩ <;> omega⟩
  isOpen_sUnion S hS :=
    ⟨fun σ i k ⟨U, hUS, hkU⟩ ↦
      ⟨⟨U, hUS, ((hS U hUS).1 σ i k hkU).1⟩, ⟨U, hUS, ((hS U hUS).1 σ i k hkU).2⟩⟩,
     fun t ⟨U, hUS, htU⟩ σ i hfeq ↦ by
       obtain ⟨K, hK⟩ := (hS U hUS).2.1 t htU σ i hfeq
       exact ⟨K, fun k hk ↦ ⟨U, hUS, hK k hk⟩⟩,
     fun σ i ⟨U, hUS, hiU⟩ ↦ by
       obtain ⟨K, hK⟩ := (hS U hUS).2.2.1 σ i hiU
       exact ⟨K, fun k hk ↦ ⟨U, hUS, hK k hk⟩⟩,
     fun σ ⟨U, hUS, hσU⟩ ↦ by
       obtain ⟨N, hN⟩ := (hS U hUS).2.2.2 σ hσU
       exact ⟨N, fun n hn ↦ ⟨U, hUS, hN n hn⟩⟩⟩

theorem isOpen_iff {U : Set KhalimskySequenceInterval} :
    IsOpen U ↔
      (∀ σ i (k : ℤ), line σ i (2 * k + 1) ∈ U →
        line σ i (2 * k) ∈ U ∧ line σ i (2 * k + 2) ∈ U) ∧
      (∀ t, top t ∈ U → ∀ σ i, σ.eval i = t →
        ∃ K : ℕ, ∀ k : ℤ, (2 * (K : ℤ)) ≤ k → line σ i k ∈ U) ∧
      (∀ σ i, seq σ i ∈ U →
        ∃ K : ℕ, ∀ k : ℤ, k ≤ -(2 * (K : ℤ)) → line σ i k ∈ U) ∧
      (∀ σ, seq σ none ∈ U →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → seq σ (some n) ∈ U) :=
  Iff.rfl

instance instNonempty : Nonempty KhalimskySequenceInterval := ⟨top 0⟩

instance instNontrivial : Nontrivial KhalimskySequenceInterval :=
  ⟨⟨top 0, top 1, fun h ↦ zero_ne_one (by injection h)⟩⟩

/-- Projection onto `[0, 1]`. -/
def proj : KhalimskySequenceInterval → unitInterval
  | top t => t
  | seq σ i => σ.eval i
  | line σ i _ => σ.eval i

/-- `proj` is continuous. -/
theorem continuous_proj : Continuous proj := by
  rw [continuous_def]
  intro W hW
  refine ⟨fun σ i k hk ↦ ⟨hk, hk⟩, fun t ht σ i hfeq ↦ ⟨0, fun _ _ ↦ ?_⟩,
    fun σ i hi ↦ ⟨0, fun _ _ ↦ hi⟩, fun σ hσ ↦ ?_⟩
  · change σ.eval i ∈ W
    rwa [hfeq]
  · have hev : ∀ᶠ n in atTop, σ.seq n ∈ W := σ.tendsto (hW.mem_nhds hσ)
    rw [Filter.eventually_atTop] at hev
    exact hev

/-- `KhalimskySequenceInterval` is not strongly connected, witnessed by `proj`. -/
theorem not_stronglyConnectedSpace : ¬ StronglyConnectedSpace KhalimskySequenceInterval := by
  intro h
  let f : C(KhalimskySequenceInterval, ℝ) :=
    ⟨fun x ↦ (proj x : ℝ), continuous_subtype_val.comp continuous_proj⟩
  have heq := h.apply_eq_apply f (top 0) (top 1)
  change ((0 : unitInterval) : ℝ) = ((1 : unitInterval) : ℝ) at heq
  norm_num at heq

/-! ### Basic open sets -/

/-- An even point on a line is open. -/
private theorem isOpen_singleton_line_even (σ : ConvergentUnitSeq) (i : Option ℕ) (k : ℤ) :
    IsOpen ({line σ i (2 * k)} : Set KhalimskySequenceInterval) := by
  refine ⟨fun σ' i' m hm ↦ ?_, fun _ h ↦ (by cases h), fun _ _ h ↦ (by cases h),
    fun _ h ↦ (by cases h)⟩
  rw [mem_singleton_iff] at hm
  injection hm with _ _ hk
  omega

/-- The minimal open neighbourhood `{2k, 2k + 1, 2k + 2}` of an odd line point `2k + 1`. -/
private theorem isOpen_triple_line_odd (σ : ConvergentUnitSeq) (i : Option ℕ) (k : ℤ) :
    IsOpen ({line σ i (2 * k), line σ i (2 * k + 1), line σ i (2 * k + 2)} :
      Set KhalimskySequenceInterval) := by
  refine ⟨fun σ' i' m hm ↦ ?_, fun _ h ↦ ?_, fun _ _ h ↦ ?_, fun _ h ↦ ?_⟩
  · rcases hm with h | h | h
    · injection h with _ _ h'
      omega
    · injection h with hσ hi hm'
      subst hσ; subst hi
      have hm_eq : m = k := by omega
      subst hm_eq
      exact ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩
    · injection h with _ _ h'
      omega
  · rcases h with h | h | h <;> cases h
  · rcases h with h | h | h <;> cases h
  · rcases h with h | h | h <;> cases h

/-- The union of all `line` points together with a single `top t₀` is open. -/
private theorem isOpen_top_union_lines (t₀ : unitInterval) :
    IsOpen ({top t₀} ∪ {x : KhalimskySequenceInterval | ∃ σ i k, x = line σ i k}) := by
  refine ⟨fun σ i k _ ↦ ⟨Or.inr ⟨σ, i, 2 * k, rfl⟩, Or.inr ⟨σ, i, 2 * k + 2, rfl⟩⟩,
    fun t _ σ i _ ↦ ⟨0, fun k _ ↦ Or.inr ⟨σ, i, k, rfl⟩⟩,
    fun σ i h ↦ ?_, fun σ h ↦ ?_⟩
  · rcases h with h | ⟨_, _, _, h⟩ <;> cases h
  · rcases h with h | ⟨_, _, _, h⟩ <;> cases h

/-- The union of all `line` points together with a single `seq σ₀ (some n₀)` is open. -/
private theorem isOpen_seqSome_union_lines (σ₀ : ConvergentUnitSeq) (n₀ : ℕ) :
    IsOpen ({seq σ₀ (some n₀)} ∪ {x : KhalimskySequenceInterval | ∃ σ i k, x = line σ i k}) := by
  refine ⟨fun σ i k _ ↦ ⟨Or.inr ⟨σ, i, 2 * k, rfl⟩, Or.inr ⟨σ, i, 2 * k + 2, rfl⟩⟩,
    fun t h ↦ ?_, fun σ i _ ↦ ⟨0, fun k _ ↦ Or.inr ⟨σ, i, k, rfl⟩⟩, fun σ h ↦ ?_⟩
  · rcases h with h | ⟨_, _, _, h⟩ <;> cases h
  · rcases h with h | ⟨_, _, _, h⟩ <;> cases h

/-- The union of all `line` points, all `seq σ₀ (some n)`, and `seq σ₀ none` is open. -/
private theorem isOpen_seqNone_union_lines (σ₀ : ConvergentUnitSeq) :
    IsOpen ({x : KhalimskySequenceInterval |
      (∃ i, x = seq σ₀ i) ∨ (∃ σ i k, x = line σ i k)}) := by
  refine ⟨fun σ i k _ ↦ ⟨Or.inr ⟨σ, i, 2 * k, rfl⟩, Or.inr ⟨σ, i, 2 * k + 2, rfl⟩⟩,
    fun t h ↦ ?_, fun σ i _ ↦ ⟨0, fun k _ ↦ Or.inr ⟨σ, i, k, rfl⟩⟩, fun σ h ↦ ?_⟩
  · rcases h with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  · rcases h with ⟨_, h⟩ | ⟨_, _, _, h⟩
    · injection h with hσ
      subst hσ
      exact ⟨0, fun n _ ↦ Or.inl ⟨some n, rfl⟩⟩
    · cases h

/-! ### Scatteredness -/

/-- `KhalimskySequenceInterval` is scattered (of Cantor–Bendixson height 4). -/
theorem scatteredSpace : ScatteredSpace KhalimskySequenceInterval := by
  rw [scatteredSpace_iff_exists_isolated]
  intro S hS
  by_cases hEven : ∃ (σ : ConvergentUnitSeq) (i : Option ℕ) (k : ℤ), line σ i (2 * k) ∈ S
  · obtain ⟨σ, i, k, hkS⟩ := hEven
    refine ⟨line σ i (2 * k), hkS, {line σ i (2 * k)},
      (isOpen_singleton_line_even σ i k).mem_nhds rfl, fun y hy ↦ hy.1⟩
  by_cases hOdd : ∃ (σ : ConvergentUnitSeq) (i : Option ℕ) (k : ℤ), line σ i (2 * k + 1) ∈ S
  · obtain ⟨σ, i, k, hkS⟩ := hOdd
    let U : Set KhalimskySequenceInterval :=
      {line σ i (2 * k), line σ i (2 * k + 1), line σ i (2 * k + 2)}
    refine ⟨line σ i (2 * k + 1), hkS, U,
      (isOpen_triple_line_odd σ i k).mem_nhds (Or.inr (Or.inl rfl)), ?_⟩
    rintro y ⟨hyU, hyS⟩
    rcases hyU with rfl | rfl | rfl
    · exact (hEven ⟨σ, i, k, hyS⟩).elim
    · exact mem_singleton _
    · have h2 : 2 * k + 2 = 2 * (k + 1) := by ring
      exact (hEven ⟨σ, i, k + 1, h2 ▸ hyS⟩).elim
  have hNoLine : ∀ σ i k, line σ i k ∉ S := by
    intro σ i k hkS
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact hEven ⟨σ, i, m, by simpa [two_mul] using hkS⟩
    · exact hOdd ⟨σ, i, m, hkS⟩
  by_cases hSeqSome : ∃ σ n, seq σ (some n) ∈ S
  · obtain ⟨σ, n, hnS⟩ := hSeqSome
    let U : Set KhalimskySequenceInterval :=
      {seq σ (some n)} ∪ {x | ∃ σ' i k, x = line σ' i k}
    refine ⟨seq σ (some n), hnS, U, (isOpen_seqSome_union_lines σ n).mem_nhds (Or.inl rfl), ?_⟩
    rintro y ⟨hyU, hyS⟩
    rcases hyU with hy | ⟨σ', i, k, rfl⟩
    · exact hy
    · exact (hNoLine σ' i k hyS).elim
  by_cases hSeqNone : ∃ σ, seq σ none ∈ S
  · obtain ⟨σ, hσS⟩ := hSeqNone
    let U : Set KhalimskySequenceInterval :=
      {x | (∃ i, x = seq σ i) ∨ (∃ σ' i k, x = line σ' i k)}
    refine ⟨seq σ none, hσS, U, (isOpen_seqNone_union_lines σ).mem_nhds (Or.inl ⟨none, rfl⟩), ?_⟩
    rintro y ⟨hyU, hyS⟩
    rcases hyU with ⟨i, rfl⟩ | ⟨σ', i, k, rfl⟩
    · cases i with
      | none => exact mem_singleton _
      | some n => exact (hSeqSome ⟨σ, n, hyS⟩).elim
    · exact (hNoLine σ' i k hyS).elim
  obtain ⟨x, hxS⟩ := hS
  cases x with
  | line σ i k => exact (hNoLine σ i k hxS).elim
  | seq σ i =>
    cases i with
    | some n => exact (hSeqSome ⟨σ, n, hxS⟩).elim
    | none => exact (hSeqNone ⟨σ, hxS⟩).elim
  | top t =>
    let U : Set KhalimskySequenceInterval := {top t} ∪ {x | ∃ σ i k, x = line σ i k}
    refine ⟨top t, hxS, U, (isOpen_top_union_lines t).mem_nhds (Or.inl rfl), ?_⟩
    rintro y ⟨hyU, hyS⟩
    rcases hyU with hy | ⟨σ, i, k, rfl⟩
    · exact hy
    · exact (hNoLine σ i k hyS).elim

/-! ### Connectedness -/

/-- If two disjoint open sets cover `KhalimskySequenceInterval`, then each `ℤ`-line lies wholly in
one of them. -/
private theorem line_subset_of_partition {U V : Set KhalimskySequenceInterval}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : (univ : Set KhalimskySequenceInterval) ⊆ U ∪ V)
    (hdisj : Disjoint U V) (σ : ConvergentUnitSeq) (i : Option ℕ) {k₀ : ℤ}
    (hk₀ : line σ i k₀ ∈ U) : ∀ k : ℤ, line σ i k ∈ U := by
  have hstep_right : ∀ m : ℤ, line σ i m ∈ U → line σ i (m + 1) ∈ U := by
    intro m hmU
    rcases hcov (mem_univ (line σ i (m + 1))) with h | hV1
    · exact h
    · exfalso
      rcases Int.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · have hq : q + q + 1 = 2 * q + 1 := by ring
        rw [hq] at hV1
        exact disjoint_left.mp hdisj hmU (by simpa [two_mul] using (hV.1 σ i q hV1).1)
      · have hq : 2 * q + 1 + 1 = 2 * q + 2 := by ring
        rw [hq] at hV1
        exact disjoint_left.mp hdisj (hU.1 σ i q hmU).2 hV1
  have hstep_left : ∀ m : ℤ, line σ i m ∈ U → line σ i (m - 1) ∈ U := by
    intro m hmU
    rcases hcov (mem_univ (line σ i (m - 1))) with h | hV1
    · exact h
    · exfalso
      rcases Int.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · have hq : q + q - 1 = 2 * (q - 1) + 1 := by ring
        rw [hq] at hV1
        have h2 : 2 * (q - 1) + 2 = q + q := by ring
        exact disjoint_left.mp hdisj hmU (h2 ▸ (hV.1 σ i (q - 1) hV1).2)
      · have hq : 2 * q + 1 - 1 = 2 * q := by ring
        rw [hq] at hV1
        exact disjoint_left.mp hdisj (hU.1 σ i q hmU).1 hV1
  intro k
  by_cases hle : k₀ ≤ k
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
    have hkeq : k = k₀ + n := by omega
    rw [hkeq]
    clear hle hn hkeq
    induction n with
    | zero => simpa using hk₀
    | succ n ih =>
      have : k₀ + ↑(n + 1) = (k₀ + ↑n) + 1 := by push_cast; ring
      rw [this]
      exact hstep_right _ ih
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr (le_of_not_ge hle))
    have hkeq : k = k₀ - n := by omega
    rw [hkeq]
    clear hle hn hkeq
    induction n with
    | zero => simpa using hk₀
    | succ n ih =>
      have : k₀ - ↑(n + 1) = (k₀ - ↑n) - 1 := by push_cast; ring
      rw [this]
      exact hstep_left _ ih

/-- `KhalimskySequenceInterval` is connected. -/
theorem preconnectedSpace : PreconnectedSpace KhalimskySequenceInterval := by
  rw [preconnectedSpace_iff_univ]
  intro U V hU hV hcov hUne hVne
  by_contra hdisj_ne
  rw [Set.not_nonempty_iff_eq_empty] at hdisj_ne
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_iff_inter_eq_empty]
    simpa only [univ_inter] using hdisj_ne
  let A : Set unitInterval := {t | top t ∈ U}
  let B : Set unitInterval := {t | top t ∈ V}
  have htop_of_line : ∀ σ i k, line σ i k ∈ U → top (σ.eval i) ∈ U := by
    intro σ i k hkU
    have hall : ∀ m : ℤ, line σ i m ∈ U := line_subset_of_partition hU hV hcov hdisj σ i hkU
    rcases hcov (mem_univ (top (σ.eval i))) with h | hVtop
    · exact h
    · obtain ⟨K, hK⟩ := hV.2.1 (σ.eval i) hVtop σ i rfl
      exact (disjoint_left.mp hdisj (hall (2 * (K : ℤ))) (hK (2 * (K : ℤ)) le_rfl)).elim
  have htop_of_lineV : ∀ σ i k, line σ i k ∈ V → top (σ.eval i) ∈ V := by
    intro σ i k hkV
    have hall : ∀ m : ℤ, line σ i m ∈ V :=
      line_subset_of_partition hV hU (union_comm U V ▸ hcov) hdisj.symm σ i hkV
    rcases hcov (mem_univ (top (σ.eval i))) with hUtop | h
    · obtain ⟨K, hK⟩ := hU.2.1 (σ.eval i) hUtop σ i rfl
      exact (disjoint_left.mp hdisj (hK (2 * (K : ℤ)) le_rfl) (hall (2 * (K : ℤ)))).elim
    · exact h
  have hseq_of_top : ∀ σ i, top (σ.eval i) ∈ U → seq σ i ∈ U := by
    intro σ i htopU
    obtain ⟨K, hK⟩ := hU.2.1 (σ.eval i) htopU σ i rfl
    have hall : ∀ m : ℤ, line σ i m ∈ U :=
      line_subset_of_partition hU hV hcov hdisj σ i (hK (2 * (K : ℤ)) le_rfl)
    rcases hcov (mem_univ (seq σ i)) with h | hVseq
    · exact h
    · obtain ⟨K', hK'⟩ := hV.2.2.1 σ i hVseq
      exact (disjoint_left.mp hdisj (hall (-(2 * (K' : ℤ)))) (hK' (-(2 * (K' : ℤ))) le_rfl)).elim
  have hseq_of_topV : ∀ σ i, top (σ.eval i) ∈ V → seq σ i ∈ V := by
    intro σ i htopV
    obtain ⟨K, hK⟩ := hV.2.1 (σ.eval i) htopV σ i rfl
    have hall : ∀ m : ℤ, line σ i m ∈ V :=
      line_subset_of_partition hV hU (union_comm U V ▸ hcov) hdisj.symm σ i
        (hK (2 * (K : ℤ)) le_rfl)
    rcases hcov (mem_univ (seq σ i)) with hUseq | h
    · obtain ⟨K', hK'⟩ := hU.2.2.1 σ i hUseq
      exact (disjoint_left.mp hdisj (hK' (-(2 * (K' : ℤ))) le_rfl)
        (hall (-(2 * (K' : ℤ))))).elim
    · exact h
  have hA_ne : A.Nonempty := by
    obtain ⟨x, -, hxU⟩ := hUne
    cases x with
    | top t => exact ⟨t, hxU⟩
    | line σ i k => exact ⟨σ.eval i, htop_of_line σ i k hxU⟩
    | seq σ i =>
      obtain ⟨K, hK⟩ := hU.2.2.1 σ i hxU
      exact ⟨σ.eval i, htop_of_line σ i (-(2 * (K : ℤ))) (hK (-(2 * (K : ℤ))) le_rfl)⟩
  have hB_ne : B.Nonempty := by
    obtain ⟨x, -, hxV⟩ := hVne
    cases x with
    | top t => exact ⟨t, hxV⟩
    | line σ i k => exact ⟨σ.eval i, htop_of_lineV σ i k hxV⟩
    | seq σ i =>
      obtain ⟨K, hK⟩ := hV.2.2.1 σ i hxV
      exact ⟨σ.eval i, htop_of_lineV σ i (-(2 * (K : ℤ))) (hK (-(2 * (K : ℤ))) le_rfl)⟩
  have hA_closed : IsClosed A := by
    rw [← isSeqClosed_iff_isClosed]
    intro f t hfA hft
    let σ : ConvergentUnitSeq := ⟨f, t, hft⟩
    have hseqU : ∀ n, seq σ (some n) ∈ U := fun n ↦ hseq_of_top σ (some n) (hfA n)
    have hnoneU : seq σ none ∈ U := by
      rcases hcov (mem_univ (seq σ none)) with h | hVnone
      · exact h
      · obtain ⟨N, hN⟩ := hV.2.2.2 σ hVnone
        exact (disjoint_left.mp hdisj (hseqU N) (hN N le_rfl)).elim
    obtain ⟨K, hK⟩ := hU.2.2.1 σ none hnoneU
    exact htop_of_line σ none (-(2 * (K : ℤ))) (hK (-(2 * (K : ℤ))) le_rfl)
  have hB_closed : IsClosed B := by
    rw [← isSeqClosed_iff_isClosed]
    intro f t hfB hft
    let σ : ConvergentUnitSeq := ⟨f, t, hft⟩
    have hseqV : ∀ n, seq σ (some n) ∈ V := fun n ↦ hseq_of_topV σ (some n) (hfB n)
    have hnoneV : seq σ none ∈ V := by
      rcases hcov (mem_univ (seq σ none)) with hUnone | h
      · obtain ⟨N, hN⟩ := hU.2.2.2 σ hUnone
        exact (disjoint_left.mp hdisj (hN N le_rfl) (hseqV N)).elim
      · exact h
    obtain ⟨K, hK⟩ := hV.2.2.1 σ none hnoneV
    exact htop_of_lineV σ none (-(2 * (K : ℤ))) (hK (-(2 * (K : ℤ))) le_rfl)
  have hAB_compl : Aᶜ = B := by
    ext t
    constructor
    · intro htA
      exact (hcov (mem_univ (top t))).resolve_left htA
    · intro htB htA
      exact disjoint_left.mp hdisj htA htB
  have hA_clopen : IsClopen A := ⟨hA_closed, isClosed_compl_iff.mp (hAB_compl.symm ▸ hB_closed)⟩
  rcases isClopen_iff.mp hA_clopen with hemp | huniv
  · obtain ⟨t, htA⟩ := hA_ne
    rw [hemp] at htA
    exact htA
  · obtain ⟨t, htB⟩ := hB_ne
    have htA : t ∈ A := huniv.symm ▸ mem_univ t
    exact disjoint_left.mp hdisj htA htB

/-! ### Non-normality -/

/-- The singleton `{line σ₀ none 1}` is closed in `KhalimskySequenceInterval`. -/
private theorem isClosed_singleton_line_odd (σ₀ : ConvergentUnitSeq) (k₀ : ℤ) :
    IsClosed ({line σ₀ none (2 * k₀ + 1)} : Set KhalimskySequenceInterval) := by
  rw [← isOpen_compl_iff]
  refine ⟨fun σ i k hk ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩,
    fun t _ σ i _ ↦ ⟨Int.natAbs (2 * k₀ + 1) + 1, fun k hk h ↦ ?_⟩,
    fun σ i _ ↦ ⟨Int.natAbs (2 * k₀ + 1) + 1, fun k hk h ↦ ?_⟩,
    fun σ _ ↦ ⟨0, fun n _ h ↦ by cases h⟩⟩
  · injection h with _ _ h'; omega
  · injection h with _ _ h'; omega
  · injection h with _ _ h'; omega
  · injection h with _ _ h'; omega

/-- `KhalimskySequenceInterval` is not normal: `{line σ₀ none 1}` and `{line σ₀ none 3}` are
disjoint closed singletons whose open neighbourhoods always share `line σ₀ none 2`. -/
theorem not_normalSpace : ¬ NormalSpace KhalimskySequenceInterval := by
  intro h
  let σ₀ : ConvergentUnitSeq := ⟨fun _ ↦ 0, 0, tendsto_const_nhds⟩
  have hc1 : IsClosed ({line σ₀ none 1} : Set KhalimskySequenceInterval) :=
    isClosed_singleton_line_odd σ₀ 0
  have hc3 : IsClosed ({line σ₀ none 3} : Set KhalimskySequenceInterval) :=
    isClosed_singleton_line_odd σ₀ 1
  have hdisj : Disjoint ({line σ₀ none 1} : Set KhalimskySequenceInterval) {line σ₀ none 3} := by
    rw [disjoint_singleton]
    intro heq
    injection heq with _ _ hk
    omega
  obtain ⟨U, V, hUo, hVo, h1U, h3V, hUV⟩ := normal_separation hc1 hc3 hdisj
  have h2U : line σ₀ none 2 ∈ U := (hUo.1 σ₀ none 0 (h1U rfl)).2
  have h2V : line σ₀ none 2 ∈ V := (hVo.1 σ₀ none 1 (h3V rfl)).1
  exact disjoint_left.mp hUV h2U h2V

/-! ### Paracompactness -/

/-- Index type for the locally finite open refinement of any open cover of
`KhalimskySequenceInterval`. -/
private inductive CoverIdx : Type
  | top (t : unitInterval)
  | seqNone (σ : ConvergentUnitSeq)
  | seqSome (σ : ConvergentUnitSeq) (n : ℕ)
  | mid (σ : ConvergentUnitSeq) (i : Option ℕ) (k : ℤ)

/-- An open set consisting of `top t` together with right tails `k ≥ 2 * K σ i` on every line
in the fibre over `t`. -/
private theorem isOpen_topTail (t : unitInterval)
    (K : ConvergentUnitSeq → Option ℕ → ℕ) :
    IsOpen ({x : KhalimskySequenceInterval |
      x = top t ∨ ∃ σ i k, x = line σ i k ∧ σ.eval i = t ∧ (2 * (K σ i : ℤ)) ≤ k}) := by
  refine ⟨fun σ i k hk ↦ ?_, fun t' ht' σ i hfeq ↦ ?_, fun σ i h ↦ ?_, fun σ h ↦ ?_⟩
  · rcases hk with h | ⟨σ', i', m, h, hfeq, hle⟩
    · cases h
    · injection h with hσ hi hm
      subst hσ; subst hi
      refine ⟨Or.inr ⟨σ, i, 2 * k, rfl, hfeq, ?_⟩, Or.inr ⟨σ, i, 2 * k + 2, rfl, hfeq, ?_⟩⟩ <;>
        omega
  · rcases ht' with h | ⟨_, _, _, h, _, _⟩
    · injection h with ht
      subst ht
      exact ⟨K σ i, fun k hk ↦ Or.inr ⟨σ, i, k, rfl, hfeq, hk⟩⟩
    · cases h
  · rcases h with h | ⟨_, _, _, h, _, _⟩ <;> cases h
  · rcases h with h | ⟨_, _, _, h, _, _⟩ <;> cases h

/-- An open set consisting of `seq σ₀ (some n₀)` and the left tail `k ≤ -2 * K` of its line. -/
private theorem isOpen_seqSomeTail (σ₀ : ConvergentUnitSeq) (n₀ : ℕ) (K : ℕ) :
    IsOpen ({x : KhalimskySequenceInterval |
      x = seq σ₀ (some n₀) ∨ ∃ k : ℤ, x = line σ₀ (some n₀) k ∧ k ≤ -(2 * (K : ℤ))}) := by
  refine ⟨fun σ i k hk ↦ ?_, fun t h ↦ ?_, fun σ i hi ↦ ?_, fun σ h ↦ ?_⟩
  · rcases hk with h | ⟨m, h, hle⟩
    · cases h
    · injection h with hσ hi hm
      subst hσ; subst hi
      refine ⟨Or.inr ⟨2 * k, rfl, ?_⟩, Or.inr ⟨2 * k + 2, rfl, ?_⟩⟩ <;> omega
  · rcases h with h | ⟨_, h, _⟩ <;> cases h
  · rcases hi with h | ⟨_, h, _⟩
    · injection h with hσ hi
      subst hσ; subst hi
      exact ⟨K, fun k hk ↦ Or.inr ⟨k, rfl, hk⟩⟩
    · cases h
  · rcases h with h | ⟨_, h, _⟩ <;> cases h

/-- An open set consisting of `seq σ₀ none`, `seq σ₀ (some n)` for `n ≥ N`, and their left tails. -/
private theorem isOpen_seqNoneTail (σ₀ : ConvergentUnitSeq) (N : ℕ) (K : Option ℕ → ℕ) :
    IsOpen ({x : KhalimskySequenceInterval |
      x = seq σ₀ none ∨
      (∃ n : ℕ, N ≤ n ∧ x = seq σ₀ (some n)) ∨
      (∃ k : ℤ, x = line σ₀ none k ∧ k ≤ -(2 * (K none : ℤ))) ∨
      (∃ n : ℕ, N ≤ n ∧ ∃ k : ℤ, x = line σ₀ (some n) k ∧ k ≤ -(2 * (K (some n) : ℤ)))}) := by
  refine ⟨fun σ i k hk ↦ ?_, fun t h ↦ ?_, fun σ i hi ↦ ?_, fun σ hσ ↦ ?_⟩
  · rcases hk with h | ⟨_, _, h⟩ | ⟨m, h, hle⟩ | ⟨n, hn, m, h, hle⟩
    · cases h
    · cases h
    · injection h with hσ hi hm
      subst hσ; subst hi
      refine ⟨Or.inr (Or.inr (Or.inl ⟨2 * k, rfl, ?_⟩)),
        Or.inr (Or.inr (Or.inl ⟨2 * k + 2, rfl, ?_⟩))⟩ <;> omega
    · injection h with hσ hi hm
      subst hσ; subst hi
      refine ⟨Or.inr (Or.inr (Or.inr ⟨n, hn, 2 * k, rfl, ?_⟩)),
        Or.inr (Or.inr (Or.inr ⟨n, hn, 2 * k + 2, rfl, ?_⟩))⟩ <;> omega
  · rcases h with h | ⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩ <;> cases h
  · rcases hi with h | ⟨n, hn, h⟩ | ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩
    · injection h with hσ hi
      subst hσ; subst hi
      exact ⟨K none, fun k hk ↦ Or.inr (Or.inr (Or.inl ⟨k, rfl, hk⟩))⟩
    · injection h with hσ hi
      subst hσ; subst hi
      exact ⟨K (some n), fun k hk ↦ Or.inr (Or.inr (Or.inr ⟨n, hn, k, rfl, hk⟩))⟩
    · cases h
    · cases h
  · rcases hσ with h | ⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩
    · injection h with hσ
      subst hσ
      exact ⟨N, fun n hn ↦ Or.inr (Or.inl ⟨n, hn, rfl⟩)⟩
    · cases h
    · cases h
    · cases h

/-- Basic Khalimsky open neighbourhood of `line σ i k`. -/
private def lineNbhd (σ : ConvergentUnitSeq) (i : Option ℕ) (k : ℤ) :
    Set KhalimskySequenceInterval :=
  if k % 2 = 0 then {line σ i k}
  else {line σ i (k - 1), line σ i k, line σ i (k + 1)}

private theorem isOpen_lineNbhd (σ : ConvergentUnitSeq) (i : Option ℕ) (k : ℤ) :
    IsOpen (lineNbhd σ i k) := by
  unfold lineNbhd
  split_ifs with hev
  · have h2 : k = 2 * (k / 2) := by omega
    rw [h2]
    exact isOpen_singleton_line_even σ i (k / 2)
  · set q : ℤ := k / 2
    have hm : k - 1 = 2 * q := by omega
    have hk : k = 2 * q + 1 := by omega
    have hp : k + 1 = 2 * q + 2 := by omega
    rw [hm, hp, hk]
    exact isOpen_triple_line_odd σ i q

private theorem mem_lineNbhd_self (σ : ConvergentUnitSeq) (i : Option ℕ) (k : ℤ) :
    line σ i k ∈ lineNbhd σ i k := by
  unfold lineNbhd
  split_ifs
  · exact mem_singleton _
  · exact Or.inr (Or.inl rfl)

private theorem lineNbhd_subset_of_isOpen {U : Set KhalimskySequenceInterval} (hU : IsOpen U)
    {σ : ConvergentUnitSeq} {i : Option ℕ} {k : ℤ} (hkU : line σ i k ∈ U) :
    lineNbhd σ i k ⊆ U := by
  unfold lineNbhd
  split_ifs with hev
  · exact singleton_subset_iff.mpr hkU
  · have hm : k - 1 = 2 * (k / 2) := by omega
    have hk : k = 2 * (k / 2) + 1 := by omega
    have hp : k + 1 = 2 * (k / 2) + 2 := by omega
    have hpair := hU.1 σ i (k / 2) (hk ▸ hkU)
    rintro y (rfl | rfl | rfl)
    · exact hm.symm ▸ hpair.1
    · exact hkU
    · exact hp.symm ▸ hpair.2

private theorem lineNbhd_bounds {σ : ConvergentUnitSeq} {i : Option ℕ} {k : ℤ}
    {A B : ℤ} (hA : A < k) (hB : k < B) (hAev : A % 2 = 0) (hBev : B % 2 = 0)
    {y : KhalimskySequenceInterval} (hy : y ∈ lineNbhd σ i k) :
    ∃ m : ℤ, y = line σ i m ∧ A ≤ m ∧ m ≤ B := by
  unfold lineNbhd at hy
  split_ifs at hy with hev
  · rw [mem_singleton_iff] at hy
    exact ⟨k, hy, by omega, by omega⟩
  · rcases hy with rfl | rfl | rfl
    · exact ⟨k - 1, rfl, by omega, by omega⟩
    · exact ⟨k, rfl, by omega, by omega⟩
    · exact ⟨k + 1, rfl, by omega, by omega⟩

/-- The refinement family built from cutoff functions `Ktop`, `Nseq`, `Kseq`. -/
private def coverSet (Ktop : ConvergentUnitSeq → Option ℕ → ℕ)
    (Nseq : ConvergentUnitSeq → ℕ) (Kseq : ConvergentUnitSeq → Option ℕ → ℕ) :
    CoverIdx → Set KhalimskySequenceInterval
  | .top t =>
    {x | x = top t ∨ ∃ σ i k, x = line σ i k ∧ σ.eval i = t ∧ (2 * (Ktop σ i : ℤ)) ≤ k}
  | .seqNone σ =>
    {x | x = seq σ none ∨
      (∃ n : ℕ, Nseq σ ≤ n ∧ x = seq σ (some n)) ∨
      (∃ k : ℤ, x = line σ none k ∧ k ≤ -(2 * (Kseq σ none : ℤ))) ∨
      (∃ n : ℕ, Nseq σ ≤ n ∧ ∃ k : ℤ,
        x = line σ (some n) k ∧ k ≤ -(2 * (Kseq σ (some n) : ℤ)))}
  | .seqSome σ n =>
    if n < Nseq σ then
      {x | x = seq σ (some n) ∨
        ∃ k : ℤ, x = line σ (some n) k ∧ k ≤ -(2 * (Kseq σ (some n) : ℤ))}
    else ∅
  | .mid σ i k =>
    if -(2 * (Kseq σ i : ℤ)) < k ∧ k < 2 * (Ktop σ i : ℤ) then
      lineNbhd σ i k
    else ∅

/-- Local finiteness of `coverSet` at a `top t` point. -/
private theorem locallyFinite_coverSet_top (Ktop : ConvergentUnitSeq → Option ℕ → ℕ)
    (Nseq : ConvergentUnitSeq → ℕ) (Kseq : ConvergentUnitSeq → Option ℕ → ℕ) (t : unitInterval) :
    ∃ W ∈ 𝓝 (top t), {idx | (coverSet Ktop Nseq Kseq idx ∩ W).Nonempty}.Finite := by
  let W : Set KhalimskySequenceInterval :=
    {y | y = top t ∨ ∃ σ i k, y = line σ i k ∧ σ.eval i = t ∧
      (2 * ((Ktop σ i + 1 : ℕ) : ℤ)) ≤ k}
  refine ⟨W, (isOpen_topTail t (fun σ i ↦ Ktop σ i + 1)).mem_nhds (Or.inl rfl),
    (finite_singleton (CoverIdx.top t)).subset ?_⟩
  rintro idx ⟨y, hyV, hyW⟩
  cases idx with
  | top t' =>
    rcases hyW with rfl | ⟨σ, i, k, rfl, hfeq, _⟩
    · rcases hyV with h | ⟨_, _, _, h, _, _⟩
      · injection h with ht; subst ht; exact mem_singleton _
      · cases h
    · rcases hyV with h | ⟨σ', i', k', h, hfeq', _⟩
      · cases h
      · injection h with hσ hi _; subst hσ; subst hi
        rw [← hfeq, hfeq']; exact mem_singleton _
  | seqNone σ' =>
    exfalso
    rcases hyW with rfl | ⟨σ, i, k, rfl, _, hkW⟩
    · rcases hyV with h | ⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩ <;> cases h
    · rcases hyV with h | ⟨_, _, h⟩ | ⟨m, h, hm⟩ | ⟨n, _, m, h, hm⟩
      · cases h
      · cases h
      · injection h with _ _ h'; omega
      · injection h with _ _ h'; omega
  | seqSome σ' n' =>
    exfalso
    dsimp only [coverSet] at hyV
    split_ifs at hyV with hn'
    · rcases hyW with rfl | ⟨σ, i, k, rfl, _, hkW⟩
      · rcases hyV with h | ⟨_, h, _⟩ <;> cases h
      · rcases hyV with h | ⟨m, h, hm⟩
        · cases h
        · injection h with _ _ h'; omega
    · exact hyV
  | mid σ' i' k' =>
    exfalso
    dsimp only [coverSet] at hyV
    split_ifs at hyV with hk'
    · obtain ⟨m, rfl, _, hmB⟩ :=
        lineNbhd_bounds hk'.1 hk'.2 (by omega) (by omega) hyV
      rcases hyW with h | ⟨σ, i, k, h, _, hkW⟩
      · cases h
      · injection h with hσ hi hm; subst hσ; subst hi; omega
    · exact hyV

/-- Local finiteness of `coverSet` at a `seq σ i` point. -/
private theorem locallyFinite_coverSet_seq (Ktop : ConvergentUnitSeq → Option ℕ → ℕ)
    (Nseq : ConvergentUnitSeq → ℕ) (Kseq : ConvergentUnitSeq → Option ℕ → ℕ)
    (σ : ConvergentUnitSeq) (i : Option ℕ) :
    ∃ W ∈ 𝓝 (seq σ i), {idx | (coverSet Ktop Nseq Kseq idx ∩ W).Nonempty}.Finite := by
  cases i with
  | none =>
    let W : Set KhalimskySequenceInterval :=
      {y | y = seq σ none ∨
        (∃ n : ℕ, Nseq σ ≤ n ∧ y = seq σ (some n)) ∨
        (∃ k : ℤ, y = line σ none k ∧ k ≤ -(2 * ((Kseq σ none + 1 : ℕ) : ℤ))) ∨
        (∃ n : ℕ, Nseq σ ≤ n ∧ ∃ k : ℤ,
          y = line σ (some n) k ∧ k ≤ -(2 * ((Kseq σ (some n) + 1 : ℕ) : ℤ)))}
    refine ⟨W, (isOpen_seqNoneTail σ (Nseq σ) (fun j ↦ Kseq σ j + 1)).mem_nhds (Or.inl rfl),
      (finite_singleton (CoverIdx.seqNone σ)).subset ?_⟩
    rintro idx ⟨y, hyV, hyW⟩
    cases idx with
    | top t' =>
      exfalso
      rcases hyV with rfl | ⟨σ', i', k', rfl, _, hkV⟩
      · rcases hyW with h | ⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩ <;> cases h
      · rcases hyW with h | ⟨_, _, h⟩ | ⟨m, h, hm⟩ | ⟨n, _, m, h, hm⟩
        · cases h
        · cases h
        · injection h with _ _ h'; omega
        · injection h with _ _ h'; omega
    | seqNone σ' =>
      rcases hyW with rfl | ⟨n, _, rfl⟩ | ⟨k, rfl, _⟩ | ⟨n, _, k, rfl, _⟩
      · rcases hyV with h | ⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩
        · injection h with hσ; subst hσ; exact mem_singleton _
        · cases h
        · cases h
        · cases h
      · rcases hyV with h | ⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩
        · cases h
        · injection h with hσ; subst hσ; exact mem_singleton _
        · cases h
        · cases h
      · rcases hyV with h | ⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩
        · cases h
        · cases h
        · injection h with hσ; subst hσ; exact mem_singleton _
        · cases h
      · rcases hyV with h | ⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩
        · cases h
        · cases h
        · cases h
        · injection h with hσ; subst hσ; exact mem_singleton _
    | seqSome σ' n' =>
      exfalso
      dsimp only [coverSet] at hyV
      split_ifs at hyV with hn'
      · rcases hyV with rfl | ⟨k', rfl, _⟩
        · rcases hyW with h | ⟨n, hn, h⟩ | ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩
          · cases h
          · injection h with hσ hnn; subst hσ; injection hnn with hnn'; omega
          · cases h
          · cases h
        · rcases hyW with h | ⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨n, hn, _, h, _⟩
          · cases h
          · cases h
          · cases h
          · injection h with hσ hnn _; subst hσ; injection hnn with hnn'; omega
      · exact hyV
    | mid σ' i' k' =>
      exfalso
      dsimp only [coverSet] at hyV
      split_ifs at hyV with hk'
      · obtain ⟨m, rfl, hmA, _⟩ :=
          lineNbhd_bounds hk'.1 hk'.2 (by omega) (by omega) hyV
        rcases hyW with h | ⟨_, _, h⟩ | ⟨k, h, hkW⟩ | ⟨n, _, k, h, hkW⟩
        · cases h
        · cases h
        · injection h with hσ hi hm; subst hσ; subst hi; omega
        · injection h with hσ hi hm; subst hσ; subst hi; omega
      · exact hyV
  | some n =>
    let W : Set KhalimskySequenceInterval :=
      {y | y = seq σ (some n) ∨
        ∃ k : ℤ, y = line σ (some n) k ∧ k ≤ -(2 * ((Kseq σ (some n) + 1 : ℕ) : ℤ))}
    refine ⟨W, (isOpen_seqSomeTail σ n (Kseq σ (some n) + 1)).mem_nhds (Or.inl rfl),
      ((finite_singleton (CoverIdx.seqNone σ)).insert (CoverIdx.seqSome σ n)).subset ?_⟩
    rintro idx ⟨y, hyV, hyW⟩
    cases idx with
    | top t' =>
      exfalso
      rcases hyV with rfl | ⟨σ', i', k', rfl, _, hkV⟩
      · rcases hyW with h | ⟨_, h, _⟩ <;> cases h
      · rcases hyW with h | ⟨m, h, hm⟩
        · cases h
        · injection h with _ _ h'; omega
    | seqNone σ' =>
      right
      rcases hyW with rfl | ⟨k, rfl, _⟩
      · rcases hyV with h | ⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩
        · cases h
        · injection h with hσ; subst hσ; exact mem_singleton _
        · cases h
        · cases h
      · rcases hyV with h | ⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩
        · cases h
        · cases h
        · cases h
        · injection h with hσ; subst hσ; exact mem_singleton _
    | seqSome σ' n' =>
      dsimp only [coverSet] at hyV
      split_ifs at hyV with hn'
      · left
        rcases hyW with rfl | ⟨k, rfl, _⟩
        · rcases hyV with h | ⟨_, h, _⟩
          · injection h with hσ hnn; subst hσ; injection hnn with hnn'; subst hnn'; rfl
          · cases h
        · rcases hyV with h | ⟨_, h, _⟩
          · cases h
          · injection h with hσ hnn _; subst hσ; injection hnn with hnn'; subst hnn'; rfl
      · exact hyV.elim
    | mid σ' i' k' =>
      exfalso
      dsimp only [coverSet] at hyV
      split_ifs at hyV with hk'
      · obtain ⟨m, rfl, hmA, _⟩ :=
          lineNbhd_bounds hk'.1 hk'.2 (by omega) (by omega) hyV
        rcases hyW with h | ⟨k, h, hkW⟩
        · cases h
        · injection h with hσ hi hm; subst hσ; subst hi; omega
      · exact hyV

/-- Local finiteness of `coverSet` at a `line σ i k` point. -/
private theorem locallyFinite_coverSet_line (Ktop : ConvergentUnitSeq → Option ℕ → ℕ)
    (Nseq : ConvergentUnitSeq → ℕ) (Kseq : ConvergentUnitSeq → Option ℕ → ℕ)
    (σ : ConvergentUnitSeq) (i : Option ℕ) (k : ℤ) :
    ∃ W ∈ 𝓝 (line σ i k), {idx | (coverSet Ktop Nseq Kseq idx ∩ W).Nonempty}.Finite := by
  let Sfin : Set CoverIdx :=
    {CoverIdx.top (σ.eval i), CoverIdx.seqNone σ} ∪
    (match i with | some n => {CoverIdx.seqSome σ n} | none => ∅) ∪
    (CoverIdx.mid σ i '' Ioo (-(2 * (Kseq σ i : ℤ))) (2 * (Ktop σ i : ℤ)))
  have hSfin : Sfin.Finite := by
    refine (((finite_singleton _).insert _).union ?_).union ((Set.finite_Ioo _ _).image _)
    cases i <;> simp
  refine ⟨lineNbhd σ i k, (isOpen_lineNbhd σ i k).mem_nhds (mem_lineNbhd_self σ i k),
    hSfin.subset ?_⟩
  rintro idx ⟨y, hyV, hyW⟩
  have hy_line : ∃ m : ℤ, y = line σ i m := by
    unfold lineNbhd at hyW
    split_ifs at hyW
    · exact ⟨k, mem_singleton_iff.mp hyW⟩
    · rcases hyW with rfl | rfl | rfl
      · exact ⟨k - 1, rfl⟩
      · exact ⟨k, rfl⟩
      · exact ⟨k + 1, rfl⟩
  obtain ⟨m, rfl⟩ := hy_line
  cases idx with
  | top t' =>
    rcases hyV with h | ⟨σ', i', k', h, hfeq, _⟩
    · cases h
    · injection h with hσ hi _; subst hσ; subst hi
      exact Or.inl (Or.inl (Or.inl (congrArg CoverIdx.top hfeq.symm)))
  | seqNone σ' =>
    rcases hyV with h | ⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩
    · cases h
    · cases h
    · injection h with hσ; subst hσ; exact Or.inl (Or.inl (Or.inr rfl))
    · injection h with hσ; subst hσ; exact Or.inl (Or.inl (Or.inr rfl))
  | seqSome σ' n' =>
    dsimp only [coverSet] at hyV
    split_ifs at hyV with hn'
    · rcases hyV with h | ⟨_, h, _⟩
      · cases h
      · injection h with hσ hi _; subst hσ; subst hi
        exact Or.inl (Or.inr rfl)
    · exact hyV.elim
  | mid σ' i' k' =>
    dsimp only [coverSet] at hyV
    split_ifs at hyV with hk'
    · have hline' : ∃ m' : ℤ, line σ i m = line σ' i' m' := by
        unfold lineNbhd at hyV
        split_ifs at hyV
        · exact ⟨k', mem_singleton_iff.mp hyV⟩
        · rcases hyV with h | h | h
          · exact ⟨k' - 1, h⟩
          · exact ⟨k', h⟩
          · exact ⟨k' + 1, h⟩
      obtain ⟨m', hm'⟩ := hline'
      injection hm' with hσ hi _
      subst hσ; subst hi
      exact Or.inr ⟨k', hk', rfl⟩
    · exact hyV.elim

/-- The explicit refinement family `coverSet` is locally finite. -/
private theorem locallyFinite_coverSet (Ktop : ConvergentUnitSeq → Option ℕ → ℕ)
    (Nseq : ConvergentUnitSeq → ℕ) (Kseq : ConvergentUnitSeq → Option ℕ → ℕ) :
    LocallyFinite (coverSet Ktop Nseq Kseq) := by
  intro x
  cases x with
  | top t => exact locallyFinite_coverSet_top Ktop Nseq Kseq t
  | seq σ i => exact locallyFinite_coverSet_seq Ktop Nseq Kseq σ i
  | line σ i k => exact locallyFinite_coverSet_line Ktop Nseq Kseq σ i k

/-- `KhalimskySequenceInterval` is paracompact. -/
theorem paracompactSpace : ParacompactSpace KhalimskySequenceInterval := by
  classical
  refine ⟨fun α s hso hscov ↦ ?_⟩
  have hcov : ∀ x : KhalimskySequenceInterval, ∃ a : α, x ∈ s a :=
    fun x ↦ mem_iUnion.mp (hscov.symm ▸ mem_univ x)
  choose a_of ha_of using hcov
  have htop_tail : ∀ t σ i, σ.eval i = t →
      ∃ K : ℕ, ∀ k : ℤ, (2 * (K : ℤ)) ≤ k → line σ i k ∈ s (a_of (top t)) :=
    fun t σ i hfeq ↦ (hso (a_of (top t))).2.1 t (ha_of (top t)) σ i hfeq
  choose Ktop hKtop using fun σ i ↦ htop_tail (σ.eval i) σ i rfl
  have hnone_tail : ∀ σ, ∃ N : ℕ, ∀ n, N ≤ n → seq σ (some n) ∈ s (a_of (seq σ none)) :=
    fun σ ↦ (hso (a_of (seq σ none))).2.2.2 σ (ha_of (seq σ none))
  choose Nseq hNseq using hnone_tail
  have hseq_tail : ∀ σ i, ∃ K : ℕ, ∀ k : ℤ, k ≤ -(2 * (K : ℤ)) →
      line σ i k ∈ match i with
        | none => s (a_of (seq σ none))
        | some n => if Nseq σ ≤ n then s (a_of (seq σ none)) else s (a_of (seq σ (some n))) := by
    intro σ i
    cases i with
    | none => exact (hso (a_of (seq σ none))).2.2.1 σ none (ha_of (seq σ none))
    | some n =>
      by_cases hn : Nseq σ ≤ n
      · simpa [hn] using (hso (a_of (seq σ none))).2.2.1 σ (some n) (hNseq σ n hn)
      · simpa [hn] using (hso (a_of (seq σ (some n)))).2.2.1 σ (some n) (ha_of (seq σ (some n)))
  choose Kseq hKseq using hseq_tail
  refine ⟨CoverIdx, coverSet Ktop Nseq Kseq, ?_, ?_, locallyFinite_coverSet Ktop Nseq Kseq, ?_⟩
  · intro idx
    cases idx with
    | top t => exact isOpen_topTail t Ktop
    | seqNone σ => exact isOpen_seqNoneTail σ (Nseq σ) (Kseq σ)
    | seqSome σ n =>
      dsimp only [coverSet]
      split_ifs
      · exact isOpen_seqSomeTail σ n (Kseq σ (some n))
      · exact isOpen_empty
    | mid σ i k =>
      dsimp only [coverSet]
      split_ifs
      · exact isOpen_lineNbhd σ i k
      · exact isOpen_empty
  · refine eq_univ_of_forall fun x ↦ ?_
    cases x with
    | top t => exact mem_iUnion.mpr ⟨.top t, Or.inl rfl⟩
    | seq σ i =>
      cases i with
      | none => exact mem_iUnion.mpr ⟨.seqNone σ, Or.inl rfl⟩
      | some n =>
        by_cases hn : n < Nseq σ
        · exact mem_iUnion.mpr ⟨.seqSome σ n, by simp [coverSet, hn]⟩
        · exact mem_iUnion.mpr ⟨.seqNone σ, Or.inr (Or.inl ⟨n, not_lt.mp hn, rfl⟩)⟩
    | line σ i k =>
      by_cases hright : 2 * (Ktop σ i : ℤ) ≤ k
      · exact mem_iUnion.mpr ⟨.top (σ.eval i), Or.inr ⟨σ, i, k, rfl, rfl, hright⟩⟩
      by_cases hleft : k ≤ -(2 * (Kseq σ i : ℤ))
      · cases i with
        | none =>
          exact mem_iUnion.mpr ⟨.seqNone σ, Or.inr (Or.inr (Or.inl ⟨k, rfl, hleft⟩))⟩
        | some n =>
          by_cases hn : n < Nseq σ
          · exact mem_iUnion.mpr ⟨.seqSome σ n, by simp [coverSet, hn, hleft]⟩
          · exact mem_iUnion.mpr ⟨.seqNone σ,
              Or.inr (Or.inr (Or.inr ⟨n, not_lt.mp hn, k, rfl, hleft⟩))⟩
      · exact mem_iUnion.mpr ⟨.mid σ i k, by
          simp only [coverSet, not_le.mp hleft, not_le.mp hright, and_self, ↓reduceIte]
          exact mem_lineNbhd_self σ i k⟩
  · intro idx
    cases idx with
    | top t =>
      refine ⟨a_of (top t), ?_⟩
      rintro x (rfl | ⟨σ, i, k, rfl, hfeq, hk⟩)
      · exact ha_of (top t)
      · exact hfeq ▸ hKtop σ i k hk
    | seqNone σ =>
      refine ⟨a_of (seq σ none), ?_⟩
      rintro x (rfl | ⟨n, hn, rfl⟩ | ⟨k, rfl, hk⟩ | ⟨n, hn, k, rfl, hk⟩)
      · exact ha_of (seq σ none)
      · exact hNseq σ n hn
      · exact hKseq σ none k hk
      · simpa [hn] using hKseq σ (some n) k hk
    | seqSome σ n =>
      dsimp only [coverSet]
      split_ifs with hn
      · refine ⟨a_of (seq σ (some n)), ?_⟩
        rintro x (rfl | ⟨k, rfl, hk⟩)
        · exact ha_of (seq σ (some n))
        · have hnot : ¬ Nseq σ ≤ n := not_le.mpr hn
          simpa [hnot] using hKseq σ (some n) k hk
      · exact ⟨a_of (top 0), empty_subset _⟩
    | mid σ i k =>
      dsimp only [coverSet]
      split_ifs with hk
      · exact ⟨a_of (line σ i k), lineNbhd_subset_of_isOpen (hso _) (ha_of (line σ i k))⟩
      · exact ⟨a_of (top 0), empty_subset _⟩

end KhalimskySequenceInterval

end TopologyByExample
