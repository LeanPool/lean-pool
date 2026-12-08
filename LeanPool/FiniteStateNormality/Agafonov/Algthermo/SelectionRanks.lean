/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.ObservationSelection
public import Mathlib.Data.Nat.Nth

/-!
# Physical ranks and positive selection density

The selection theorems of Kamae--Weiss compare input-time capital
with output-rank capital. The identities below establish the exact
agreement between the selection output and the letters retained at
physical times, including the empty initial segment. The density
lemmas bound the physical time of a selected rank by the reciprocal
of a positive lower frequency.
-/

@[expose] public section



namespace Agafonov.Algthermo

open Filter Topology Multihead

open Classical in
/-- A selected position count is the natural-number counting function. -/
theorem retained_eq_natCount (P : ℕ → Prop) (n : ℕ) :
    retained P n = Nat.count P n := by
  unfold retained
  exact (Nat.count_eq_card_filter_range P n).symm

open Classical in
/-- Physical selection count grows by one exactly at a selected position. -/
theorem retained_succ (P : ℕ → Prop) (n : ℕ) :
    retained P (n + 1) =
      retained P n + if P n then 1 else 0 := by
  simpa only [retained_eq_natCount] using Nat.count_succ P n

open Classical in
/-- At most n positions can be retained before physical time n. -/
theorem retained_le (P : ℕ → Prop) (n : ℕ) :
    retained P n ≤ n := by
  calc
    retained P n = Nat.count P n := retained_eq_natCount P n
    _ ≤ n := Nat.count_le P

open Classical in
/-- The pinned frequency and the retained count have the same quotient. -/
theorem frequency_eq_retained (P : ℕ → Prop) (n : ℕ) :
    frequency P n = (retained P n : ℝ) / (n : ℝ) := by
  rfl

open Classical in
/-- Selection frequencies remain in the closed unit interval,
including at the empty physical horizon. -/
theorem frequency_mem_unitInterval (P : ℕ → Prop) (n : ℕ) :
    0 ≤ frequency P n ∧ frequency P n ≤ 1 := by
  constructor
  · rw [frequency_eq_retained]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · by_cases hn : n = 0
    · subst n
      simp [frequency]
    · rw [frequency_eq_retained]
      have hnpos : (0 : ℝ) < (n : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      apply (div_le_iff₀ hnpos).2
      have hr : (retained P n : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast retained_le P n
      simpa only [one_mul] using hr

open Classical in
/-- The retained count grows linearly whenever selection has positive
lower physical density. -/
theorem positiveDensity_retained_lower (P : ℕ → Prop)
    (hP : PositiveDensity P) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n : ℕ in atTop, δ * (n : ℝ) ≤ (retained P n : ℝ) := by
  obtain ⟨δ, hδ, hfreq⟩ := hP
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hfreq, eventually_ge_atTop (1 : ℕ)] with n hn hpos
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hpos)
  rw [frequency_eq_retained] at hn
  exact (le_div_iff₀ hnpos).1 hn

open Classical in
/-- Positive lower density implies arbitrarily large counts. -/
theorem positiveDensity_retained_unbounded (P : ℕ → Prop)
    (hP : PositiveDensity P) (j : ℕ) :
    ∃ n : ℕ, j < retained P n := by
  obtain ⟨δ, hδ, hlarge⟩ := positiveDensity_retained_lower P hP
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlarge
  obtain ⟨m, hm⟩ := exists_nat_gt ((j : ℝ) / δ)
  let n : ℕ := max N m
  have hNm : N ≤ n := le_max_left N m
  have hmm : m ≤ n := le_max_right N m
  have hmmReal : (m : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hmm
  have hstrict : (j : ℝ) < (m : ℝ) * δ :=
    (div_lt_iff₀ hδ).1 hm
  have hj : (j : ℝ) < (retained P n : ℝ) := by
    calc
      (j : ℝ) < (m : ℝ) * δ := hstrict
      _ ≤ (n : ℝ) * δ :=
        mul_le_mul_of_nonneg_right hmmReal hδ.le
      _ = δ * (n : ℝ) := mul_comm _ _
      _ ≤ (retained P n : ℝ) := hN n hNm
  exact ⟨n, by exact_mod_cast hj⟩

open Classical in
/-- A positive-density selection has infinitely many physical positions. -/
theorem positiveDensity_infinite (P : ℕ → Prop)
    (hP : PositiveDensity P) :
    Set.Infinite {n : ℕ | P n} := by
  intro hf
  obtain ⟨n, hn⟩ :=
    positiveDensity_retained_unbounded P hP hf.toFinset.card
  have hc : retained P n ≤ hf.toFinset.card := by
    calc
      retained P n = Nat.count P n := retained_eq_natCount P n
      _ ≤ hf.toFinset.card := Nat.count_le_card hf n
  exact (not_lt_of_ge hc) hn

open Classical in
/-- Every output rank is the count of a selected physical time. -/
theorem positiveDensity_rank_exists (P : ℕ → Prop)
    (hP : PositiveDensity P) (j : ℕ) :
    ∃ n : ℕ, P n ∧ retained P n = j := by
  have hinf := positiveDensity_infinite P hP
  refine ⟨Nat.nth P j, Nat.nth_mem_of_infinite hinf j, ?_⟩
  calc
    retained P (Nat.nth P j) = Nat.count P (Nat.nth P j) :=
      retained_eq_natCount P _
    _ = j := Nat.count_nth_of_infinite hinf j

open Classical in
/-- At a selected time the sInf-based output recovers that very letter.
No density hypothesis is needed for this finite-time assertion. -/
theorem output_at_selected {b : ℕ} (x : ℕ → Fin b)
    (P : ℕ → Prop) (n : ℕ) (hn : P n) :
    output x P (retained P n) = x n := by
  let S : Set ℕ := {j | P j ∧ retained P j = retained P n}
  have hS : S.Nonempty := ⟨n, hn, rfl⟩
  have hmem : (sInf S) ∈ S := Nat.sInf_mem hS
  have hcount : Nat.count P (sInf S) = Nat.count P n := by
    calc
      Nat.count P (sInf S) = retained P (sInf S) :=
        (retained_eq_natCount P _).symm
      _ = retained P n := hmem.2
      _ = Nat.count P n := retained_eq_natCount P n
  have heq : sInf S = n := Nat.count_injective hmem.1 hn hcount
  change x (sInf S) = x n
  rw [heq]

open Classical in
/-- The finite word consisting of the physically retained letters. -/
noncomputable def selectedWord {b : ℕ} (x : ℕ → Fin b)
    (P : ℕ → Prop) (n : ℕ) : List (Fin b) := by
  exact (List.range n).filterMap
    (fun t => if P t then some (x t) else none)

open Classical in
/-- At each physical step the selected word changes by at most one letter. -/
theorem selectedWord_succ {b : ℕ} (x : ℕ → Fin b)
    (P : ℕ → Prop) (n : ℕ) :
    selectedWord x P (n + 1) =
      selectedWord x P n ++ (if P n then [x n] else []) := by
  by_cases hp : P n
  · simp [selectedWord, List.range_succ, hp]
  · simp [selectedWord, List.range_succ, hp]

open Classical in
/-- At every physical horizon the selected word is exactly the output
word at the corresponding selection rank. -/
theorem selectedWord_eq_output {b : ℕ} (x : ℕ → Fin b)
    (P : ℕ → Prop) (n : ℕ) :
    selectedWord x P n =
      prefixList (output x P) (retained P n) := by
  induction n with
  | zero =>
      simp [selectedWord, retained]
  | succ n ih =>
      by_cases hp : P n
      · calc
          selectedWord x P (n + 1) =
              selectedWord x P n ++ [x n] := by
            rw [selectedWord_succ, ite_eq_left hp]
          _ = prefixList (output x P) (retained P n) ++
                [output x P (retained P n)] := by
            rw [ih, output_at_selected x P n hp]
          _ = prefixList (output x P) (retained P (n + 1)) := by
            rw [retained_succ, ite_eq_left hp,
              AdaptiveMultiheadGambler.prefixList_snoc']
      · calc
          selectedWord x P (n + 1) = selectedWord x P n := by
            rw [selectedWord_succ, ite_eq_right hp, List.append_nil]
          _ = prefixList (output x P) (retained P n) := ih
          _ = prefixList (output x P) (retained P (n + 1)) := by
            rw [retained_succ, ite_eq_right hp, add_zero]

open Classical in
/-- The ranked output word has precisely the retained length. -/
theorem selectedWord_length {b : ℕ} (x : ℕ → Fin b)
    (P : ℕ → Prop) (n : ℕ) :
    (selectedWord x P n).length = retained P n := by
  rw [selectedWord_eq_output]
  exact prefix_length _ _

open Classical in
/-- The liminf of physical selection frequency lies in (0,1] under
positive lower density. This is the actual density of the quantitative
selection inequality, not an auxiliary discrepancy slope. -/
theorem positiveDensity_liminf_bounds (P : ℕ → Prop)
    (hP : PositiveDensity P) :
    0 < liminf (frequency P) atTop ∧
      liminf (frequency P) atTop ≤ 1 := by
  obtain ⟨δ, hδ, hfreq⟩ := hP
  have hupper : ∀ n, frequency P n ≤ 1 :=
    fun n => (frequency_mem_unitInterval P n).2
  have hnonneg : ∀ n, 0 ≤ frequency P n :=
    fun n => (frequency_mem_unitInterval P n).1
  have hcobound :
      (atTop : Filter ℕ).IsCoboundedUnder (· ≥ ·) (frequency P) :=
    isCoboundedUnder_ge_of_le (x := (1 : ℝ))
      (atTop : Filter ℕ) hupper
  have hbound :
      (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) (frequency P) :=
    isBoundedUnder_of ⟨(0 : ℝ), hnonneg⟩
  constructor
  · exact lt_of_lt_of_le hδ (le_liminf_of_le hcobound hfreq)
  · apply liminf_le_of_le hbound
    intro a ha
    obtain ⟨n, han, hle⟩ :=
      (ha.and (Filter.Eventually.of_forall hupper)).exists
    exact han.trans hle

open Classical in
/-- An eventual positive frequency bound controls the physical
time of each sufficiently large output rank. -/
theorem rank_time_upper_of_eventual_frequency (P : ℕ → Prop)
    (hInf : Set.Infinite {n : ℕ | P n})
    {δ : ℝ} (hδ : 0 < δ)
    (hfreq : ∀ᶠ n : ℕ in atTop, δ ≤ frequency P n) :
    ∀ᶠ j : ℕ in atTop,
      (Nat.nth P j : ℝ) ≤ (j : ℝ) / δ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hfreq
  refine eventually_atTop.2 ⟨max N 1, ?_⟩
  intro j hj
  let t : ℕ := Nat.nth P j
  have hjpos : 0 < j :=
    lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hj)
  have hspec : ∀ hf : Set.Finite {n : ℕ | P n},
      j < hf.toFinset.card := fun hf => (hInf hf).elim
  have hjle : j ≤ t := Nat.le_nth hspec
  have htposNat : 0 < t := lt_of_lt_of_le hjpos hjle
  have htpos : (0 : ℝ) < (t : ℝ) := by
    exact_mod_cast htposNat
  have hNt : N ≤ t :=
    le_trans (le_trans (le_max_left N 1) hj) hjle
  have hrank : retained P t = j := by
    change retained P (Nat.nth P j) = j
    exact (retained_eq_natCount P _).trans
      (Nat.count_nth_of_infinite hInf j)
  have hfreq' : δ ≤ (j : ℝ) / (t : ℝ) := by
    have h := hN t hNt
    rw [frequency_eq_retained, hrank] at h
    exact h
  apply (le_div_iff₀ hδ).2
  calc
    (t : ℝ) * δ = δ * (t : ℝ) := mul_comm _ _
    _ ≤ (j : ℝ) := (le_div_iff₀ htpos).1 hfreq'

open Classical in
/-- Every positive-density selection has an eventual linear
rank-to-physical-time estimate with some positive coefficient. -/
theorem positiveDensity_rank_time_upper (P : ℕ → Prop)
    (hP : PositiveDensity P) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ j : ℕ in atTop, (Nat.nth P j : ℝ) ≤ (j : ℝ) / δ := by
  obtain ⟨δ, hδ, hfreq⟩ := hP
  exact ⟨δ, hδ,
    rank_time_upper_of_eventual_frequency P
      (positiveDensity_infinite P ⟨δ, hδ, hfreq⟩) hδ hfreq⟩

open Classical in
/-- Every positive lower approximation to the actual liminf density
gives an eventual physical-time bound for output ranks. -/
theorem positiveDensity_rank_time_below_liminf (P : ℕ → Prop)
    (hP : PositiveDensity P) (δ : ℝ)
    (hδ : 0 < δ) (hlim : δ < liminf (frequency P) atTop) :
    ∀ᶠ j : ℕ in atTop,
      (Nat.nth P j : ℝ) ≤ (j : ℝ) / δ := by
  have hbound :
      (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) (frequency P) :=
    isBoundedUnder_of
      ⟨(0 : ℝ), fun n => (frequency_mem_unitInterval P n).1⟩
  have hfreq : ∀ᶠ n : ℕ in atTop, δ ≤ frequency P n :=
    (eventually_lt_of_lt_liminf hlim hbound).mono
      (fun _ hn => hn.le)
  exact rank_time_upper_of_eventual_frequency P
    (positiveDensity_infinite P hP) hδ hfreq

open Classical in
/-- Right residuals compose along concatenated observation words. -/
theorem rightQuotient_append {α : Type*} (L : Set (List α))
    (u v : List α) :
    residual L (u ++ v) = residual (residual L u) v := by
  ext w
  simp [residual, List.append_assoc]

open Classical in
/-- The empty continuation records acceptance of the current history. -/
theorem rightQuotient_nil_mem {α : Type*} (L : Set (List α))
    (u : List α) :
    [] ∈ residual L u ↔ u ∈ L := by
  simp [residual]

open Classical in
/-- Each physical step appends exactly one observation to the
adaptive driver's history. -/
theorem history_succ {b q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (x : ℕ → Fin b) (n : ℕ) :
    history G x (n + 1) = history G x n ++
      [(fun i => x (G.position x n i), x n)] := by
  unfold history
  exact AdaptiveMultiheadGambler.prefixList_snoc' _ n

end Agafonov.Algthermo
