/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteLimitUtilities
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.LinearGrowthSpans

/-!
# Entropy at selected starts

Binary windows beginning at selected positions form the true-first component of
the ordinary empirical window law.  Its mixing weight is the selected density,
and the entropy of the full law dominates that weight times the selected-start
entropy.  This is the first-bit mixture step in the proof of Kamae (1973),
statement (4.9), pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

noncomputable section

/-- The length-`R` range-indicator word beginning at the `j`-th selected
position.  This is the selected-start code word used in Kamae (1973),
statement (4.9), pp. 142–147. -/
def selectedStartWord (τ : ℕ → ℕ) (j R : ℕ) : Fin R → Bool :=
  fun r => rangeIndicator τ (τ j + r.val)

/-- The empirical law of length-`R` range-indicator words seen from the first
`N` selected positions.  This is the selected-start law in Kamae (1973),
statement (4.9), pp. 142–147. -/
noncomputable def selectedStartLaw (τ : ℕ → ℕ) (N R : ℕ) :
    (Fin R → Bool) → ℝ :=
  empiricalAtom (fun j => selectedStartWord τ j R) N

/-- Every selected-start word begins with `true`, because its first physical
position is in the selector range.  This is the first-bit partition used in
Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem selectedStartWord_first_true_value
    (τ : ℕ → ℕ) {R : ℕ} (hR : 0 < R) (j : ℕ) :
    selectedStartWord τ j R ⟨0, hR⟩ = true := by
  change rangeIndicator τ (τ j) = true
  exact (rangeIndicator_eq_true_iff τ (τ j)).2 ⟨j, rfl⟩

/-- Counting a Boolean predicate over `List.range` agrees with the cardinality
of the corresponding filtered `Finset.range`.  This is the finite counting
bridge used in Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem card_filter_range_eq_countP (p : ℕ → Bool) (N : ℕ) :
    ((Finset.range N).filter fun i => p i = true).card =
      (List.range N).countP p := by
  induction N with
  | zero => simp
  | succ N ih =>
      cases hp : p N <;>
        simp [Finset.range_add_one, Finset.filter_insert,
          List.range_succ, ih, hp]

/-- A one-letter sliding count is the number of indices carrying that letter.
This is the singleton-count specialization used for selected-start laws in
Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem wordCount_singleton_eq_card_filter
    {C : Type*} [DecidableEq C]
    (x : ℕ → C) (a : C) (N : ℕ) :
    wordCount x [a] N =
      ((Finset.range N).filter fun i => x i = a).card := by
  classical
  unfold wordCount
  let p : ℕ → Bool := fun i =>
    decide (prefixList (fun j => x (i + j)) [a].length = [a])
  change (List.range N).countP p =
    ((Finset.range N).filter fun i => x i = a).card
  rw [← card_filter_range_eq_countP p N]
  apply congrArg Finset.card
  ext i
  simp [p, prefixList]

/-- A sliding word count is the number of starts whose finite window equals the
prescribed tuple.  This is the window-count form used in Kamae (1973),
statement (4.9), pp. 142–147. -/
private theorem wordCount_window_eq_card_filter
    {C : Type*} [DecidableEq C]
    (x : ℕ → C) (N R : ℕ) (u : Fin R → C) :
    wordCount x (List.ofFn u) N =
      ((Finset.range N).filter fun i =>
        (fun r : Fin R => x (i + r.val)) = u).card := by
  classical
  unfold wordCount
  let p : ℕ → Bool := fun i =>
    decide
      (prefixList (fun j => x (i + j)) (List.ofFn u).length =
        List.ofFn u)
  change (List.range N).countP p =
    ((Finset.range N).filter fun i =>
      (fun r : Fin R => x (i + r.val)) = u).card
  rw [← card_filter_range_eq_countP p N]
  apply congrArg Finset.card
  ext i
  simp [p, prefixList]

/-- Rescaling a count first by its sample size and then by the sample density
cancels the intermediate normalization.  This is the finite ratio identity in
Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem normalized_count_rescale
    {mass total count : ℝ} (hmass : mass ≠ 0) :
    (mass / total) * (count / mass) = count / total := by
  simp only [div_eq_mul_inv]
  calc
    mass * total⁻¹ * (count * mass⁻¹) =
        count * (mass * mass⁻¹) * total⁻¹ := by
      ring
    _ = count * total⁻¹ := by
      rw [mul_inv_cancel₀ hmass, mul_one]

/-- For a true-first word, physical starts below `τ N` carrying that word are
exactly the images under `τ` of selected indices below `N` carrying the
selected-start word.  This is the exact component-count identity in Kamae
(1973), statement (4.9), pp. 142–147. -/
private theorem selected_window_wordCount_eq
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {R : ℕ} (hR : 0 < R) (N : ℕ) (u : Fin R → Bool)
    (hu : u ⟨0, hR⟩ = true) :
    wordCount (rangeIndicator τ) (List.ofFn u) (τ N) =
      wordCount (fun j => selectedStartWord τ j R) [u] N := by
  classical
  have hset :
      (Finset.range (τ N)).filter
          (fun i =>
            (fun r : Fin R => rangeIndicator τ (i + r.val)) = u) =
        ((Finset.range N).filter
          (fun j => selectedStartWord τ j R = u)).image τ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hiN, hiword⟩
      have hfirst : rangeIndicator τ i = true := by
        have hcoord := congrFun hiword ⟨0, hR⟩
        simpa [hu] using hcoord
      have hirange : i ∈ Set.range τ :=
        (rangeIndicator_eq_true_iff τ i).1 hfirst
      rcases hirange with ⟨j, rfl⟩
      refine ⟨j, ?_, rfl⟩
      refine ⟨(hτ.lt_iff_lt).mp hiN, ?_⟩
      exact hiword
    · rintro ⟨j, hj, hji⟩
      rcases hj with ⟨hjN, hjword⟩
      subst i
      refine ⟨(hτ.lt_iff_lt).mpr hjN, ?_⟩
      exact hjword
  calc
    wordCount (rangeIndicator τ) (List.ofFn u) (τ N) =
        ((Finset.range (τ N)).filter
          (fun i =>
            (fun r : Fin R => rangeIndicator τ (i + r.val)) = u)).card :=
      wordCount_window_eq_card_filter (rangeIndicator τ) (τ N) R u
    _ = (((Finset.range N).filter
          (fun j => selectedStartWord τ j R = u)).image τ).card :=
      congrArg Finset.card hset
    _ = ((Finset.range N).filter
          (fun j => selectedStartWord τ j R = u)).card :=
      Finset.card_image_of_injective _ hτ.injective
    _ = wordCount (fun j => selectedStartWord τ j R) [u] N :=
      (wordCount_singleton_eq_card_filter
        (fun j => selectedStartWord τ j R) u N).symm

/-- For every true-first word, its ordinary input-window mass is the selected
start mass multiplied by the selected density.  This is the exact mixture
identity in Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem selectedDensity_mul_selectedStartLaw_eq_input
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {N R : ℕ} (hN : 0 < N) (hR : 0 < R)
    (u : Fin R → Bool) (hu : u ⟨0, hR⟩ = true) :
    selectedDensity τ N * selectedStartLaw τ N R u =
      empiricalLaw (rangeIndicator τ) (τ N) R u := by
  have hcount := selected_window_wordCount_eq τ hτ hR N u hu
  have hNne : (N : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  unfold selectedDensity selectedStartLaw empiricalAtom empiricalLaw
  rw [hcount]
  exact normalized_count_rescale hNne

/-- Every selected-start empirical mass is nonnegative, as required for the
first-bit entropy mixture in Kamae (1973), statement (4.9), pp. 142–147. -/
theorem selectedStartLaw_nonneg (τ : ℕ → ℕ) (N R : ℕ)
    (u : Fin R → Bool) :
    0 ≤ selectedStartLaw τ N R u := by
  simpa [selectedStartLaw] using
    (empiricalAtom_nonneg
      (fun j => selectedStartWord τ j R) N u)

/-- At a positive selected cutoff, the selected-start empirical masses sum to
one.  This is the conditional-law normalization in Kamae (1973), statement
(4.9), pp. 142–147. -/
theorem selectedStartLaw_sum_eq_one (τ : ℕ → ℕ)
    {N : ℕ} (hN : 0 < N) (R : ℕ) :
    ∑ u : Fin R → Bool, selectedStartLaw τ N R u = 1 := by
  simpa [selectedStartLaw] using
    (empiricalAtom_sum_eq_one
      (fun j => selectedStartWord τ j R) hN)

/-- A word beginning with `false` has zero selected-start mass, because every
selected start begins with `true`.  This is the support half of the first-bit
mixture in Kamae (1973), statement (4.9), pp. 142–147. -/
theorem selectedStartLaw_first_true (τ : ℕ → ℕ)
    {R : ℕ} (hR : 0 < R) (N : ℕ) (u : Fin R → Bool)
    (hu : u ⟨0, hR⟩ = false) :
    selectedStartLaw τ N R u = 0 := by
  classical
  have hne (j : ℕ) : selectedStartWord τ j R ≠ u := by
    intro hword
    have hcoord := congrFun hword ⟨0, hR⟩
    simp [selectedStartWord_first_true_value τ hR j, hu] at hcoord
  unfold selectedStartLaw empiricalAtom
  rw [wordCount_singleton_eq_card_filter
    (fun j => selectedStartWord τ j R) u N]
  have hempty :
      ((Finset.range N).filter
        (fun j => selectedStartWord τ j R = u)) = ∅ := by
    ext j
    simp [hne]
  rw [hempty]
  simp

/-- The entropy of the ordinary range-indicator window law dominates selected
density times the entropy seen from selected starts.  This is the exact
first-bit mixture inequality in Kamae (1973), statement (4.9), pp. 142–147. -/
theorem selectedStart_entropy_le_input
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {N R : ℕ} (hN : 0 < N) (hR : 0 < R) :
    selectedDensity τ N * finiteLawEntropy (selectedStartLaw τ N R) ≤
      finiteLawEntropy (empiricalLaw (rangeIndicator τ) (τ N) R) := by
  classical
  have hρ : selectedDensity τ N ∈ Set.Icc (0 : ℝ) 1 :=
    selectedDensity_mem_Icc τ hτ hN
  have hτNpos : 0 < τ N :=
    hN.trans_le (nat_le_tau τ hτ N)
  have hinput_sum :
      (∑ u : Fin R → Bool,
        empiricalLaw (rangeIndicator τ) (τ N) R u) = 1 :=
    empiricalLaw_sum_eq_one (rangeIndicator τ) hτNpos R
  have hinput_le_one (u : Fin R → Bool) :
      empiricalLaw (rangeIndicator τ) (τ N) R u ≤ 1 := by
    calc
      empiricalLaw (rangeIndicator τ) (τ N) R u ≤
          ∑ v : Fin R → Bool,
            empiricalLaw (rangeIndicator τ) (τ N) R v :=
        Finset.single_le_sum
          (f := fun v : Fin R → Bool =>
            empiricalLaw (rangeIndicator τ) (τ N) R v)
          (fun v _ =>
            empiricalLaw_nonneg (rangeIndicator τ) (τ N) R v)
          (Finset.mem_univ u)
      _ = 1 := hinput_sum
  have hpoint (u : Fin R → Bool) :
      selectedDensity τ N * Real.negMulLog (selectedStartLaw τ N R u) ≤
        Real.negMulLog
          (empiricalLaw (rangeIndicator τ) (τ N) R u) := by
    by_cases hu : u ⟨0, hR⟩ = true
    · have hscale :=
        selectedDensity_mul_selectedStartLaw_eq_input
          τ hτ hN hR u hu
      rw [← hscale, Real.negMulLog_mul]
      have hterm :
          0 ≤ selectedStartLaw τ N R u *
            Real.negMulLog (selectedDensity τ N) :=
        mul_nonneg (selectedStartLaw_nonneg τ N R u)
          (Real.negMulLog_nonneg hρ.1 hρ.2)
      linarith
    · have hfalse : u ⟨0, hR⟩ = false := by
        cases hvalue : u ⟨0, hR⟩ with
        | false => rfl
        | true => exact (hu hvalue).elim
      have hzero := selectedStartLaw_first_true τ hR N u hfalse
      have hnonneg :
          0 ≤ Real.negMulLog
            (empiricalLaw (rangeIndicator τ) (τ N) R u) :=
        Real.negMulLog_nonneg
          (empiricalLaw_nonneg (rangeIndicator τ) (τ N) R u)
          (hinput_le_one u)
      simpa [hzero] using hnonneg
  unfold finiteLawEntropy
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun u _ => hpoint u

end

end Agafonov.Kamae1973
