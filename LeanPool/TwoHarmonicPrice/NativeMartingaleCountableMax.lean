/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeMartingaleL2Prefixes
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-! # Square weak maximum estimate on countably many original dates -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology

namespace C201.AppendixB.Path

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ}

omit [IsFiniteMeasure P] in
private theorem square_submartingale_on_dates {J : ℝ≥0 → Ω → ℝ} (hJ : Martingale J F P)
    (h2 : ∀ t, MemLp (J t) 2 P) (date : ℕ → ℝ≥0) (hd : Monotone date) :
    Submartingale (fun k ω => (J (date k) ω) ^ 2)
      ⟨fun k => F (date k), fun _ _ hij => F.mono (hd hij), fun k => F.le (date k)⟩ P := by
  refine
    ⟨fun i => ((hJ.stronglyMeasurable (date i)).measurable.pow_const 2).stronglyMeasurable,
      fun i j hij => ?_, fun i => (h2 (date i)).integrable_sq⟩
  have sq := (h2 (date j)).integrable_sq
  have powI : Integrable (fun ω => ‖J (date j) ω‖ ^ (2 : ℝ)) P := by
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using sq
  have bound :=
    Integrable.norm_condExp_rpow_le (m := F (date i)) (by norm_num : (1 : ℝ) ≤ 2) powI
  filter_upwards [hJ.condExp_ae_eq (hd hij), bound] with ω h₁ h₂
  simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs, h₁] using h₂

private def sortedClock (T : ℝ≥0) (A : Finset ℝ≥0) (k : ℕ) : ℝ≥0 :=
  if hk : k < A.card then A.orderEmbOfFin rfl ⟨k, hk⟩ else T

private theorem sortedClock_mono (T : ℝ≥0) (A : Finset ℝ≥0) (hT : ∀ s ∈ A, s ≤ T) :
    Monotone (sortedClock T A) := by
  intro i j ij
  by_cases hj : j < A.card
  · have hi := ij.trans_lt hj
    simp only [sortedClock, dite_eq_left hi, dite_eq_left hj]
    exact (A.orderEmbOfFin rfl).monotone ij
  · by_cases hi : i < A.card
    · simp only [sortedClock, dite_eq_left hi, dite_eq_right hj]
      exact hT _ (A.orderEmbOfFin_mem rfl ⟨i, hi⟩)
    · simp only [sortedClock, dite_eq_right hi, dite_eq_right hj, le_refl]

private theorem sortedClock_covers (T : ℝ≥0) (A : Finset ℝ≥0) {s : ℝ≥0} (hs : s ∈ A) :
    ∃ k < A.card, sortedClock T A k = s := by
  obtain ⟨i, hi⟩ : ∃ i : Fin A.card, A.orderEmbOfFin rfl i = s :=
    A.range_orderEmbOfFin rfl |>.ge hs
  exact ⟨i, i.isLt, by simpa only [sortedClock, dite_eq_left i.isLt] using hi⟩

/-- Doob's finite-grid inequality on the original dates, extended to a
countable list of dates below the actual terminal horizon. The event is
defined by countable tests, independently of any exceptional path event. -/
theorem native_martingale_countable_square_weak_max {J : ℝ≥0 → Ω → ℝ} (hJ : Martingale J F P)
    (h2 : ∀ t, MemLp (J t) 2 P) (T : ℝ≥0) (d : ℕ → ℝ≥0) (hd : ∀ k, d k ≤ T) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) ^ 2 * P {ω | ∃ k, (ε : ℝ) < ‖J (d k) ω‖} ≤
      ENNReal.ofReal (∫ ω, (J T ω) ^ 2 ∂P) := by
  let H (n : ℕ) := {ω | ∃ k < n, (ε : ℝ) < ‖J (d k) ω‖}
  have Hmm : Monotone H := by
    intro n m nm ω hw
    obtain ⟨k, hk, hz⟩ := hw
    exact ⟨k, hk.trans_le nm, hz⟩
  have hu : {ω | ∃ k, (ε : ℝ) < ‖J (d k) ω‖} = ⋃ n, H n := by
    ext ω
    constructor
    · rintro ⟨k, hk⟩
      exact mem_iUnion.mpr ⟨k + 1, k, Nat.lt_succ_self k, hk⟩
    · intro he
      obtain ⟨n, k, _, hk⟩ := mem_iUnion.mp he
      exact ⟨k, hk⟩
  have h_bound (n : ℕ) : (ε : ℝ≥0∞) ^ 2 * P (H n) ≤ ENNReal.ofReal (∫ ω, (J T ω) ^ 2 ∂P) := by
    let A := (range n).image d
    let f := sortedClock T A
    have A_le (s : ℝ≥0) (hs : s ∈ A) : s ≤ T := by
      obtain ⟨k, _, rfl⟩ := mem_image.mp hs
      exact hd k
    have sf := square_submartingale_on_dates hJ h2 f (sortedClock_mono T A A_le)
    have fin := MeasureTheory.maximal_ineq sf (fun _ _ => sq_nonneg _) (ε := ε ^ 2) A.card
    let B :=
      {ω |
        ((ε ^ 2 : ℝ≥0) : ℝ) ≤
          (range (A.card + 1)).sup' nonempty_range_add_one (fun k => (J (f k) ω) ^ 2)}
    have AB : H n ⊆ B := by
      rintro ω ⟨k, hk, hω⟩
      obtain ⟨j, hj, jread⟩ :=
        sortedClock_covers T A (mem_image.mpr ⟨k, mem_range.mpr hk, rfl⟩)
      have sq := (sq_le_sq₀ ε.coe_nonneg (norm_nonneg _)).mpr hω.le
      have hj' : j ∈ range (A.card + 1) := mem_range.mpr (hj.trans (Nat.lt_succ_self _))
      apply Finset.le_sup'_of_le (fun k => (J (f k) ω) ^ 2) hj'
      simpa only [NNReal.coe_pow, f, jread, Real.norm_eq_abs, sq_abs] using sq
    have last : f A.card = T := by simp [f, sortedClock]
    calc
      _ ≤ (ε : ℝ≥0∞) ^ 2 * P B := mul_le_mul_of_nonneg_left (measure_mono AB) (by positivity)
      _ ≤ ENNReal.ofReal (∫ ω in B, (J T ω) ^ 2 ∂P) := by
        simpa only [B, last, ENNReal.coe_pow] using fin
      _ ≤ _ :=
        ENNReal.ofReal_le_ofReal
          (setIntegral_le_integral (h2 T).integrable_sq
            (Eventually.of_forall (fun _ => sq_nonneg _)))
  rw [hu, Hmm.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le h_bound

end C201.AppendixB.Path
