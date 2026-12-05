/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic

/-!
# C187 Pass B, Lemma 3: short-time Khasminskii bound

The ordered integrals are built from the time-homogeneous transition measures.
Their identification with the normalized occupation moments of the path law
is a separate hypothesis of the exponential-moment consequence.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace C187

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

/-- Ordered potential integrals over successive transition measures. The first
transition duration is integrated from zero to the current time horizon. -/
noncomputable def orderedOccupationMoment (transition : ℝ → X → Measure X)
    (V : X → ℝ≥0∞) : ℕ → ℝ → X → ℝ≥0∞
  | 0, _, _ => 1
  | n + 1, t, x => ∫⁻ s in Set.Icc 0 t,
      ∫⁻ y, V y * orderedOccupationMoment transition V n (t - s) y ∂transition s x

/-- The short-time uniform bound on the first occupation integral controls all
ordered integrals by a geometric sequence. -/
theorem orderedOccupationMoment_le_pow (transition : ℝ → X → Measure X)
    (V : X → ℝ≥0∞) {τ : ℝ} {q : ℝ≥0∞} (hq : q ≠ ∞)
    (hfirst : ∀ t ∈ Set.Icc 0 τ, ∀ x,
      (∫⁻ s in Set.Icc 0 t, ∫⁻ y, V y ∂transition s x) ≤ q)
    (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (x : X) :
    orderedOccupationMoment transition V n t x ≤ q ^ n := by
  induction n generalizing t x with
  | zero => simp [orderedOccupationMoment]
  | succ n ih =>
    rw [orderedOccupationMoment]
    have hqp : q ^ n ≠ ∞ := by finiteness
    calc
      _ ≤ ∫⁻ s in Set.Icc 0 t, (∫⁻ y, V y ∂transition s x) * q ^ n := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet (Set.Icc 0 t))]
          with s hs
        have hts : t - s ∈ Set.Icc 0 τ :=
          ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1).trans ht.2⟩
        calc
          _ ≤ ∫⁻ y, V y * q ^ n ∂transition s x :=
            lintegral_mono fun y => by
              have hy := ih (t - s) hts y
              gcongr
          _ = _ := lintegral_mul_const' _ _ hqp
      _ = (∫⁻ s in Set.Icc 0 t, ∫⁻ y, V y ∂transition s x) * q ^ n :=
        lintegral_mul_const' _ _ hqp
      _ ≤ q ^ (n + 1) := by
        rw [pow_succ']
        have hfirst' := hfirst t ht x
        gcongr

private theorem ofReal_exp_eq_tsum {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal (Real.exp a) =
      ∑' n : ℕ, ENNReal.ofReal (a ^ n / (n.factorial : ℝ)) := by
  have hs := NormedSpace.expSeries_div_hasSum_exp a
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable,
    hs.tsum_eq, Real.exp_eq_exp_ℝ]

/-- Khasminskii's short-time exponential occupation bound, given the identity
between normalized path moments and the ordered transition integrals. The
potential `V` in the transition integrals may already include a positive scaling
factor, as when applying the result at a prescribed exponential rate. -/
theorem khasminskii_exponential_moment_bound (transition : ℝ → X → Measure X)
    (V : X → ℝ≥0∞) {τ : ℝ} {q : ℝ≥0∞} (hq : q < 1)
    (hfirst : ∀ t ∈ Set.Icc 0 τ, ∀ x,
      (∫⁻ s in Set.Icc 0 t, ∫⁻ y, V y ∂transition s x) ≤ q)
    (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (x : X)
    (μ : Measure Ω) (occupation : Ω → ℝ)
    (hMeas : AEMeasurable occupation μ) (hpos : ∀ᵐ ω ∂μ, 0 ≤ occupation ω)
    (hmoment : ∀ n : ℕ,
      (∫⁻ ω, ENNReal.ofReal (occupation ω ^ n / (n.factorial : ℝ)) ∂μ) =
        orderedOccupationMoment transition V n t x) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (occupation ω)) ∂μ) ≤ (1 - q)⁻¹ := by
  calc
    _ = ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (occupation ω ^ n / (n.factorial : ℝ)) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hpos] with ω hω
      exact ofReal_exp_eq_tsum hω
    _ = ∑' n : ℕ, ∫⁻ ω, ENNReal.ofReal (occupation ω ^ n / (n.factorial : ℝ)) ∂μ := by
      apply lintegral_tsum
      exact fun n => ((hMeas.pow_const n).div_const _).ennreal_ofReal
    _ ≤ ∑' n : ℕ, q ^ n := by
      apply tsum_le_tsum
      intro n
      dsimp only
      rw [hmoment n]
      exact orderedOccupationMoment_le_pow transition V (hq.trans ENNReal.one_lt_top).ne
        hfirst n t ht x
    _ = _ := ENNReal.tsum_geometric q

/-- Iterate a uniform short-time exponential bound through the weighted
transition's Markov mass identity. The mass of `Q t x` is the path
expectation before integrating against a terminal observable. -/
theorem weighted_transition_mass_le_pow (Q : ℝ → X → Measure X) {τ : ℝ}
    (hτ : 0 < τ) {M : ℝ≥0∞}
    (hzero : ∀ x, Q 0 x Set.univ ≤ 1)
    (hshort : ∀ u ∈ Set.Icc 0 τ, ∀ x, Q u x Set.univ ≤ M)
    (hMarkov : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ x,
      Q (a + b) x Set.univ = ∫⁻ y, Q b y Set.univ ∂Q a x)
    (t : ℝ) (ht : 0 ≤ t) :
    ∃ n : ℕ, ∀ x, Q t x Set.univ ≤ M ^ n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (t / τ)
  have hnpos : 0 < (n : ℝ) := (div_nonneg ht hτ.le).trans_lt hn
  let u := t / (n : ℝ)
  have hu : u ∈ Set.Icc 0 τ :=
    ⟨div_nonneg ht hnpos.le, (div_le_iff₀ hnpos).2
      (by simpa only [mul_comm] using ((div_lt_iff₀ hτ).1 hn).le)⟩
  have htu : (n : ℝ) * u = t := by
    dsimp [u]
    field_simp
  have hstep (k : ℕ) : ∀ x, Q ((k : ℝ) * u) x Set.univ ≤ M ^ k := by
    induction k with
    | zero => simpa using hzero
    | succ k ih =>
      intro x
      have htime : ((k + 1 : ℕ) : ℝ) * u = u + (k : ℝ) * u := by push_cast; ring
      rw [htime, hMarkov _ _ hu.1 (mul_nonneg (Nat.cast_nonneg _) hu.1)]
      calc
        _ ≤ ∫⁻ _ : X, M ^ k ∂Q u x := lintegral_mono ih
        _ = M ^ k * Q u x Set.univ := lintegral_const _
        _ ≤ M ^ (k + 1) := by
          rw [pow_succ]
          have hx := hshort u hu x
          gcongr
  refine ⟨n, ?_⟩
  simpa only [htu] using hstep n

end C187
