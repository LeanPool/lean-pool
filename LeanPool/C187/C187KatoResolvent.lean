/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.SuccPred.IntervalSucc

/-! # Resolvent bounds from the planar Kato condition -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace C187

private theorem lintegral_shifted_occupation_le {X : Type*} [MeasurableSpace X]
    {Q : ℝ × X → ℝ≥0∞} (hQ : Measurable Q)
    (P : ℝ → X → Measure X)
    (hprob : ∀ s > 0, ∀ x, IsProbabilityMeasure (P s x))
    (hsemi : ∀ s > 0, ∀ t > 0, ∀ x, Q (s + t, x) = ∫⁻ y, Q (t, y) ∂P s x)
    {T : ℝ} (hT : 0 < T) {q : ℝ≥0∞}
    (hocc : ∀ x, (∫⁻ t in Ioc (0 : ℝ) T, Q (t, x)) ≤ q) (x : X) (n : ℕ) :
    (∫⁻ t in Ioc ((n : ℝ) * T) ((↑(n + 1) : ℝ) * T), Q (t, x)) ≤ q := by
  by_cases hn : n = 0
  · simpa [hn] using hocc x
  let s : ℝ := n * T
  have hs : 0 < s := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hT
  have htime : Measurable (fun t : ℝ ↦ Q (t, x)) := hQ.comp (measurable_id.prodMk measurable_const)
  have hpre : (fun t : ℝ ↦ s + t) ⁻¹' Ioc (n * T) (↑(n + 1) * T) = Ioc (0 : ℝ) T := by
    ext t
    simp only [mem_preimage, mem_Ioc, Nat.cast_add, Nat.cast_one]
    change s < s + t ∧ s + t ≤ (↑n + 1) * T ↔ _
    rw [add_mul, one_mul, ← show s = ↑n * T from rfl]
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hshift := (measurePreserving_add_left (volume : Measure ℝ) s).setLIntegral_comp_preimage
    (s := Ioc (n * T) (↑(n + 1) * T)) measurableSet_Ioc htime
  rw [hpre] at hshift
  rw [← hshift]
  calc
    (∫⁻ t in Ioc (0 : ℝ) T, Q (s + t, x)) =
      ∫⁻ t in Ioc (0 : ℝ) T, ∫⁻ y, Q (t, y) ∂P s x := by
        apply lintegral_congr_ae
        exact (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _
          (fun t ht ↦ hsemi s hs t ht.1 x))
    _ = ∫⁻ y, (∫⁻ t in Ioc (0 : ℝ) T, Q (t, y) ∂volume) ∂P s x := by
      let _ := hprob s hs x
      exact lintegral_lintegral_swap (f := fun t y ↦ Q (t, y)) hQ.aemeasurable
    _ ≤ ∫⁻ _ : X, q ∂P s x := lintegral_mono hocc
    _ = q := by
      let _ := hprob s hs x
      simp

/-- From the uniform short-time occupation estimate for a positive Markov
semigroup to its discounted occupation estimate. The explicit rate
log 2 / T bounds the full time integral by twice the short-time bound. -/
theorem discounted_occupation_le {X : Type*} [MeasurableSpace X]
    {Q : ℝ × X → ℝ≥0∞} (hQ : Measurable Q)
    (P : ℝ → X → Measure X)
    (hprob : ∀ s > 0, ∀ x, IsProbabilityMeasure (P s x))
    (hsemi : ∀ s > 0, ∀ t > 0, ∀ x, Q (s + t, x) = ∫⁻ y, Q (t, y) ∂P s x)
    {T : ℝ} (hT : 0 < T) {q : ℝ≥0∞}
    (hocc : ∀ x, (∫⁻ t in Ioc (0 : ℝ) T, Q (t, x)) ≤ q) (x : X) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(Real.log 2 / T) * t)) * Q (t, x))
      ≤ 2 * q := by
  let rate := Real.log 2 / T
  let J : ℕ → Set ℝ := fun n ↦ Ioc (n * T) (↑(n + 1) * T)
  have hrate : 0 ≤ rate := (div_pos (Real.log_pos (by norm_num)) hT).le
  have hJ : ⋃ n, J n = Ioi 0 := by
    have hb : ¬ BddAbove (range (fun n : ℕ ↦ (n : ℝ) * T)) := by
      rintro ⟨b, hb⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (b / T)
      have hnb : b < (n : ℝ) * T := (div_lt_iff₀ hT).mp hn
      exact (not_lt_of_ge (hb (mem_range_self n))) hnb
    simpa [J] using iUnion_Ioc_map_succ_eq_Ioi (α := ℕ)
      (f := fun n ↦ (n : ℝ) * T) (by
        intro n
        simp only [Nat.bot_eq_zero, CharP.cast_eq_zero, zero_mul]
        exact mul_nonneg (Nat.cast_nonneg _) hT.le) hb
  have hbase : ENNReal.ofReal (Real.exp (-rate * T)) = (2 : ℝ≥0∞)⁻¹ := by
    rw [show -rate * T = -(Real.log 2) by dsimp [rate]; rw [neg_mul, div_mul_cancel₀ _ hT.ne'],
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
  have horigin (n : ℕ) :
      ENNReal.ofReal (Real.exp (-rate * (↑n * T))) = ((2 : ℝ≥0∞)⁻¹) ^ n := by
    rw [show -rate * (↑n * T) = (n : ℝ) * (-rate * T) by ring,
      Real.exp_natCast_mul, ENNReal.ofReal_pow (Real.exp_nonneg _), hbase]
  change (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-rate * t)) * Q (t, x)) ≤ _
  rw [← hJ]
  refine (lintegral_iUnion_le J _).trans ?_
  calc
    (∑' n : ℕ, ∫⁻ t in J n, ENNReal.ofReal (Real.exp (-rate * t)) * Q (t, x))
        ≤ ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ n * q := by
      apply tsum_le_tsum
      intro n
      calc
        (∫⁻ t in J n, ENNReal.ofReal (Real.exp (-rate * t)) * Q (t, x))
            ≤ ∫⁻ t in J n, ((2 : ℝ≥0∞)⁻¹) ^ n * Q (t, x) := by
          apply setLIntegral_mono' measurableSet_Ioc
          intro t ht
          apply mul_le_mul_left
          rw [← horigin]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonpos_left ht.1.le (neg_nonpos.mpr hrate)))
        _ = ((2 : ℝ≥0∞)⁻¹) ^ n * ∫⁻ t in J n, Q (t, x) := by
          have hslice : Measurable (fun t : ℝ ↦ Q (t, x)) :=
            hQ.comp (measurable_id.prodMk measurable_const)
          exact lintegral_const_mul _ hslice
        _ ≤ ((2 : ℝ≥0∞)⁻¹) ^ n * q :=
          mul_le_mul_right (lintegral_shifted_occupation_le hQ P hprob hsemi hT hocc x n) _
    _ = 2 * q := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]

/-- The positive kernel obtained by the Laplace transform of a positive heat
kernel with respect to time. -/
noncomputable def discountedHeatKernel {X : Type*} (H : ℝ × (X × X) → ℝ≥0∞) (rate : ℝ)
    (ab : X × X) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-rate * t)) * H (t, ab)

theorem measurable_discountedHeatKernel {X : Type*} [MeasurableSpace X]
    {H : ℝ × (X × X) → ℝ≥0∞} (hH : Measurable H) (rate : ℝ) :
    Measurable (discountedHeatKernel H rate) := by
  exact Measurable.lintegral_prod_left' ((by fun_prop :
    Measurable (fun p : ℝ × (X × X) ↦ ENNReal.ofReal (Real.exp (-rate * p.1)))).mul hH)

theorem discountedHeatKernel_symmetric {X : Type*}
    {H : ℝ × (X × X) → ℝ≥0∞}
    (hsymm : ∀ t > 0, ∀ x y, H (t, (x, y)) = H (t, (y, x))) (rate : ℝ) (x y : X) :
    discountedHeatKernel H rate (x, y) = discountedHeatKernel H rate (y, x) := by
  unfold discountedHeatKernel
  apply lintegral_congr_ae
  exact (ae_restrict_iff' measurableSet_Ioi).mpr
    (ae_of_all _ (fun t ht ↦ congrArg
      (fun a : ℝ≥0∞ ↦ ENNReal.ofReal (Real.exp (-rate * t)) * a) (hsymm t ht x y)))

/-- The resolvent kernel row against the potential-weighted measure is the
discounted heat occupation. This identity includes unbounded potentials. -/
theorem discountedHeatKernel_weighted_row {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {W : X → ℝ≥0∞} (hW : Measurable W)
    {H : ℝ × (X × X) → ℝ≥0∞} (hH : Measurable H) (rate : ℝ) (x : X) :
    (∫⁻ y, W y * discountedHeatKernel H rate (x, y) ∂μ) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-rate * t)) * ∫⁻ y, W y * H (t, (x,
          y)) ∂μ := by
  have hslice : Measurable (fun p : ℝ × X ↦ H (p.1, (x, p.2))) :=
    hH.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hdisc : Measurable (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-rate * t))) := by fun_prop
  unfold discountedHeatKernel
  calc
    (∫⁻ y, W y * (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-rate * t)) * H (t, (x, y))) ∂μ) =
      ∫⁻ y, (∫⁻ t in Ioi (0 : ℝ), W y * (ENNReal.ofReal (Real.exp (-rate * t)) * H (t, (x,
          y))) ∂volume) ∂μ := by
        apply lintegral_congr
        intro y
        have hy : Measurable (fun t : ℝ ↦ H (t, (x, y))) :=
          hslice.comp (measurable_id.prodMk measurable_const)
        exact (lintegral_const_mul _ (hdisc.mul hy)).symm
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y,
          W y * (ENNReal.ofReal (Real.exp (-rate * t)) * H (t, (x, y))) ∂μ := by
      exact (lintegral_lintegral_swap
        (f := fun t y ↦ W y * (ENNReal.ofReal (Real.exp (-rate * t)) * H (t, (x, y))))
        ((hW.comp measurable_snd).mul ((hdisc.comp measurable_fst).mul hslice)).aemeasurable).symm
    _ = _ := by
      apply lintegral_congr
      intro t
      have ht : Measurable (fun y ↦ W y * H (t, (x, y))) :=
        hW.mul (hslice.comp (measurable_const.prodMk measurable_id))
      rw [← lintegral_const_mul _ ht]
      apply lintegral_congr
      intro y
      ac_rfl

end C187
