/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Predicates
import LeanPool.FPPFluctuations.Curvature.Found.Predicates.Probability
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Measurable witness events for overwhelming probability and logarithmic cutoff bounds for the
marks estimates.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace FPPCurvature

/-- A possibly nonmeasurable good set has a measurable subset with the same bound on its complement.
-/
theorem ends_measurableWitness {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {E : Set Ω} {r : ℝ≥0∞} (h : P Eᶜ ≤ r) :
    ∃ G : Set Ω, MeasurableSet G ∧ P Gᶜ ≤ r ∧ G ⊆ E := by
  refine ⟨(toMeasurable P Eᶜ)ᶜ, (measurableSet_toMeasurable P _).compl, ?_, ?_⟩
  · rw [compl_compl, measure_toMeasurable]
    exact h
  · exact compl_subset_comm.mp (subset_toMeasurable P Eᶜ)

/-- Almost-sure predicates hold everywhere on a measurable set with null complement. -/
theorem ends_measurableWitness_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) :
    ∃ G : Set Ω, MeasurableSet G ∧ P Gᶜ = 0 ∧ ∀ ω ∈ G, p ω := by
  obtain ⟨G, hG, hnull, hsub⟩ :=
    ends_measurableWitness P (r := 0) (ae_iff.mp hp).le
  exact ⟨G, hG, le_antisymm hnull bot_le, fun ω hω => hsub hω⟩

/-- Convert a FOUND overwhelming-probability bound to measurable witnesses. -/
theorem ends_measurableWitness_of_holdsWOP {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {len : ι → ℕ} {E : ι → Set Ω} (h : HoldsWOP P len E)
    (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ι, ∃ G : Set Ω, MeasurableSet G ∧
      P Gᶜ ≤ ENNReal.ofReal (C * (len i : ℝ) ^ (-D)) ∧ G ⊆ E i := by
  obtain ⟨C, hC, hi⟩ := h D hD
  exact ⟨C, hC, fun i => ends_measurableWitness P (hi i)⟩

/-- The good events may depend on the index, with a common tail constant at each exponent. -/
theorem ends_measurableWitness_biInter_finset {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : Finset ι} {E : ι → Set Ω} {n C₀ A C D : ℝ}
    (hn : 0 < n) (hC : 0 ≤ C) (hcard : (S.card : ℝ) ≤ C₀ * n ^ A)
    (h : ∀ i ∈ S, P (E i)ᶜ ≤ ENNReal.ofReal (C * n ^ (-(D + A)))) :
    ∃ G : Set Ω, MeasurableSet G ∧ P Gᶜ ≤ ENNReal.ofReal (C₀ * C * n ^ (-D)) ∧
      ∀ ω ∈ G, ∀ i ∈ S, ω ∈ E i := by
  have hbound : P (⋂ i ∈ S, E i)ᶜ ≤ ENNReal.ofReal (C₀ * C * n ^ (-D)) := by
    calc
      P (⋂ i ∈ S, E i)ᶜ = P (⋃ i ∈ S, (E i)ᶜ) := by rw [compl_iInter₂]
      _ ≤ ∑ i ∈ S, P (E i)ᶜ := measure_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ S, ENNReal.ofReal (C * n ^ (-(D + A))) := Finset.sum_le_sum h
      _ = ENNReal.ofReal ((S.card : ℝ) * (C * n ^ (-(D + A)))) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((C₀ * n ^ A) * (C * n ^ (-(D + A)))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (by positivity))
      _ = ENNReal.ofReal (C₀ * C * n ^ (-D)) := by
        rw [mul_mul_mul_comm C₀, ← Real.rpow_add hn]
        congr 3
        ring
  obtain ⟨G, hG, htail, hsub⟩ := ends_measurableWitness P hbound
  exact ⟨G, hG, htail, fun ω hω i hi => Set.mem_iInter₂.mp (hsub hω) i hi⟩

/-- Intersect two witness events at a shared exponent, adding their tail constants. -/
theorem ends_measurableWitness_inter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G H : Set Ω} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hG : MeasurableSet G) (hH : MeasurableSet H)
    (h : P Gᶜ ≤ ENNReal.ofReal a) (h' : P Hᶜ ≤ ENNReal.ofReal b) :
    MeasurableSet (G ∩ H) ∧ P (G ∩ H)ᶜ ≤ ENNReal.ofReal (a + b) := by
  refine ⟨hG.inter hH, ?_⟩
  rw [compl_inter, ENNReal.ofReal_add ha hb]
  exact (measure_union_le _ _).trans (add_le_add h h')

theorem ends_eventually_log_rpow_le (A : ℝ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ n : ℝ in atTop, Real.log n ^ A ≤ c * n ^ a := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop A ha).def hc,
    eventually_ge_atTop (0 : ℝ)] with n hn hn₀
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hn₀ _)] at hn
  exact (le_abs_self _).trans hn

theorem ends_eventually_mul_log_rpow_le {A B C : ℝ} (hAB : A < B) :
    ∀ᶠ n : ℝ in atTop, C * Real.log n ^ A ≤ Real.log n ^ B := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hAB)).comp Real.tendsto_log_atTop
  filter_upwards [ht.eventually_ge_atTop C,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with n hn hlog
  change C ≤ Real.log n ^ (B - A) at hn
  have hpos : 0 < Real.log n := zero_lt_one.trans_le hlog
  calc
    _ ≤ Real.log n ^ (B - A) * Real.log n ^ A :=
      mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hpos.le _)
    _ = _ := by rw [← Real.rpow_add hpos, sub_add_cancel]

theorem ends_eventually_stretchedExp_log_le_rpow {c κ D : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    ∀ᶠ n : ℝ in atTop, Real.exp (-c * (Real.log n ^ (2 / κ)) ^ κ) ≤ n ^ (-D) := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (D / c)),
    eventually_ge_atTop (1 : ℝ)] with n hn hn₁
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn₁
  have hlogD : D ≤ c * Real.log n := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hn) |>.trans_eq
    (mul_comm _ _)
  rw [← Real.rpow_mul hlog, div_mul_cancel₀ _ hκ.ne', Real.rpow_two,
    Real.rpow_def_of_pos (zero_lt_one.trans_le hn₁)]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_right hlogD hlog]

theorem ends_eventually_pow_nat {p : ℕ} (hp : 0 < p) {f : ℝ → Prop}
    (h : ∀ᶠ n : ℝ in atTop, f n) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → f ((k : ℝ) ^ p) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge N
  refine ⟨k₀, fun k hk => hN _ (hk₀.trans ?_)⟩
  exact_mod_cast hk.trans (Nat.le_self_pow hp.ne' _)

end FPPCurvature
