/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Record.Defs
import LeanPool.FPPFluctuations.Record.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Compact

/-!
# New maxima of the normalized exponential scale

Compact-interval maximizers supply records with divergent lengths and divergent
normalized scale when the normalized scale is unbounded (`paper/growth.tex`, l.797).
-/

public section

open FPPFluctuations.Record
open IsotropicVariance IsotropicVariance.Paper Filter Set

namespace FPPFluctuations.Final

universe u

private theorem continuousOn_qScale_div_rpow (X : Setting.{u} 1) {M : ℝ}
    (hM : X.IsUpperBound M) :
    ContinuousOn (fun s : ℝ => qScale X s / s ^ ((1 : ℝ) / 3)) (Ici 1) := by
  obtain ⟨C, hC⟩ := abs_qScale_sub_le X hM
  have hq : ContinuousOn (qScale X) (Ici 1) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := C.toNNReal) fun s hs t ht => ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal']
    exact (hC s t hs ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  exact hq.div (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 : ℝ) / 3)).continuousOn
    (fun s hs => (Real.rpow_pos_of_pos (zero_lt_one.trans_le hs) _).ne')

/-- **New maxima** (l.797): if `q(n)/n^{1/3}` is unbounded there are diverging records at which this
ratio attains a new maximum tending to infinity. -/
theorem exists_newMax_seq (X : Setting.{u} 1) {M : ℝ} (hM : X.IsUpperBound M)
    (hunb : ¬ ∃ C : ℝ, ∀ s : ℝ, 1 ≤ s → qScale X s ≤ C * s ^ ((1 : ℝ) / 3)) :
    ∃ n : ℕ → ℝ, Tendsto n atTop atTop ∧ (∀ k, IsRecord X (n k)) ∧
      (∀ k, ∀ v : ℝ, 1 ≤ v → v ≤ n k →
        qScale X v / v ^ ((1 : ℝ) / 3) ≤ qScale X (n k) / (n k) ^ ((1 : ℝ) / 3)) ∧
      Tendsto (fun k => qScale X (n k) / (n k) ^ ((1 : ℝ) / 3)) atTop atTop := by
  let f (s : ℝ) := qScale X s / s ^ ((1 : ℝ) / 3)
  have hmax (t : ℝ) (ht : 1 ≤ t) : ∃ s ∈ Icc 1 t, IsMaxOn f (Icc 1 t) s :=
    isCompact_Icc.exists_isMaxOn ⟨1, le_rfl, ht⟩
      ((continuousOn_qScale_div_rpow X hM).mono fun _ hz => hz.1)
  have hex (k : ℕ) : ∃ s : ℝ, 1 ≤ s ∧ (∀ v, 1 ≤ v → v ≤ s → f v ≤ f s) ∧ (k : ℝ) + 1 ≤ f s := by
    obtain ⟨t, ht, hlarge⟩ : ∃ t : ℝ, 1 ≤ t ∧ (k : ℝ) + 1 < f t := by
      by_contra! h
      apply hunb
      exact ⟨(k : ℝ) + 1, fun t ht =>
        (div_le_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) _)).mp (h t ht)⟩
    obtain ⟨s, hs, hst⟩ := hmax t ht
    exact ⟨s, hs.1, fun v hv hvs => hst ⟨hv, hvs.trans hs.2⟩,
      hlarge.le.trans (hst ⟨ht, le_rfl⟩)⟩
  choose n hn hnew hlarge using hex
  have hratio : Tendsto (fun k => f (n k)) atTop atTop :=
    tendsto_atTop_mono (fun k => (le_add_of_nonneg_right zero_le_one).trans (hlarge k))
      tendsto_natCast_atTop_atTop
  refine ⟨n, ?_, ?_, hnew, hratio⟩
  · refine tendsto_atTop.2 fun t => ?_
    obtain ⟨s, _, hst⟩ := hmax (max 1 t) (le_max_left _ _)
    filter_upwards [hratio.eventually_ge_atTop (f s + 1)] with k hk
    by_contra! hkt
    have hbound : f (n k) ≤ f s := hst ⟨hn k, hkt.le.trans (le_max_right _ _)⟩
    linarith only [hk, hbound]
  · intro k
    apply isRecord_of_newMax X (hn k) (hnew k)
    have hq : (n k) ^ ((1 : ℝ) / 3) ≤ qScale X (n k) := by
      have h := (le_add_of_nonneg_left (Nat.cast_nonneg k)).trans (hlarge k)
      simpa only [one_mul] using
        (le_div_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hn k)) _)).mp h
    exact (Real.rpow_le_rpow_of_exponent_le (hn k) (by norm_num [rhoExp])).trans hq

end FPPFluctuations.Final
