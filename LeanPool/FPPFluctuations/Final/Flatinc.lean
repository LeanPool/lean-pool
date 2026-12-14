/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Shift.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanPool.FPPFluctuations.Shift.Main
import LeanPool.FPPFluctuations.Strip.Metric
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Labels.Geometry
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-!
# Spatial increments of flat passage times

The uniform contact-mass bound and Proposition `shift` control unit increments.
A deterministic Lipschitz bound treats the last step in the telescoping argument
(`paper/growth.tex`, l.792–795).
-/

public section

open FPPFluctuations.Strip FPPFluctuations.Array FPPFluctuations.Shift
open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set
open scoped ENNReal

namespace FPPFluctuations.Final

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- Pure telescoping (l.794–795): unit steps while the gap exceeds one, then the last step. -/
theorem le_of_unit_steps {G : ℝ → ℝ} {K B b : ℝ} (hK : 0 ≤ K)
    (hstep : ∀ a : ℝ, a + 1 < b → G a - G (a + 1) ≤ K)
    (hlast : ∀ a : ℝ, a < b → b ≤ a + 1 → G a ≤ B) :
    ∀ a : ℝ, a < b → G a ≤ K * (b - a) + B := by
  have hbounded (k : ℕ) : ∀ a : ℝ, a < b → b - a ≤ k → G a ≤ K * (b - a) + B := by
    induction k with
    | zero =>
        intro a ha hgap
        simp only [Nat.cast_zero] at hgap
        exact (not_le_of_gt (sub_pos.mpr ha) hgap).elim
    | succ k ih =>
        intro a ha hgap
        by_cases h : a + 1 < b
        · have hs := hstep a h
          have ht := ih (a + 1) h (by
            rw [Nat.cast_succ] at hgap
            linarith only [hgap])
          calc
            G a ≤ K + G (a + 1) := by linarith only [hs]
            _ ≤ K + (K * (b - (a + 1)) + B) := add_le_add_right ht K
            _ = K * (b - a) + B := by ring
        · exact (hlast a ha (le_of_not_gt h)).trans
            (le_add_of_nonneg_left (mul_nonneg hK (sub_nonneg.mpr ha.le)))
  intro a ha
  obtain ⟨k, hk⟩ := exists_nat_ge (b - a)
  exact hbounded k a ha hk

/-- `J(h)` is nondecreasing in `h` (contacts at `h` are contacts at `h' ≥ h`). -/
theorem contactMass_mono (X : Setting.{u} 1) {m M : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) {h h' : ℝ}
    (hh : h ≤ h') : contactMass X hm hX n a b hn hab h ≤ contactMass X hm hX n a b hn hab h' := by
  unfold contactMass
  refine lintegral_mono fun c => lintegral_mono fun ω => tsum_le_tsum fun p => ?_
  apply indicator_le_indicator_of_subset _ (fun _ => (zero_le : 0 ≤ (1 : ℝ≥0∞))) p
  rintro i ⟨hi, hcost, ⟨x, hx, hdistx, hA⟩, ⟨y, hy, hdisty, hB⟩⟩
  exact ⟨hi, hcost.trans (add_le_add_right hh _), ⟨x, hx, hdistx.trans hh, hA⟩,
    ⟨y, hy, hdisty.trans hh, hB⟩⟩

private theorem abs_flatRV_sub_le (X : Setting.{u} 1) {m M : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) {n : ℝ} (hn : 1 ≤ n)
    (a b : ℝ) (ω : X.Ω) :
    |flatRV X M n a ω - flatRV X M n b ω| ≤ M * |a - b| := by
  have hσ : DensityBounds m M (X.ρ ω) :=
    ⟨hm, X.measurable_ρ.comp (measurable_const.prodMk measurable_id),
      fun x => (hX ω x).1, fun x => (hX ω x).2⟩
  have ha := pt_zero_mem_strip (zero_le_one.trans hn) a
  have hb := pt_zero_mem_strip (zero_le_one.trans hn) b
  have hd : dist (pt 0 a) (pt 0 b) = |a - b| := by
    apply (pow_left_inj₀ dist_nonneg (abs_nonneg _) two_ne_zero).1
    rw [Proofs.Labels.dist_sq_of_lon_sub
      (show Pt.lon (pt 0 b) - Pt.lon (pt 0 a) = 0 from sub_self (0 : ℝ)), zero_pow two_ne_zero,
        zero_add]
    change ‖EuclideanSpace.single (0 : Fin 1) b - EuclideanSpace.single 0 a‖ ^ 2 = _
    rw [← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs, abs_sub_comm]
  change |toTerminal M (X.ρ ω) n (pt 0 a) - toTerminal M (X.ρ ω) n (pt 0 b)| ≤ _
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h := (toTerminal_le_add hσ hb ha).trans
      (add_le_add_left (stripDist_le_mul_dist hσ hb ha) _)
    rw [dist_comm, hd] at h
    linarith only [h]
  · have h := (toTerminal_le_add hσ ha hb).trans
      (add_le_add_left (stripDist_le_mul_dist hσ ha hb) _)
    rw [hd] at h
    linarith only [h]

private theorem integral_sq_flatRV_sub_le_of_gap_le_one (X : Setting.{u} 1) {m M : ℝ}
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (hM : 0 ≤ M)
    {n a b : ℝ} (hn : 1 ≤ n) (hab : a < b) (hgap : b ≤ a + 1) :
    ∫ ω, (flatRV X M n a ω - flatRV X M n b ω) ^ 2 ∂X.P ≤ M ^ 2 := by
  have hd : |a - b| ≤ 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hab.le)]
    linarith only [hgap]
  have hpoint (ω : X.Ω) : (flatRV X M n a ω - flatRV X M n b ω) ^ 2 ≤ M ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg hM]
      exact (abs_flatRV_sub_le X hm hX hn a b ω).trans (mul_le_of_le_one_right hM hd))
  calc
    _ ≤ ∫ _ : X.Ω, M ^ 2 ∂X.P :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
        (ae_of_all _ hpoint)
    _ = M ^ 2 := by simp

/-- (flatinc) conditional on the conclusion of Proposition `boundJ` (l.734–737). -/
theorem integral_sq_flatRV_sub_le_of_boundJ (m M : ℝ) (X : Setting.{u} 1)
    (A : SquareArray X.toNoiseModel) (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (hJ : ∃ C h₁ : ℝ, ∀ (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (h : ℝ), h₁ ≤ h →
      contactMass X hm hX n a b hn hab h ≤ ENNReal.ofReal (C * h ^ C)) :
    ∃ C : ℝ, ∀ n : ℝ, 1 ≤ n → ∀ a b : ℝ,
      ∫ ω, (flatRV X M n a ω - flatRV X M n b ω) ^ 2 ∂X.P ≤ C * (1 + |a - b|) := by
  obtain ⟨h₀, D, _, hD, hshift⟩ := shift_increment m M
  obtain ⟨C, h₁, hJ⟩ := hJ
  obtain ⟨ω₀⟩ : Nonempty X.Ω := nonempty_of_isProbabilityMeasure X.P
  have hM : 0 ≤ M := hm.le.trans ((hX ω₀ 0).1.trans (hX ω₀ 0).2)
  let h := max h₀ h₁
  let L := max 0 (C * h ^ C)
  let E := D * L
  have hE : 0 ≤ E := mul_nonneg hD.le (le_max_left _ _)
  let K := max (2 * E) (M ^ 2)
  have hK : 0 ≤ K := (sq_nonneg _).trans (le_max_right _ _)
  refine ⟨K, fun n hn a b => ?_⟩
  let G (a b : ℝ) := ∫ ω, (flatRV X M n a ω - flatRV X M n b ω) ^ 2 ∂X.P
  change G a b ≤ _
  have hstep (a b : ℝ) (hab1 : a + 1 < b) : G a b - G (a + 1) b ≤ K := by
    have hab : a < b := by linarith only [hab1]
    have hmass : contactMass X hm hX n a b hn hab h₀ ≤ ENNReal.ofReal L :=
      (contactMass_mono X hm hX n a b hn hab (le_max_left _ _)).trans <|
        (hJ n a b hn hab h (le_max_right _ _)).trans
          (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    have hinc : ENNReal.ofReal ((1 / 2) * (G a b - G (a + 1) b)) ≤ ENNReal.ofReal E := by
      rw [ENNReal.ofReal_mul hD.le]
      exact (hshift X A hm hX n a b hn hab hab1).trans (mul_le_mul_right hmass _)
    have hreal := (ENNReal.ofReal_le_ofReal_iff hE).mp hinc
    exact (show G a b - G (a + 1) b ≤ 2 * E by linarith only [hreal]).trans (le_max_left _ _)
  have hordered (a b : ℝ) (hab : a < b) : G a b ≤ K * (1 + |a - b|) := by
    calc
      G a b ≤ K * (b - a) + K :=
        le_of_unit_steps (B := K) hK (fun x => hstep x b)
          (fun x hxb hgap =>
            (integral_sq_flatRV_sub_le_of_gap_le_one X hm hX hM hn hxb hgap).trans
              (le_max_right _ _)) a hab
      _ = K * (1 + |a - b|) := by
        rw [abs_of_nonpos (sub_nonpos.mpr hab.le)]
        ring
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hordered a b hab
  · simp [G, hK]
  · have hsym : G a b = G b a := by
      unfold G
      exact integral_congr_ae (ae_of_all _ fun ω => by ring)
    rw [hsym, abs_sub_comm]
    exact hordered b a hba

end FPPFluctuations.Final
