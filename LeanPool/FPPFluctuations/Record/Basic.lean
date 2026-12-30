/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Record.Defs
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Classical.Final
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Induction.Step
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.OsTools
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Exponential scale, records and trial scales

The exponential scale of the centered passage time satisfies the classical upper bound.
The envelope controls that scale and gives a trial scale at every reference length.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Set
open scoped ENNReal Topology

namespace FPPFluctuations.Record

universe u

private theorem scale_bddBelow {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ) :
    BddBelow {a : ℝ | 0 < a ∧ ∫⁻ ω, ENNReal.ofReal (Real.exp (|Y ω| / a)) ∂P ≤ 2} :=
  ⟨0, fun _ ha => ha.1.le⟩

private theorem psiNorm_le_of_isOs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    {a : ℝ} (ha : 0 < a) (h : Cited.IsOs P 1 a (fun ω => |Y ω|)) : psiNorm P Y ≤ a := by
  apply csInf_le (scale_bddBelow P Y)
  exact ⟨ha, by simpa only [Real.rpow_one, max_eq_left (abs_nonneg (_ : ℝ))] using h.2⟩

private theorem isOs_of_psiNorm_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    (hY : AEMeasurable (fun ω => |Y ω|) P)
    (hne : {a : ℝ | 0 < a ∧ ∫⁻ ω, ENNReal.ofReal (Real.exp (|Y ω| / a)) ∂P ≤ 2}.Nonempty)
    {a : ℝ} (ha : psiNorm P Y < a) : Cited.IsOs P 1 a (fun ω => |Y ω|) := by
  obtain ⟨b, hb, hba⟩ := exists_lt_of_csInf_lt hne ha
  change 0 < b ∧ (∫⁻ ω, ENNReal.ofReal (Real.exp (|Y ω| / b)) ∂P) ≤ 2 at hb
  have h : Cited.IsOs P 1 b (fun ω => |Y ω|) :=
    ⟨hY, by simpa only [Real.rpow_one, max_eq_left (abs_nonneg (_ : ℝ))] using hb.2⟩
  exact h.mono_scale zero_le_one hb.1 hba.le

private theorem qScale_admissible (X : Setting.{u} 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s →
      0 < C * s ∧ Cited.IsOs X.P 1 (C * s) (fun ω => |X.TRV s ω - s|) := by
  obtain ⟨D, hD, hbound⟩ := Proofs.Induction.abs_TRV_sub_le X
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨D / Real.log 2, div_pos hD hlog, fun s hs => ?_⟩
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hCs : 0 < D / Real.log 2 * s := by positivity
  refine ⟨hCs, Proofs.Induction.isOs_one_of_le
    (Proofs.Induction.aemeasurable_abs_TRV_sub X s) hCs (ae_of_all _ fun ω => ?_)⟩
  convert hbound s hs0.le ω using 1
  calc
    D / Real.log 2 * s * Real.log 2 = (D / Real.log 2 * Real.log 2) * s := by ring
    _ = D * s := by rw [div_mul_cancel₀ _ hlog.ne']

private theorem qScale_set_nonempty (X : Setting.{u} 1) {s : ℝ} (hs : 1 ≤ s) :
    {a : ℝ | 0 < a ∧ ∫⁻ ω, ENNReal.ofReal (Real.exp (|X.TRV s ω - s| / a)) ∂X.P ≤ 2}.Nonempty := by
  obtain ⟨C, _, hC⟩ := qScale_admissible X
  exact ⟨C * s, (hC s hs).1,
    by simpa only [Real.rpow_one, max_eq_left (abs_nonneg (_ : ℝ))] using (hC s hs).2.2⟩

private theorem qScale_nonneg (X : Setting.{u} 1) {s : ℝ} (hs : 1 ≤ s) : 0 ≤ qScale X s :=
  le_csInf (qScale_set_nonempty X hs) fun _ ha => ha.1.le

theorem qScale_le_sqrt (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s → qScale X s ≤ C * Real.sqrt (s * Real.log (2 + s)) := by
  obtain ⟨C, hC, hclassical⟩ := Proofs.Induction.exists_isOs_abs_TRV_sub
    Proofs.Classical.classicalBoundsStatement_holds (m := 1) le_rfl X hnorm
  obtain ⟨ω₀⟩ : Nonempty X.Ω := nonempty_of_isProbabilityMeasure X.P
  have hM : 0 < M := hm.trans_le ((hX ω₀ 0).1.trans (hX ω₀ 0).2)
  refine ⟨max C M, hM.trans_le (le_max_right _ _), fun s hs => ?_⟩
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hlog : 0 < Real.log (2 + s) := Real.log_pos (by linarith)
  exact (psiNorm_le_of_isOs (by positivity) (hclassical s hs)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))

theorem lintegral_exp_le_two_qScale (X : Setting.{u} 1) {s : ℝ} (hq : 0 < qScale X s) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (|X.TRV s ω - s| / qScale X s)) ∂X.P ≤ 2 := by
  let q := qScale X s
  let Y : X.Ω → ℝ := fun ω => X.TRV s ω - s
  let A : Set ℝ := {a : ℝ | 0 < a ∧ ∫⁻ ω, ENNReal.ofReal (Real.exp (|Y ω| / a)) ∂X.P ≤ 2}
  have hne : A.Nonempty := by
    by_contra! h
    have hz : q = 0 := by
      change sInf A = 0
      rw [h, Real.sInf_empty]
    exact hq.ne' hz
  let a (n : ℕ) := q + 1 / ((n : ℝ) + 1)
  have haq (n : ℕ) : q < a n := lt_add_of_pos_right _ (by positivity)
  have ha (n : ℕ) : 0 < a n := hq.trans (haq n)
  have hat : Tendsto a atTop (𝓝 q) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := q)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hanti : Antitone a := by
    intro i j hij
    dsimp [a]
    gcongr
  let f (n : ℕ) (ω : X.Ω) := ENNReal.ofReal (Real.exp (|Y ω| / a n))
  have hY : AEMeasurable (fun ω => |Y ω|) X.P := Proofs.Induction.aemeasurable_abs_TRV_sub X s
  have hfm (n : ℕ) : AEMeasurable (f n) X.P :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable <|
      Real.continuous_exp.measurable.comp_aemeasurable (hY.div_const (a n))
  have hmono : Monotone f := fun i j hij ω =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_left (abs_nonneg _) (ha j) (hanti hij)))
  have hpoint (ω : X.Ω) : ENNReal.ofReal (Real.exp (|Y ω| / q)) = ⨆ n, f n ω := by
    have ht : Tendsto (fun n => f n ω) atTop (𝓝 (ENNReal.ofReal (Real.exp (|Y ω| / q)))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp <|
        (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.div hat hq.ne')
    exact tendsto_nhds_unique ht (tendsto_atTop_iSup fun i j hij => hmono hij ω)
  change ∫⁻ ω, ENNReal.ofReal (Real.exp (|Y ω| / q)) ∂X.P ≤ 2
  simp only [hpoint]
  rw [lintegral_iSup' hfm (ae_of_all _ fun ω i j hij => hmono hij ω)]
  refine iSup_le fun n => ?_
  have h := isOs_of_psiNorm_lt hY hne (haq n)
  simpa only [f, Real.rpow_one, max_eq_left (abs_nonneg (_ : ℝ))] using h.2

theorem abs_qScale_sub_le (X : Setting.{u} 1) {M : ℝ} (hM : X.IsUpperBound M) :
    ∃ C : ℝ, ∀ s t : ℝ, 1 ≤ s → 1 ≤ t → |qScale X s - qScale X t| ≤ C * |s - t| := by
  obtain ⟨ω₀⟩ : Nonempty X.Ω := nonempty_of_isProbabilityMeasure X.P
  obtain ⟨a, _, ha, hab⟩ := X.bounds
  have hM0 : 0 ≤ M := ha.le.trans ((hab ω₀ 0).1.trans (hM ω₀ 0))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C := (M + 1) / Real.log 2
  have hC : 0 < C := div_pos (by linarith) hlog
  have hone (s t : ℝ) (ht : 1 ≤ t) : qScale X s ≤ qScale X t + C * |s - t| := by
    by_cases hst : s = t
    · simp [hst]
    have hgap : 0 < C * |s - t| := mul_pos hC (abs_pos.mpr (sub_ne_zero.mpr hst))
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hqt : 0 < qScale X t + ε := add_pos_of_nonneg_of_pos (qScale_nonneg X ht) hε
    have hT := isOs_of_psiNorm_lt (Proofs.Induction.aemeasurable_abs_TRV_sub X t)
      (qScale_set_nonempty X ht) (lt_add_of_pos_right (qScale X t) hε)
    have hD : Cited.IsOs X.P 1 (C * |s - t|) (fun _ => (M + 1) * |s - t|) := by
      apply Proofs.Profiles.isOs_const hgap
      change _ ≤ (M + 1) / Real.log 2 * |s - t| * Real.log 2
      rw [mul_right_comm, div_mul_cancel₀ _ hlog.ne']
    have hsum := Proofs.Profiles.isOs_add hT hD hqt hgap
    have hbound := hsum.mono zero_le_one (add_pos hqt hgap)
      (Proofs.Induction.aemeasurable_abs_TRV_sub X s) (ae_of_all _ fun ω => by
        have hdist : |X.TRV s ω - X.TRV t ω| ≤ M * |s - t| := by
          simpa only [Setting.TRV, dist_self, zero_add, Infra.TimeConstant.dist_smul_e₁] using
            Proofs.Profiles.abs_passTime_sub_le hM hM0 ω 0 (s • e₁) 0 (t • e₁)
        calc
          |X.TRV s ω - s| ≤ |X.TRV t ω - t| + |(X.TRV s ω - X.TRV t ω) - (s - t)| := by
            rw [show X.TRV s ω - s = (X.TRV t ω - t) + ((X.TRV s ω - X.TRV t ω) - (s - t)) by ring]
            exact abs_add_le _ _
          _ ≤ |X.TRV t ω - t| + (M + 1) * |s - t| := by
            rw [add_mul, one_mul]
            refine add_le_add le_rfl ?_
            calc
              _ ≤ |X.TRV s ω - X.TRV t ω| + |s - t| := by
                simpa only [sub_eq_add_neg, abs_neg] using
                  (abs_add_le (X.TRV s ω - X.TRV t ω) (-(s - t)))
              _ ≤ _ := add_le_add hdist le_rfl)
    rw [add_right_comm (qScale X t) (C * |s - t|) ε]
    change psiNorm X.P (fun ω => X.TRV s ω - s) ≤ _
    exact psiNorm_le_of_isOs (add_pos hqt hgap) hbound
  refine ⟨C, fun s t hs ht => abs_le.mpr ⟨?_, ?_⟩⟩
  · have h := hone t s hs
    rw [abs_sub_comm t s] at h
    linarith only [h]
  · have h := hone s t ht
    linarith only [h]

private theorem ratio_bddAbove (X : Setting.{u} 1) (t : ℝ) :
    BddAbove (range fun v : Icc (1 : ℝ) t => qScale X v / (v : ℝ) ^ rhoExp) := by
  obtain ⟨C, hC, hbound⟩ := qScale_admissible X
  refine ⟨C * t, ?_⟩
  rintro _ ⟨v, rfl⟩
  have hpow : 1 ≤ (v : ℝ) ^ rhoExp := Real.one_le_rpow v.property.1 (by norm_num [rhoExp])
  exact (div_le_self (qScale_nonneg X v.property.1) hpow).trans <|
    (psiNorm_le_of_isOs (hbound v v.property.1).1 (hbound v v.property.1).2).trans
      (mul_le_mul_of_nonneg_left v.property.2 hC.le)

theorem qScale_le_envelope (X : Setting.{u} 1) {s : ℝ} (hs : 1 ≤ s) : qScale X s ≤ envelope X s :=
  by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hp : 0 < s ^ rhoExp := Real.rpow_pos_of_pos hs0 _
  have h := le_ciSup (ratio_bddAbove X s) (⟨s, hs, le_rfl⟩ : Icc (1 : ℝ) s)
  change qScale X s / s ^ rhoExp ≤ _ at h
  rw [envelope, mul_comm]
  exact (div_le_iff₀ hp).mp (h.trans (le_max_right _ _))

theorem envelope_le_trialQ (X : Setting.{u} 1) {s L : ℝ} (hs : 1 ≤ s) (hsL : s ≤ L) :
    envelope X s ≤ trialQ L (envelope X L) s := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hL0 : 0 < L := hs0.trans_le hsL
  have hnonempty : Nonempty (Icc (1 : ℝ) s) := ⟨⟨s, hs, le_rfl⟩⟩
  have hsup : (⨆ v : Icc (1 : ℝ) s, qScale X v / (v : ℝ) ^ rhoExp) ≤
      ⨆ v : Icc (1 : ℝ) L, qScale X v / (v : ℝ) ^ rhoExp := by
    refine ciSup_le fun v => ?_
    exact le_ciSup (ratio_bddAbove X L) (⟨v, v.property.1, v.property.2.trans hsL⟩ : Icc (1 : ℝ) L)
  rw [trialQ, envelope, envelope, Real.div_rpow hs0.le hL0.le, ← mul_assoc,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hL0 _).ne']
  exact mul_le_mul_of_nonneg_left (max_le_max le_rfl hsup) (Real.rpow_nonneg hs0.le _)

theorem trialScale_envelope (X : Setting.{u} 1) {L : ℝ} (hL : 1 ≤ L) : TrialScale X L (envelope X
  L) := by
  refine ⟨hL, ?_, fun s hs hsL => (qScale_le_envelope X hs).trans (envelope_le_trialQ X hs hsL)⟩
  rw [envelope]
  exact le_mul_of_one_le_right (Real.rpow_nonneg (zero_le_one.trans hL) _) (le_max_left _ _)

theorem isRecord_of_newMax (X : Setting.{u} 1) {n : ℝ} (hn : 1 ≤ n)
    (hmax : ∀ u, 1 ≤ u → u ≤ n → qScale X u / u ^ ((1 : ℝ) / 3) ≤ qScale X n / n ^ ((1 : ℝ) / 3))
    (hbig : n ^ rhoExp ≤ qScale X n) : IsRecord X n := by
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have hp : 0 < n ^ rhoExp := Real.rpow_pos_of_pos hn0 _
  have hnonempty : Nonempty (Icc (1 : ℝ) n) := ⟨⟨n, hn, le_rfl⟩⟩
  have hratio (v : Icc (1 : ℝ) n) : qScale X v / (v : ℝ) ^ rhoExp ≤ qScale X n / n ^ rhoExp := by
    have hv0 : 0 < (v : ℝ) := zero_lt_one.trans_le v.property.1
    have hdiff : 0 ≤ (1 : ℝ) / 3 - rhoExp := by norm_num [rhoExp]
    have hc : 0 ≤ qScale X n / n ^ ((1 : ℝ) / 3) :=
      div_nonneg (qScale_nonneg X hn) (Real.rpow_nonneg hn0.le _)
    calc
      _ = qScale X v / (v : ℝ) ^ ((1 : ℝ) / 3) * (v : ℝ) ^ ((1 : ℝ) / 3 - rhoExp) := by
        rw [Real.rpow_sub hv0, ← mul_div_assoc,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos hv0 _).ne']
      _ ≤ qScale X n / n ^ ((1 : ℝ) / 3) * n ^ ((1 : ℝ) / 3 - rhoExp) :=
        mul_le_mul (hmax v v.property.1 v.property.2) (Real.rpow_le_rpow hv0.le v.property.2 hdiff)
          (Real.rpow_nonneg hv0.le _) hc
      _ = _ := by
        rw [Real.rpow_sub hn0, ← mul_div_assoc,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn0 _).ne']
  refine ⟨hn, le_antisymm (qScale_le_envelope X hn) ?_⟩
  rw [envelope, mul_comm, ← le_div_iff₀ hp]
  exact max_le ((le_div_iff₀ hp).mpr (by simpa only [one_mul] using hbig)) (ciSup_le hratio)

private theorem sqrt_mul_log_le_rpow {s : ℝ} (hs : 1 ≤ s) :
    Real.sqrt (s * Real.log (2 + s)) ≤ 2 * s ^ ((3 : ℝ) / 4) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hlog : Real.log (2 + s) ≤ 4 * s ^ ((1 : ℝ) / 2) := by
    calc
      _ ≤ (2 + s) ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) :=
        Real.log_le_rpow_div (by positivity) (by norm_num)
      _ ≤ (4 * s) ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) := by
        gcongr
        linarith
      _ = _ := by
        simp only [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          h4]
        ring
  calc
    _ ≤ Real.sqrt (s * (4 * s ^ ((1 : ℝ) / 2))) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog hs0.le)
    _ = _ := by
      rw [show s * (4 * s ^ ((1 : ℝ) / 2)) = 4 * (s * s ^ ((1 : ℝ) / 2)) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
      congr 1
      rw [show s * s ^ ((1 : ℝ) / 2) = s ^ ((3 : ℝ) / 2) by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hs0, Real.rpow_one],
        Real.sqrt_eq_rpow, ← Real.rpow_mul hs0.le]
      norm_num

theorem tendsto_envelope_div (X : Setting.{u} 1) (hnorm : X.IsNormalized) {m M : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) :
    Filter.Tendsto (fun t => envelope X t / t) Filter.atTop (nhds 0) := by
  obtain ⟨C, hC, hb⟩ := qScale_le_sqrt m M X hnorm hm hX
  let D := max 1 (2 * C)
  have hD : 1 ≤ D := le_max_left _ _
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hpow (t : ℝ) (ht : 1 ≤ t) : 1 ≤ t ^ ((3 : ℝ) / 4 - rhoExp) :=
    Real.one_le_rpow ht (by norm_num [rhoExp])
  have hub (t : ℝ) (ht : 1 ≤ t) : envelope X t ≤ D * t ^ ((3 : ℝ) / 4) := by
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hnonempty : Nonempty (Icc (1 : ℝ) t) := ⟨⟨t, ht, le_rfl⟩⟩
    have hsup : (⨆ v : Icc (1 : ℝ) t, qScale X v / (v : ℝ) ^ rhoExp) ≤
        D * t ^ ((3 : ℝ) / 4 - rhoExp) := by
      refine ciSup_le fun v => ?_
      have hv : 0 < (v : ℝ) := zero_lt_one.trans_le v.property.1
      calc
        _ ≤ (D * (v : ℝ) ^ ((3 : ℝ) / 4)) / (v : ℝ) ^ rhoExp := by
          apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hv.le _)
          calc
            _ ≤ C * Real.sqrt ((v : ℝ) * Real.log (2 + v)) := hb v v.property.1
            _ ≤ C * (2 * (v : ℝ) ^ ((3 : ℝ) / 4)) :=
              mul_le_mul_of_nonneg_left (sqrt_mul_log_le_rpow v.property.1) hC.le
            _ ≤ _ := by
              rw [← mul_assoc, mul_comm C 2]
              exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hv.le _)
        _ = D * (v : ℝ) ^ ((3 : ℝ) / 4 - rhoExp) := by
          rw [Real.rpow_sub hv, mul_div_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hv.le v.property.2 (by norm_num [rhoExp])) hD0
    rw [envelope]
    calc
      _ ≤ t ^ rhoExp * (D * t ^ ((3 : ℝ) / 4 - rhoExp)) :=
        mul_le_mul_of_nonneg_left
          (max_le (hD.trans (le_mul_of_one_le_right hD0 (hpow t ht))) hsup)
          (Real.rpow_nonneg ht0.le _)
      _ = _ := by
        rw [mul_left_comm, ← Real.rpow_add ht0, add_sub_cancel]
  have htop : Tendsto (fun t : ℝ => D * t ^ (-(1 : ℝ) / 4)) atTop (𝓝 0) := by
    simpa only [mul_zero, neg_div] using
      (tendsto_const_nhds (x := D)).mul (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 : ℝ) / 4))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact div_nonneg (((trialScale_envelope X ht).2.1).trans' (Real.rpow_nonneg (zero_le_one.trans
      ht) _))
      (zero_le_one.trans ht)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    calc
      _ ≤ (D * t ^ ((3 : ℝ) / 4)) / t := div_le_div_of_nonneg_right (hub t ht) ht0.le
      _ = _ := by
        rw [mul_div_assoc, ← Real.rpow_sub_one ht0.ne']
        norm_num

end FPPFluctuations.Record
