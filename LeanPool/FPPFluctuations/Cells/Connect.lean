/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Record.Defs
public import LeanPool.FPPFluctuations.Strip.Defs
import LeanPool.FPPFluctuations.Cells.Connect.Geometry
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Induction.Tools
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Localization.LocalSteps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dyadic connections at a trial scale

The axis-aligned connection bound from `paper/growth.tex`, lines 204–209.
The geometric projection error is quadratic in the transverse bound.
-/

public section

open IsotropicVariance IsotropicVariance.Paper IsotropicVariance.Paper.Proofs.Profiles
open FPPFluctuations.Record MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

namespace FPPFluctuations.Cells

universe u

private lemma connect_exponent_pos : 0 < rhoExp := by norm_num [rhoExp]

private lemma connect_trialQ_one_le {X : Setting.{u} 1} {L A s : ℝ} (h : TrialScale X L A)
    (hs : 1 ≤ s) : 1 ≤ trialQ L A s := by
  have hL : 0 < L := zero_lt_one.trans_le h.1
  have hsL : 0 ≤ s / L := div_nonneg (zero_le_one.trans hs) hL.le
  calc
    1 ≤ s ^ rhoExp := Real.one_le_rpow hs connect_exponent_pos.le
    _ = (s / L) ^ rhoExp * L ^ rhoExp := by
      rw [← Real.mul_rpow hsL hL.le, div_mul_cancel₀ _ hL.ne']
    _ ≤ trialQ L A s :=
      mul_le_mul_of_nonneg_left h.2.1 (Real.rpow_nonneg hsL _)

private lemma connect_step_bound (X : Setting.{u} 1) {L A t : ℝ} (h : TrialScale X L A)
    (ht : 16 ≤ t) (htL : t ≤ L) (j : ℕ) (hj : 8 ≤ genScale t j) (p q : Pt 1)
    (hlo : 1 / 3 * genScale t j ≤ dist p q) (hhi : dist p q ≤ genScale t j) :
    Cited.IsOs X.P 1 (2 * ((2 : ℝ) ^ (-rhoExp)) ^ j * trialQ L A t)
      (fun ω => X.passTime ω p q - dist p q) := by
  let s := dist p q
  have hs : 1 ≤ s := by dsimp [s]; linarith only [hj, hlo]
  have htpos : 0 < t := by linarith only [ht]
  have hL : 0 < L := htpos.trans_le htL
  have hgen : genScale t j ≤ t := by
    unfold genScale
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))) htpos.le
  have hq := h.2.2 s hs (hhi.trans (hgen.trans htL))
  have hQ : 0 < trialQ L A s := zero_lt_one.trans_le (connect_trialQ_one_le h hs)
  let Y : X.Ω → ℝ := fun ω => |X.TRV s ω - s|
  let S : Set ℝ := {b | 0 < b ∧ ∫⁻ ω, ENNReal.ofReal (Real.exp (Y ω / b)) ∂X.P ≤ 2}
  have hY : AEMeasurable Y X.P := Proofs.Induction.aemeasurable_abs_TRV_sub X s
  obtain ⟨K, hK, hdet⟩ := Proofs.Induction.abs_TRV_sub_le X
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let b₀ := K * s / Real.log 2
  have hb₀ : 0 < b₀ := by dsimp [b₀]; positivity
  have hb₀os := isOs_const (P := X.P) (c := K * s) hb₀
    (by dsimp [b₀]; rw [div_mul_cancel₀ _ hlog.ne'])
  have hy₀ := hb₀os.mono zero_le_one hb₀ hY (ae_of_all _ (hdet s (zero_le_one.trans hs)))
  have hS : S.Nonempty := ⟨b₀, hb₀, by
    simpa only [Y, Real.rpow_one, max_eq_left (abs_nonneg (_ : ℝ))] using hy₀.2⟩
  have hlt : sInf S < 2 * trialQ L A s := hq.trans_lt (by linarith only [hQ])
  obtain ⟨b, hb, hba⟩ := exists_lt_of_csInf_lt hS hlt
  have hbpos : 0 < b := hb.1
  have hbos : Cited.IsOs X.P 1 b Y := ⟨hY, by
    simpa only [Y, Real.rpow_one, max_eq_left (abs_nonneg (_ : ℝ))] using hb.2⟩
  have habs : Cited.IsOs X.P 1 (2 * trialQ L A s)
      (fun ω => |X.passTime ω p q - s|) :=
    isOs_passTime_of_TRV le_rfl (f := fun z => |z - s|) (by fun_prop) p q
      (hbos.mono_scale zero_le_one hbpos hba.le)
  have hexc := habs.mono zero_le_one (by positivity)
    ((aemeasurable_passTime p q).sub_const s) (ae_of_all _ fun _ => le_abs_self _)
  have hdecay : ((2 : ℝ) ^ (-rhoExp)) ^ j = (((2 : ℝ) ^ j)⁻¹) ^ rhoExp := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      Real.inv_rpow (by positivity), ← Real.rpow_natCast 2 j,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
    congr 1
    ring
  have hQA : 0 ≤ A := (Real.rpow_nonneg hL.le _).trans h.2.1
  apply hexc.mono_scale zero_le_one (by positivity)
  have hpow := Real.rpow_le_rpow (div_nonneg dist_nonneg hL.le)
    (div_le_div_of_nonneg_right hhi hL.le) connect_exponent_pos.le
  have hEq : genScale t j / L = ((2 : ℝ) ^ j)⁻¹ * (t / L) := by
    unfold genScale
    ring
  calc
    2 * trialQ L A s ≤ 2 * trialQ L A (genScale t j) := by
      unfold trialQ
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hQA) (by norm_num)
    _ = _ := by
      rw [trialQ, hEq, Real.mul_rpow (by positivity) (div_nonneg htpos.le hL.le), hdecay, trialQ]
      ring

private lemma connect_norm_tr (v : Pt 1) : ‖Pt.tr v‖ = |Strip.trv v| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
  rfl

private lemma connect_norm_le (v : Pt 1) : ‖v‖ ≤ |Pt.lon v| + |Strip.trv v| := by
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  have h := norm_sq_eq_lon_tr v
  rw [connect_norm_tr, ← sq_abs (Pt.lon v)] at h
  nlinarith only [h, mul_nonneg (abs_nonneg (Pt.lon v)) (abs_nonneg (Strip.trv v))]

private lemma connect_norm_perp (v : Pt 1) : ‖perp e₁ v‖ = |Strip.trv v| := by
  have hinner := Proofs.Localization.inner_e₁ v
  have hl : Pt.lon (perp e₁ v) = 0 := by
    simp only [perp, hinner, Pt.lon_sub, Pt.lon_smul, Pt.lon_e₁, mul_one, sub_self]
  have hv : Pt.tr (perp e₁ v) = Pt.tr v := by
    simp only [perp, Pt.tr_sub, Pt.tr_smul, Pt.tr_e₁, smul_zero, sub_zero]
  have h := norm_sq_eq_lon_tr (perp e₁ v)
  rw [hl, hv, zero_pow two_ne_zero, zero_add, connect_norm_tr] at h
  exact (pow_left_inj₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).1 h

private lemma connect_abs_transverse {z : Pt 1} {y₀ β : ℝ}
    (hz : |Strip.trv z - y₀| ≤ β) : |Strip.trv z| ≤ |y₀| + β := by
  have ha := abs_add_le (Strip.trv z - y₀) y₀
  rw [sub_add_cancel] at ha
  linarith only [ha, hz]

private lemma connect_longitudinal_bounds {z : Pt 1} {t α : ℝ}
    (ht : 0 ≤ t) (hα : α ≤ t / 16) (hz : |Pt.lon z - t| ≤ α) :
    0 ≤ Pt.lon z ∧ Pt.lon z ≤ t + α := by
  have h := abs_le.mp hz
  constructor <;> linarith only [ht, hα, h.1, h.2]

private lemma connect_narrow (X : Setting.{u} 1) {M L A t α w : ℝ} (hM : X.IsUpperBound M)
    (hM0 : 0 ≤ M) (htrial : TrialScale X L A) (ht : 16 ≤ t) (htL : t ≤ L)
    (hα : 0 ≤ α) (hαt : α ≤ t / 16) (hw : 0 ≤ w) (hwt : w ≤ t / 16) :
    ∃ V : X.Ω → ℝ, Cited.IsOs X.P 1
        ((16 * connectSeries ((2 : ℝ) ^ (-rhoExp)) + (9 * (M + 1) + 1) / Real.log 2) *
          trialQ L A t) V ∧
      (∀ ω, 0 ≤ V ω) ∧ ∀ ω z, |Pt.lon z - t| ≤ α → |Strip.trv z| ≤ w →
        X.passTime ω 0 z - Pt.lon z ≤ V ω + w ^ 2 / t := by
  let g := AffineIsometryEquiv.constVAdd ℝ (Pt 1) (t • (e₁ : Pt 1))
  let r : Fin 1 → ℝ := fun _ => w
  have hg (y : Pt 1) : g y = t • e₁ + y := rfl
  have hg0 : g 0 = 0 + t • e₁ := by rw [hg, add_zero, zero_add]
  have htr (y : Pt 1) : Pt.tr (g y) = Pt.tr y := by
    rw [hg, Pt.tr_add, Pt.tr_smul, Pt.tr_e₁, smul_zero, zero_add]
  have hrad (v : Pt 1) (hv : v ∈ stdBox α r) : ‖v‖ ≤ t / 8 := by
    have h := add_le_add hv.1 (hv.2 0)
    exact (connect_norm_le v).trans (h.trans (by dsimp [r]; linarith only [hαt, hwt]))
  have hline (z : Pt 1) (hz : z ∈ g '' stdBox α r) : ‖perp e₁ (z - 0)‖ ≤ w := by
    obtain ⟨v, hv, rfl⟩ := hz
    rw [sub_zero, connect_norm_perp, Strip.trv, htr]
    exact hv.2 0
  have ha : 0 < (2 : ℝ) ^ (-rhoExp) := Real.rpow_pos_of_pos (by norm_num) _
  have ha₁ : (2 : ℝ) ^ (-rhoExp) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos connect_exponent_pos)
  obtain ⟨V, hV, hV0, hpoint⟩ := connect_box_bound X hM hM0 ht
    (connect_trialQ_one_le htrial (by linarith only [ht])) ha ha₁ norm_e₁ hg0 hα
    (fun _ => hw) hrad hline (connect_step_bound X htrial ht htL)
  refine ⟨V, ?_, hV0, fun ω z hz₁ hz₂ => ?_⟩
  · norm_num at hV
    exact hV
  · let y := z - t • (e₁ : Pt 1)
    have hgy : g y = z := by rw [hg]; dsimp [y]; abel
    have hy : y ∈ stdBox α r := by
      refine ⟨?_, fun k => ?_⟩
      · simpa only [y, Pt.lon_sub, Pt.lon_smul, Pt.lon_e₁, mul_one] using hz₁
      · have hk : k = 0 := Subsingleton.elim _ _
        rw [hk]
        simpa only [y, Pt.tr_sub, Pt.tr_smul, Pt.tr_e₁, smul_zero, sub_zero, Strip.trv, r]
          using hz₂
    simpa only [hgy, sub_zero, Proofs.Localization.inner_e₁] using hpoint ω y hy

private lemma connect_deterministic_bound (X : Setting.{u} 1) {M t α w : ℝ}
    (hM : X.IsUpperBound M) (hM0 : 0 ≤ M) (ht : 0 ≤ t) (hα : α ≤ t / 16)
    (ω : X.Ω) (z : Pt 1) (hz : |Pt.lon z - t| ≤ α) (hw : |Strip.trv z| ≤ w) :
    X.passTime ω 0 z - Pt.lon z ≤ M * (t + α + w) := by
  have hl := connect_longitudinal_bounds ht hα hz
  have hl' : |Pt.lon z| ≤ t + α := (abs_of_nonneg hl.1).symm ▸ hl.2
  have hnorm := (connect_norm_le z).trans (add_le_add hl' hw)
  have hdist : dist (0 : Pt 1) z ≤ t + α + w := by
    rwa [dist_comm, dist_zero_right]
  have hpass := (passTime_le_mul_dist hM hM0 ω 0 z).trans
    (mul_le_mul_of_nonneg_left hdist hM0)
  linarith only [hpass, hl.1]

private lemma connect_rectangle_aemeasurable (X : Setting.{u} 1) {M b k : ℝ}
    (hM : X.IsUpperBound M) (B : Set (Pt 1))
    (hdet : ∀ ω (z : B), X.passTime ω 0 z - Pt.lon (z : Pt 1) ≤ b) :
    AEMeasurable (fun ω => max 0 (⨆ z : B, (X.passTime ω 0 z - Pt.lon (z : Pt 1)) - k)) X.P := by
  apply aemeasurable_const.max
  refine aemeasurable_iSup_of_continuous
    (F := fun ω (z : B) => (X.passTime ω 0 z - Pt.lon (z : Pt 1)) - k)
    (fun ω => ?_) (fun ω => ?_) (fun z => ?_)
  · have hl : Continuous (Pt.lon : Pt 1 → ℝ) :=
      WithLp.continuous_fst 2 ℝ (EuclideanSpace ℝ (Fin 1))
    exact (((continuous_passTime hM ω).comp (continuous_const.prodMk continuous_subtype_val)).sub
      (hl.comp continuous_subtype_val)).sub continuous_const
  · refine ⟨b - k, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact sub_le_sub_right (hdet ω z) k
  · exact ((aemeasurable_passTime 0 (z : Pt 1)).sub_const (Pt.lon (z : Pt 1))).sub_const k

private lemma connect_wide_allowance {M t α w : ℝ} (hM0 : 0 ≤ M) (ht0 : 0 < t)
    (hαt : α ≤ t / 16) (hwide : t / 16 ≤ w) : M * (t + α + w) ≤ 288 * M * (w ^ 2 / t) := by
  have hw0 : 0 ≤ w := (by positivity : 0 ≤ t / 16).trans hwide
  have h1 : t ≤ 256 * (w ^ 2 / t) := by
    have hh := pow_le_pow_left₀ (show 0 ≤ t / 16 by positivity) hwide 2
    rw [← mul_div_assoc, le_div_iff₀ ht0]
    nlinarith only [hh]
  have h2 : w ≤ 16 * (w ^ 2 / t) := by
    have hh := mul_le_mul_of_nonneg_right hwide hw0
    rw [← mul_div_assoc, le_div_iff₀ ht0]
    nlinarith only [hh]
  have hh : t + α + w ≤ 288 * (w ^ 2 / t) := by
    linarith only [h1, h2, hαt]
  calc
    _ ≤ M * (288 * (w ^ 2 / t)) := mul_le_mul_of_nonneg_left hh hM0
    _ = _ := by ring

/-- This constant bounds the finite sum of generation maxima and the terminal cost. -/
private noncomputable def connectConstant (M : ℝ) : ℝ :=
  16 * connectSeries ((2 : ℝ) ^ (-rhoExp)) + (9 * (M + 1) + 1) / Real.log 2

private lemma connect_constant_pos {M : ℝ} (hM : 0 ≤ M) : 0 < connectConstant M := by
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have ha : 0 < (2 : ℝ) ^ (-rhoExp) := Real.rpow_pos_of_pos (by norm_num) _
  have ha₁ := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
    (neg_neg_of_pos connect_exponent_pos)
  have hseries : 0 ≤ connectSeries ((2 : ℝ) ^ (-rhoExp)) := by
    simpa only [Finset.range_zero, Finset.sum_empty] using connect_sum_le_series ha ha₁ 0
  unfold connectConstant
  positivity

private lemma connect_rectangle_bound (X : Setting.{u} 1) {M L A t α w C : ℝ}
    (hM : X.IsUpperBound M) (hM0 : 0 ≤ M) (htrial : TrialScale X L A)
    (ht : 16 ≤ t) (htL : t ≤ L) (hα : 0 ≤ α) (hαt : α ≤ t / 16) (hw : 0 ≤ w)
    (hC1 : 1 ≤ C) (hCM : 288 * M ≤ C) (hC₀ : connectConstant M ≤ C)
    (B : Set (Pt 1)) [Nonempty B] (hlon : ∀ z : B, |Pt.lon (z : Pt 1) - t| ≤ α)
    (htr : ∀ z : B, |Strip.trv z| ≤ w) :
    Cited.IsOs X.P 1 (C * trialQ L A t) (fun ω => max 0
      (⨆ z : B, (X.passTime ω 0 z - Pt.lon (z : Pt 1)) - C * (w ^ 2 / t))) := by
  have ht0 : 0 < t := by linarith only [ht]
  have hQ : 0 < trialQ L A t :=
    zero_lt_one.trans_le (connect_trialQ_one_le htrial (by linarith only [ht]))
  have hscale : 0 < C * trialQ L A t := mul_pos (zero_lt_one.trans_le hC1) hQ
  have hdet (ω : X.Ω) (z : B) :=
    connect_deterministic_bound X hM hM0 ht0.le hαt ω z (hlon z) (htr z)
  have hmeas := connect_rectangle_aemeasurable (k := C * (w ^ 2 / t)) X hM B hdet
  by_cases hnarrow : w ≤ t / 16
  · obtain ⟨V, hV, hV0, hv⟩ := connect_narrow X hM hM0 htrial ht htL hα hαt hw hnarrow
    have hVs := hV.mono_scale zero_le_one (mul_pos (connect_constant_pos hM0) hQ)
      (mul_le_mul_of_nonneg_right hC₀ hQ.le)
    refine hVs.mono zero_le_one hscale hmeas (ae_of_all _ fun ω => ?_)
    apply max_le (hV0 ω)
    apply ciSup_le
    intro z
    have hpoint := hv ω z (hlon z) (htr z)
    have hc := mul_le_mul_of_nonneg_right hC1 (div_nonneg (sq_nonneg w) ht0.le)
    linarith only [hpoint, hc]
  · have hd := (connect_wide_allowance hM0 ht0 hαt (le_of_not_ge hnarrow)).trans
      (mul_le_mul_of_nonneg_right hCM (div_nonneg (sq_nonneg w) ht0.le))
    have hz : 0 ≤ (C * trialQ L A t) * Real.log 2 :=
      mul_nonneg hscale.le (Real.log_nonneg (by norm_num))
    refine (isOs_const (P := X.P) (c := 0) hscale hz).mono zero_le_one hscale hmeas
      (ae_of_all _ fun ω => ?_)
    exact max_le le_rfl (ciSup_le fun z : B => sub_nonpos.mpr ((hdet ω z).trans hd))

/-- At a trial scale the longitudinal excess of the passage time has a uniform
exponential bound after subtracting the quadratic transverse allowance. -/
theorem connect_of_trialScale (m M : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (X : Setting.{u} 1)
    (_ : X.IsNormalized) (_ : 0 < m) (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ),
    TrialScale X L A → ∀ t : ℝ, 16 ≤ t → t ≤ L → ∀ D : ℝ, 0 ≤ D →
    ∀ (α β y₀ : ℝ), 0 ≤ α → α ≤ t / 16 → 0 ≤ β → |y₀| + β ≤ D * trialW L A t →
      Cited.IsOs X.P 1 (C * trialQ L A t) (fun ω => max 0
        (⨆ z : {z : Pt 1 // |Pt.lon z - t| ≤ α ∧ |Strip.trv z - y₀| ≤ β},
          (X.passTime ω 0 z - Pt.lon (z : Pt 1)) - C * D ^ 2 * trialQ L A t)) := by
  let C := max (max 1 (288 * M)) (connectConstant M)
  have hC1 : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCM : 288 * M ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC₀ : connectConstant M ≤ C := le_max_right _ _
  refine ⟨C, zero_lt_one.trans_le hC1,
    fun X _ hm hρ L A htrial t ht htL D hD α β y₀ hα hαt hβ hw => ?_⟩
  obtain ⟨ω₀⟩ : Nonempty X.Ω := nonempty_of_isProbabilityMeasure X.P
  have hM : X.IsUpperBound M := fun ω z => (hρ ω z).2
  have hM0 : 0 ≤ M := hm.le.trans ((hρ ω₀ 0).1.trans (hρ ω₀ 0).2)
  have ht0 : 0 < t := by linarith only [ht]
  let w := D * trialW L A t
  have hw0 : 0 ≤ w := mul_nonneg hD (Real.sqrt_nonneg _)
  have hQ : 0 ≤ trialQ L A t :=
    zero_le_one.trans (connect_trialQ_one_le htrial (by linarith only [ht]))
  have hw₂ : C * (w ^ 2 / t) = C * D ^ 2 * trialQ L A t := by
    have h : w ^ 2 / t = D ^ 2 * trialQ L A t := by
      dsimp [w, trialW]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg ht0.le hQ)]
      apply (div_eq_iff ht0.ne').2
      ring
    rw [h, mul_assoc]
  let B : Set (Pt 1) := {z | |Pt.lon z - t| ≤ α ∧ |Strip.trv z - y₀| ≤ β}
  have : Nonempty B := ⟨⟨Strip.pt t y₀, by
    simpa [B, Strip.pt, Strip.trv, PiLp.single_apply] using And.intro hα hβ⟩⟩
  have h := connect_rectangle_bound X hM hM0 htrial ht htL hα hαt hw0 hC1 hCM hC₀ B
    (fun z => z.property.1) (fun z => (connect_abs_transverse z.property.2).trans hw)
  rw [hw₂] at h
  exact h

end FPPFluctuations.Cells
