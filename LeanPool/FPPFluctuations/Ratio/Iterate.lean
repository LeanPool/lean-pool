/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Defs
public import LeanPool.FPPFluctuations.Exp.Defs
import LeanPool.FPPFluctuations.Many.Rise
import LeanPool.FPPFluctuations.Record.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Sequences

/-!
# Growth of the envelope from the fixed-ratio bound

The lower bound follows from monotonicity of the normalized envelope.
For the upper bound, a sequence violating the bound at one fixed factor yields
diverging records. Compactness of the two ratios gives a limit to which the
fixed-ratio inequality applies. We then iterate the fixed-factor estimate.
See Proposition `ratio` in `paper/growth.tex`, lines 324 and 348–353.
-/

public section

open IsotropicVariance IsotropicVariance.Paper Filter Set
open FPPFluctuations.Arr FPPFluctuations.Exp FPPFluctuations.Record
open scoped Topology

namespace FPPFluctuations.Ratio

universe u

private theorem iterate_envelope_pos (X : Setting.{u} 1) {s : ℝ} (hs : 1 ≤ s) :
    0 < envelope X s :=
  (Real.rpow_pos_of_pos (zero_lt_one.trans_le hs) _).trans_le (trialScale_envelope X hs).2.1

/-- The lower bound of (growth) ("immediate", l.324). -/
theorem rpow_mul_envelope_le (X : Setting.{u} 1) {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) :
    (t / s) ^ rhoExp * envelope X s ≤ envelope X t := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have ht0 : 0 < t := hs0.trans_le hst
  have h := mul_le_mul_of_nonneg_left (envelope_le_trialQ X hs hst)
    (Real.rpow_nonneg (div_nonneg ht0.le hs0.le) rhoExp)
  rw [trialQ, ← mul_assoc, ← Real.mul_rpow (div_nonneg ht0.le hs0.le)
    (div_nonneg hs0.le ht0.le), div_mul_div_cancel₀ hs0.ne',
    div_self ht0.ne', Real.one_rpow, one_mul] at h
  exact h

private theorem iterate_envelope_le (X : Setting.{u} 1) {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) :
    envelope X s ≤ envelope X t :=
  (le_mul_of_one_le_left (iterate_envelope_pos X hs).le
    (Real.one_le_rpow ((le_div_iff₀ (zero_lt_one.trans_le hs)).mpr (by rwa [one_mul]))
      (by norm_num [rhoExp]))).trans (rpow_mul_envelope_le X hs hst)

/-- Locate a record realizing the normalized envelope at the right endpoint. -/
private theorem iterate_exists_record_max (X : Setting.{u} 1) {M : ℝ} (hM : X.IsUpperBound M)
    {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t)
    (hrise : envelope X s / s ^ rhoExp < envelope X t / t ^ rhoExp) :
    ∃ L, s < L ∧ L ≤ t ∧ IsRecord X L ∧ envelope X t = (t / L) ^ rhoExp * envelope X L := by
  let f (v : ℝ) := qScale X v / v ^ rhoExp
  obtain ⟨D, hD⟩ := abs_qScale_sub_le X hM
  have hLip : LipschitzOnWith ⟨max D 0, le_max_right _ _⟩ (qScale X) (Icc 1 t) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    simp only [Real.dist_eq]
    exact (hD x y hx.1 hy.1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have hp (v : ℝ) (hv : 1 ≤ v) : 0 < v ^ rhoExp :=
    Real.rpow_pos_of_pos (zero_lt_one.trans_le hv) _
  have hcont : ContinuousOn f (Icc 1 t) :=
    hLip.continuousOn.div (Real.continuous_rpow_const (by norm_num [rhoExp])).continuousOn
      (fun v hv => (hp v hv.1).ne')
  have ht := hs.trans hst
  obtain ⟨L, hL, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨1, le_rfl, ht⟩ hcont
  have hmax' (v : ℝ) (hv : v ∈ Icc 1 t) : f v ≤ f L := hmax hv
  obtain ⟨r, hsr, hrt, hrec⟩ := Many.exists_isRecord_of_lt X hM hs hst hrise
  have hfloor : 1 ≤ f L := by
    refine le_trans ?_ (hmax' r ⟨hs.trans hsr.le, hrt⟩)
    rw [show f r = envelope X r / r ^ rhoExp from congrArg (· / r ^ rhoExp) hrec.2]
    exact (le_div_iff₀ (hp r hrec.1)).mpr
      (by simpa only [one_mul] using (trialScale_envelope X hrec.1).2.1)
  have hnorm (v : ℝ) (hv : 1 ≤ v) (hLv : L ≤ v) : f L ≤ envelope X v / v ^ rhoExp := by
    apply (div_le_iff₀ (hp L hL.1)).mpr
    calc
      qScale X L ≤ trialQ v (envelope X v) L := (trialScale_envelope X hv).2.2 L hL.1 hLv
      _ = envelope X v / v ^ rhoExp * L ^ rhoExp := by
        rw [trialQ, Real.div_rpow (zero_lt_one.trans_le hL.1).le (zero_lt_one.trans_le hv).le]
        ring
  have heq : envelope X t / t ^ rhoExp = f L := by
    refine le_antisymm ?_ (hnorm t ht hL.2)
    have : Nonempty (Icc (1 : ℝ) t) := ⟨⟨1, le_rfl, ht⟩⟩
    rw [envelope, mul_comm, mul_div_cancel_right₀ _ (hp t ht).ne']
    exact max_le hfloor (ciSup_le fun v => hmax' v v.property)
  have hsL : s < L := by
    by_contra! hLs
    exact (not_le_of_gt (heq ▸ hrise)) (hnorm s hs hLs)
  have hq : envelope X t = (t / L) ^ rhoExp * qScale X L := by
    rw [Real.div_rpow (zero_lt_one.trans_le ht).le (zero_lt_one.trans_le hL.1).le,
      div_mul_eq_mul_div, mul_comm (t ^ rhoExp), ← div_mul_eq_mul_div]
    exact (div_eq_iff (hp t ht).ne').mp heq
  have hrecord : IsRecord X L := by
    refine ⟨hL.1, le_antisymm (qScale_le_envelope X hL.1) ?_⟩
    have h := rpow_mul_envelope_le X hL.1 hL.2
    rw [hq] at h
    exact (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos (div_pos (zero_lt_one.trans_le ht)
      (zero_lt_one.trans_le hL.1)) _)).mp h
  exact ⟨L, hsL, hL.2, hrecord, hq.trans (congrArg _ hrecord.2)⟩

private theorem iterate_exists_factor {C : ℝ} (hC : 0 < C) :
    ∃ b : ℝ, 1 < b ∧ C * b ^ ((1 : ℝ) / 2) * Real.log (2 * b) < b ^ ((7 : ℝ) / 10) := by
  let d : ℝ := 1 / 10
  have hd : 0 < d := by norm_num [d]
  have hlarge := (tendsto_rpow_atTop hd).eventually_gt_atTop (C * 2 ^ d / d)
  obtain ⟨b, hb, hlarge⟩ :=
    ((eventually_gt_atTop (1 : ℝ)).and hlarge).exists
  have hb0 : 0 < b := zero_lt_one.trans hb
  refine ⟨b, hb, ?_⟩
  calc
    _ ≤ C * b ^ ((1 : ℝ) / 2) * ((2 * b) ^ d / d) :=
      mul_le_mul_of_nonneg_left (Real.log_le_rpow_div (by positivity) hd) (by positivity)
    _ = b ^ ((1 : ℝ) / 2) * b ^ d * (C * 2 ^ d / d) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hb0.le]
      ring
    _ < b ^ ((1 : ℝ) / 2) * b ^ d * b ^ d := by
      exact mul_lt_mul_of_pos_left hlarge (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hb0, ← Real.rpow_add hb0]
      norm_num [d]

private theorem iterate_limit_factor {a b : ℝ} (hb : 1 < b) (ha : 0 < a) (hab : 1 / b ≤ a) :
    (b * a) ^ rhoExp * a ^ (-(1 / 2 : ℝ)) ≤ b ^ ((1 : ℝ) / 2) := by
  have hb0 := zero_lt_one.trans hb
  have hinv : a⁻¹ ≤ b := by
    exact (inv_le_comm₀ ha hb0).mpr (by simpa only [one_div] using hab)
  calc
    _ = b ^ rhoExp * (a⁻¹) ^ ((1 : ℝ) / 2 - rhoExp) := by
      rw [Real.mul_rpow hb0.le ha.le, mul_assoc, ← Real.rpow_add ha,
        ← Real.rpow_neg_eq_inv_rpow, neg_sub]
      congr 2
    _ ≤ b ^ rhoExp * b ^ ((1 : ℝ) / 2 - rhoExp) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (inv_nonneg.mpr ha.le) hinv
        (by norm_num [rhoExp])) (Real.rpow_nonneg hb0.le _)
    _ = _ := by rw [← Real.rpow_add hb0, add_sub_cancel]

private theorem iterate_growth_of_step (X : Setting.{u} 1) {b T : ℝ} (hb : 1 < b)
    (hT : 1 ≤ T) (hstep : ∀ t : ℝ, T ≤ t →
      envelope X (b * t) ≤ b ^ ((7 : ℝ) / 10) * envelope X t) :
    ∃ C : ℝ, 0 < C ∧ EnvelopeGrowth X C := by
  let β : ℝ := 7 / 10
  have hβ : 0 ≤ β := by norm_num [β]
  have hb0 := zero_lt_one.trans hb
  let D := envelope X T / envelope X 1
  have hD : 1 ≤ D :=
    (one_le_div (iterate_envelope_pos X le_rfl)).mpr (iterate_envelope_le X le_rfl hT)
  have hlarge (s t : ℝ) (hs : T ≤ s) (hst : s ≤ t) :
      envelope X t ≤ b ^ β * (t / s) ^ β * envelope X s := by
    have hs₁ := hT.trans hs
    have hs0 := zero_lt_one.trans_le hs₁
    have hpow (n : ℕ) : envelope X (b ^ n * s) ≤ (b ^ n : ℝ) ^ β * envelope X s := by
      induction n with
      | zero => simp only [pow_zero, one_mul, Real.one_rpow, le_refl]
      | succ n ih =>
        have hbs : s ≤ b ^ n * s :=
          le_mul_of_one_le_left hs0.le (one_le_pow₀ hb.le)
        rw [pow_succ', mul_assoc, Real.mul_rpow hb0.le (pow_nonneg hb0.le _), mul_assoc]
        exact (hstep _ (hs.trans hbs)).trans
          (mul_le_mul_of_nonneg_left ih (Real.rpow_nonneg hb0.le _))
    obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((one_le_div hs0).mpr hst) hb
    have hlast : t ≤ b ^ (n + 1) * s := (div_le_iff₀ hs0).mp hn'.le
    calc
      _ ≤ envelope X (b ^ (n + 1) * s) := iterate_envelope_le X (hs₁.trans hst) hlast
      _ ≤ (b ^ (n + 1) : ℝ) ^ β * envelope X s := hpow _
      _ ≤ _ := by
        rw [pow_succ', Real.mul_rpow hb0.le (pow_nonneg hb0.le _)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (pow_nonneg hb0.le _) hn hβ)
            (Real.rpow_nonneg hb0.le _)) (iterate_envelope_pos X hs₁).le
  refine ⟨b ^ β * D, mul_pos (Real.rpow_pos_of_pos hb0 _) (zero_lt_one.trans_le hD), ?_⟩
  intro s t hs hst
  let s' := max s T
  let t' := max t T
  have hss' : s ≤ s' := le_max_left _ _
  have htt' : t ≤ t' := le_max_left _ _
  have hs't' : s' ≤ t' := max_le_max hst le_rfl
  have hTs' : T ≤ s' := le_max_right _ _
  have hratio : t' / s' ≤ t / s := by
    have hs0 := zero_lt_one.trans_le hs
    by_cases hTt : T ≤ t
    · rw [show t' = t from max_eq_left hTt]
      exact div_le_div_of_nonneg_left (hs0.trans_le hst).le hs0 hss'
    · have hts : s ≤ T := hst.trans (le_of_not_ge hTt)
      rw [show t' = T from max_eq_right (le_of_not_ge hTt), show s' = T from max_eq_right hts,
        div_self (zero_lt_one.trans_le hT).ne']
      exact (one_le_div hs0).mpr hst
  have hstart : envelope X s' ≤ D * envelope X s := by
    by_cases hTs : T ≤ s
    · rw [show s' = s from max_eq_left hTs]
      exact le_mul_of_one_le_left (iterate_envelope_pos X hs).le hD
    · rw [show s' = T from max_eq_right (le_of_not_ge hTs)]
      calc
        envelope X T = D * envelope X 1 :=
          (div_mul_cancel₀ _ (iterate_envelope_pos X le_rfl).ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (iterate_envelope_le X le_rfl hs) (zero_le_one.trans hD)
  calc
    _ ≤ envelope X t' := iterate_envelope_le X (hs.trans hst) htt'
    _ ≤ b ^ β * (t' / s') ^ β * envelope X s' := hlarge s' t' hTs' hs't'
    _ ≤ b ^ β * (t / s) ^ β * (D * envelope X s) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (div_nonneg (zero_le_one.trans (hs.trans (hst.trans htt')))
            (zero_le_one.trans (hs.trans hss'))) hratio hβ) (Real.rpow_nonneg hb0.le _))
        hstart (iterate_envelope_pos X (hs.trans hss')).le
        (mul_nonneg (Real.rpow_nonneg hb0.le _)
          (Real.rpow_nonneg (div_nonneg (zero_le_one.trans (hs.trans hst)) (zero_le_one.trans hs))
            _))
    _ = _ := by ring

/-- RATIO-2 core, conditional on the exact conclusion of `fixed_ratio`: the iteration of l.348–353.
-/
theorem envelope_growth_of_fixed (m M : ℝ) (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (hfixed : ∃ C : ℝ, 0 < C ∧ ∀ (L s : ℕ → ℝ) (a B : ℝ), IsRecordSeq X L →
      (∀ k, 1 ≤ s k ∧ s k ≤ L k) → Tendsto (fun k => s k / L k) atTop (𝓝 a) → 0 < a → a ≤ 1 →
      Tendsto (fun k => envelope X (s k) / envelope X (L k)) atTop (𝓝 B) →
        1 ≤ C * B * a ^ (-(1 / 2 : ℝ)) * Real.log (2 / a)) :
    ∃ C' : ℝ, 0 < C' ∧ EnvelopeGrowth X C' := by
  rename_i hX
  obtain ⟨C, hC, hfixed⟩ := hfixed
  obtain ⟨b, hb, hbC⟩ := iterate_exists_factor hC
  have hb0 := zero_lt_one.trans hb
  let β : ℝ := 7 / 10
  have hbβ : 0 < b ^ β := Real.rpow_pos_of_pos hb0 _
  have hM : X.IsUpperBound M := fun ω x => (hX ω x).2
  suffices ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T ≤ t →
      envelope X (b * t) ≤ b ^ β * envelope X t by
    obtain ⟨T, hT, hstep⟩ := this
    exact iterate_growth_of_step X hb hT hstep
  by_contra! h
  choose s hs hbad using fun n : ℕ => h (max 1 (n : ℝ)) (le_max_left _ _)
  have hs₁ (n : ℕ) : 1 ≤ s n := (le_max_left _ _).trans (hs n)
  have hst (n : ℕ) : s n ≤ b * s n :=
    le_mul_of_one_le_left (zero_le_one.trans (hs₁ n)) hb.le
  have hrise (n : ℕ) : envelope X (s n) / (s n) ^ rhoExp <
      envelope X (b * s n) / (b * s n) ^ rhoExp := by
    have hs0 := zero_lt_one.trans_le (hs₁ n)
    have hsr := Real.rpow_pos_of_pos hs0 rhoExp
    apply (lt_div_iff₀ (Real.rpow_pos_of_pos (mul_pos hb0 hs0) _)).mpr
    rw [Real.mul_rpow hb0.le hs0.le, mul_left_comm, div_mul_cancel₀ _ hsr.ne']
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hb.le
      (show rhoExp ≤ β by norm_num [β, rhoExp])) (iterate_envelope_pos X (hs₁ n)).le).trans_lt
        (hbad n)
  choose L hsL hLbs hrec heq using fun n => iterate_exists_record_max X hM (hs₁ n) (hst n) (hrise n)
  have hL0 (n : ℕ) : 0 < L n := (zero_lt_one.trans_le (hs₁ n)).trans (hsL n)
  have hR (n : ℕ) : 0 < envelope X (L n) := iterate_envelope_pos X (hrec n).1
  have hLtop : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun n => (le_max_right _ _).trans ((hs n).trans (hsL n).le))
      tendsto_natCast_atTop_atTop
  let A (n : ℕ) := s n / L n
  let Q (n : ℕ) := envelope X (s n) / envelope X (L n)
  have hA (n : ℕ) : A n ∈ Icc (1 / b) 1 := by
    refine ⟨(le_div_iff₀ (hL0 n)).mpr ?_, (div_le_one (hL0 n)).mpr (hsL n).le⟩
    rw [one_div, inv_mul_eq_div]
    exact (div_le_iff₀ hb0).mpr (by simpa only [mul_comm] using hLbs n)
  have hQ (n : ℕ) : Q n ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (iterate_envelope_pos X (hs₁ n)).le (hR n).le,
      (div_le_one (hR n)).mpr (iterate_envelope_le X (hs₁ n) (hsL n).le)⟩
  obtain ⟨a, ha, φ, hφ, hAφ⟩ := isCompact_Icc.tendsto_subseq hA
  obtain ⟨B, hB, ψ, hψ, hQφψ⟩ := isCompact_Icc.tendsto_subseq (fun n => hQ (φ n))
  let j := φ ∘ ψ
  have hj : Tendsto j atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hAj : Tendsto (A ∘ j) atTop (𝓝 a) := hAφ.comp hψ.tendsto_atTop
  have hQj : Tendsto (Q ∘ j) atTop (𝓝 B) := hQφψ
  have ha0 : 0 < a := (div_pos one_pos hb0).trans_le ha.1
  have hlim := hfixed (L ∘ j) (s ∘ j) a B ⟨fun n => hrec (j n), hLtop.comp hj⟩
    (fun n => ⟨hs₁ (j n), (hsL (j n)).le⟩) hAj ha0 ha.2 hQj
  have hlimbound : b ^ β * B ≤ (b * a) ^ rhoExp := by
    refine le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul hQj)
      (((Real.continuous_rpow_const (by norm_num [rhoExp])).tendsto (b * a)).comp
        (tendsto_const_nhds.mul hAj)) (fun n => ?_)
    change b ^ β * Q (j n) ≤ (b * A (j n)) ^ rhoExp
    dsimp only [Q, A]
    rw [← mul_div_assoc, div_le_iff₀ (hR (j n))]
    have h := (hbad (j n)).le
    rw [heq (j n), mul_div_assoc] at h
    exact h
  have hlog : Real.log (2 / a) ≤ Real.log (2 * b) := by
    apply Real.log_le_log (div_pos two_pos ha0)
    have hab : 1 ≤ b * a := by
      rw [mul_comm]
      exact (div_le_iff₀ hb0).mp ha.1
    rw [div_le_iff₀ ha0, mul_assoc]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hab two_pos.le
  have hpow : b ^ β * B * a ^ (-(1 / 2 : ℝ)) ≤ b ^ ((1 : ℝ) / 2) :=
    (mul_le_mul_of_nonneg_right hlimbound (Real.rpow_nonneg ha0.le _)).trans
      (iterate_limit_factor hb ha0 ha.1)
  apply (not_lt_of_ge ?_) hbC
  calc
    b ^ β ≤ b ^ β * (C * B * a ^ (-(1 / 2 : ℝ)) * Real.log (2 / a)) :=
      le_mul_of_one_le_right hbβ.le hlim
    _ = C * (b ^ β * B * a ^ (-(1 / 2 : ℝ))) * Real.log (2 / a) := by ring
    _ ≤ C * b ^ ((1 : ℝ) / 2) * Real.log (2 * b) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow hC.le) hlog
        (Real.log_nonneg ((one_le_div ha0).mpr (ha.2.trans (by norm_num))))
        (mul_nonneg hC.le (Real.rpow_nonneg hb0.le _))

end FPPFluctuations.Ratio
