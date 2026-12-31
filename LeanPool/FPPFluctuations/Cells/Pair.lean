/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Cells.Defs
public import LeanPool.FPPFluctuations.Record.Defs
public import LeanPool.FPPFluctuations.Cells.Connect
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.Profiles
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Localization.LocalSteps
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Localization.Frame
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Induction.Tools
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.TimeConstant.Mean

/-!
# The two-cell deviation at a trial scale

For thin cells, compare free passage times with two chords, one shortened and one
extended. The four short connections are controlled in chord coordinates. For wide
cells, ellipticity alone suffices at the trial fluctuation scale.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

namespace FPPFluctuations.Cells

open Record Strip
open IsotropicVariance.Paper.Proofs.Profiles
open IsotropicVariance.Paper.Proofs.Localization (frameDir frame_sub inner_frameDir)
open IsotropicVariance.Paper.Proofs.Localization.Pt (lon_tr_norm_le)

universe u

private theorem pair_trialQ_mono {L A t s : ℝ} (hL : 0 < L) (hA : 0 ≤ A)
    (ht : 0 ≤ t) (hts : t ≤ s) : trialQ L A t ≤ trialQ L A s :=
  mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (div_nonneg ht hL.le) (div_le_div_of_nonneg_right hts hL.le)
      (by norm_num [rhoExp])) hA

private theorem pair_one_le_trialQ {X : Setting.{u} 1} {L A s : ℝ}
    (htrial : TrialScale X L A) (hs : 1 ≤ s) : 1 ≤ trialQ L A s := by
  have hL : 0 < L := zero_lt_one.trans_le htrial.1
  calc
    1 ≤ s ^ rhoExp := Real.one_le_rpow hs (by norm_num [rhoExp])
    _ = (s / L) ^ rhoExp * L ^ rhoExp := by
      rw [← Real.mul_rpow (by positivity) hL.le, div_mul_cancel₀ _ hL.ne']
    _ ≤ trialQ L A s := mul_le_mul_of_nonneg_left htrial.2.1 (by positivity)

private theorem pair_trialQ_mul_le {L A s k r : ℝ} (hL : 0 < L) (hA : 0 ≤ A)
    (hs : 0 ≤ s) (hk : 1 ≤ k) (hr : 0 ≤ r) (hrk : r ≤ k * s) :
    trialQ L A r ≤ k * trialQ L A s := by
  refine (pair_trialQ_mono hL hA hr hrk).trans ?_
  unfold trialQ
  rw [mul_div_assoc, Real.mul_rpow (zero_le_one.trans hk) (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hk (by norm_num [rhoExp]))
    (by positivity)

private theorem pair_width_div_sixteen {L A s : ℝ} (hL : 0 < L) (hA : 0 ≤ A) (hs : 0 ≤ s) :
    trialW L A s / 16 ≤ trialW L A (s / 16) := by
  have hq := pair_trialQ_mul_le hL hA (s := s / 16) (k := 16) (r := s)
    (by positivity) (by norm_num) hs (by linarith)
  have hsq (r : ℝ) (hr : 0 ≤ r) : trialW L A r ^ 2 = r * trialQ L A r :=
    Real.sq_sqrt (mul_nonneg hr (mul_nonneg (Real.rpow_nonneg (by positivity) _) hA))
  have h := mul_le_mul_of_nonneg_left hq (show 0 ≤ s / 256 by positivity)
  apply (pow_le_pow_iff_left₀ (a := trialW L A s / 16) (b := trialW L A (s / 16))
    (by unfold trialW; positivity) (Real.sqrt_nonneg _) two_ne_zero).mp
  rw [div_pow, hsq s hs, hsq (s / 16) (by positivity)]
  linarith only [h]

private theorem pair_isOs_chord {X : Setting.{u} 1} {L A : ℝ}
    (htrial : TrialScale X L A) (a b : Pt 1) (hr : 1 ≤ dist a b) (hrL : dist a b ≤ L) :
    Cited.IsOs X.P 1 (2 * trialQ L A (dist a b))
      (fun ω => |X.passTime ω a b - dist a b|) := by
  apply isOs_passTime_of_TRV le_rfl (f := fun y => |y - dist a b|) (by fun_prop)
  set r := dist a b
  have hQ := pair_one_le_trialQ htrial hr
  have hlt : qScale X r < 2 * trialQ L A r := by
    linarith only [hQ, htrial.2.2 r hr hrL]
  let S := {c : ℝ | 0 < c ∧ ∫⁻ ω, ENNReal.ofReal (Real.exp (|X.TRV r ω - r| / c)) ∂X.P ≤ 2}
  have hne : S.Nonempty := by
    obtain ⟨D, hD, hD'⟩ := Proofs.Induction.abs_TRV_sub_le X
    have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hpos : 0 < D * r / Real.log 2 := div_pos (mul_pos hD (zero_lt_one.trans_le hr)) hl
    have H := Proofs.Induction.isOs_one_of_le (Proofs.Induction.aemeasurable_abs_TRV_sub X r)
      hpos (ae_of_all _ fun ω => by
        rw [div_mul_cancel₀ _ hl.ne']
        exact hD' r (zero_le_one.trans hr) ω)
    exact ⟨_, hpos, by simpa only [Real.rpow_one, max_eq_left (abs_nonneg (_ : ℝ))] using H.2⟩
  obtain ⟨c, hc, hcs⟩ := exists_lt_of_csInf_lt hne hlt
  have H : Cited.IsOs X.P 1 c (fun ω => |X.TRV r ω - r|) :=
    ⟨Proofs.Induction.aemeasurable_abs_TRV_sub X r,
      by simpa only [Real.rpow_one, max_eq_left (abs_nonneg (_ : ℝ))] using hc.2⟩
  exact H.mono_scale zero_le_one hc.1 hcs.le

private theorem pair_mem_vseg_center {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (t y : ℝ) :
    pt t y ∈ vseg t y ℓ := by
  simpa [vseg, pt, trv] using (div_nonneg hℓ (by norm_num : (0 : ℝ) ≤ 2))

private theorem pair_dist_vseg_center {t y ℓ : ℝ} {z : Pt 1} (hz : z ∈ vseg t y ℓ) :
    dist z (pt t y) ≤ ℓ / 2 := by
  have hlon : Pt.lon (z - pt t y) = 0 := by
    rw [Pt.lon_sub, hz.1]
    simp [pt]
  have htr : ‖Pt.tr (z - pt t y)‖ = |trv z - y| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Pt.tr_sub_apply]
    simp [pt, trv, Real.sqrt_sq_eq_abs]
  rw [dist_eq_norm]
  have h := lon_tr_norm_le (z - pt t y)
  rw [hlon, abs_zero, zero_add, htr] at h
  exact h.trans hz.2

private theorem pair_dist_centers {B t y₀ y₁ s : ℝ} (hs : 0 ≤ s) (hy : |y₁ - y₀| ≤ B * s) :
    s ≤ dist (pt t y₀) (pt (t + s) y₁) ∧ dist (pt t y₀) (pt (t + s) y₁) ≤ (1 + B) * s := by
  rw [dist_comm, dist_eq_norm]
  have hlon : Pt.lon (pt (t + s) y₁ - pt t y₀) = s := by simp [pt]
  have htr : ‖Pt.tr (pt (t + s) y₁ - pt t y₀)‖ = |y₁ - y₀| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Pt.tr_sub_apply]
    simp [pt, Real.sqrt_sq_eq_abs]
  refine ⟨by simpa only [hlon, abs_of_nonneg hs] using
    (abs_lon_le_norm (pt (t + s) y₁ - pt t y₀)), ?_⟩
  have h := lon_tr_norm_le (pt (t + s) y₁ - pt t y₀)
  rw [hlon, htr, abs_of_nonneg hs] at h
  linarith

private theorem pair_abs_dev_le {X : Setting.{u} 1} {M : ℝ}
    (hM : ∀ ω x, X.ρ ω x ≤ M) (hM₀ : 0 ≤ M) (ω : X.Ω) (a b : Pt 1) :
    |X.passTime ω a b - dist a b| ≤ (M + 1) * dist a b := by
  have ht := passTime_le_mul_dist hM hM₀ ω a b
  have hp := passTime_nonneg (X := X) ω a b
  have hd : 0 ≤ dist a b := dist_nonneg
  have hm := mul_nonneg hM₀ hd
  rw [abs_le]
  constructor <;> linarith only [ht, hp, hd, hm]

private theorem pair_aemeasurable_cellDev {X : Setting.{u} 1} {M : ℝ}
    (hM : ∀ ω x, X.ρ ω x ≤ M) (hM₀ : 0 ≤ M)
    {I J : Set (Pt 1)} {R : ℝ} (hR : ∀ a ∈ I, ∀ b ∈ J, dist a b ≤ R) :
    AEMeasurable (cellDev X I J) X.P := by
  unfold cellDev
  refine aemeasurable_iSup₂_of_continuous (fun ω => continuous_abs_passTime_sub_dist hM ω I J)
    ?_ (fun a b => aemeasurable_abs_passTime_sub_dist X a b)
  intro ω
  refine ⟨(M + 1) * R, ?_⟩
  rintro _ ⟨⟨a, b⟩, rfl⟩
  exact (pair_abs_dev_le hM hM₀ ω a b).trans
    (mul_le_mul_of_nonneg_left (hR a a.property b b.property) (by positivity))

open IsotropicVariance.Infra.TimeConstant (setting_passTime_covariant) in
private theorem pair_rotated_connection {X : Setting.{u} 1} {M t δ θ E : ℝ}
    (ht : 0 < t) {x c e : Pt 1} (he : ‖e‖ = 1) (hc : x + t • e = c)
    (hM : ∀ ω z, X.ρ ω z ≤ M) (hM₀ : 0 ≤ M)
    (H : Cited.IsOs X.P 1 θ (fun ω => max 0
      (⨆ z : {z : Pt 1 // |Pt.lon z - t| ≤ δ ∧ |trv z - 0| ≤ δ},
        X.passTime ω 0 z - Pt.lon (z : Pt 1) - E))) :
    ∃ Z : X.Ω → ℝ, Cited.IsOs X.P 1 θ Z ∧ ∀ ω, 0 ≤ Z ω ∧
      ∀ z, dist z c ≤ δ → X.passTime ω x z - ⟪z - x, e⟫ ≤ Z ω + E := by
  let K := {z : Pt 1 | |Pt.lon z - t| ≤ δ ∧ |trv z - 0| ≤ δ}
  have hdist : dist x c = t := by
    rw [← hc, dist_eq_norm', add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs,
      abs_of_pos ht]
  obtain ⟨g, hg, hg0, hgc⟩ := exists_properRigidMotion le_rfl x c
  rw [hdist] at hgc
  have hd : frameDir g = e := by
    have h := frame_sub g 0 (t • e₁)
    rw [hgc, hg0, sub_zero, ← hc, add_sub_cancel_left, map_smul] at h
    exact (smul_right_injective (Pt 1) ht.ne' h).symm
  have hp (z : Pt 1) : ⟪g z - x, e⟫ = Pt.lon z := by
    simpa only [hg0, hd, sub_zero] using inner_frameDir g 0 z
  have hR : ∀ z ∈ K, dist x (g z) ≤ t + 2 * δ := by
    intro z hz
    rw [← hg0, g.dist_map, dist_zero_left]
    have hlon : |Pt.lon z| ≤ t + δ := by
      have hh := abs_le.mp hz.1
      rw [abs_le]
      constructor <;> linarith only [hh.1, hh.2, ht]
    have htr : ‖Pt.tr z‖ ≤ δ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simpa only [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, sq_abs, trv, sub_zero] using hz.2
    exact (lon_tr_norm_le z).trans (add_le_add hlon htr) |>.trans_eq (by ring)
  let F (ω : X.Ω) (z : K) := X.passTime ω x (g z) - ⟪g z - x, e⟫ - E
  have hb (ω : X.Ω) : BddAbove (range (F ω)) := by
    refine ⟨(M + 1) * (t + 2 * δ) - E, ?_⟩
    rintro _ ⟨z, rfl⟩
    have h₁ := passTime_le_mul_dist hM hM₀ ω x (g z)
    have h₂ := abs_real_inner_le_norm (g z - x) e
    rw [he, mul_one, ← dist_eq_norm'] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (hR z z.property) hM₀
    dsimp only [F]
    linarith only [h₁, (abs_le.mp h₂).1, h₃, hR z z.property]
  have hmeas : AEMeasurable (fun ω => ⨆ z : K, F ω z) X.P := by
    refine aemeasurable_iSup_of_continuous (fun ω => ?_) hb
      (fun z => ((aemeasurable_passTime x (g z)).sub_const _).sub_const E)
    have hg' : Continuous (fun z : K => g z) := g.continuous.comp continuous_subtypeVal
    exact (((continuous_passTime hM ω).comp (continuous_const.prodMk hg')).sub
      ((hg'.sub continuous_const).inner continuous_const)).sub continuous_const
  let Z (ω : X.Ω) := max 0 (⨆ z : K, F ω z)
  refine ⟨Z, isOs_of_comp (X.measurePreserving_act g hg)
    (aemeasurable_const.max hmeas) ?_, ?_⟩
  · have hh (ω : X.Ω) (z : K) : F (X.act g ω) z =
        X.passTime ω 0 z - Pt.lon (z : Pt 1) - E := by
      dsimp only [F]
      rw [hp, ← hg0, setting_passTime_covariant X g hg]
    change Cited.IsOs X.P 1 θ (fun ω => max 0 (⨆ z : K, F (X.act g ω) z))
    simp_rw [hh]
    exact H
  · intro ω
    refine ⟨le_max_left _ _, fun z hz => ?_⟩
    let w := g.symm z
    have hw : dist w (t • e₁) ≤ δ := by
      rw [← g.dist_map, g.apply_symm_apply, hgc]
      exact hz
    rw [dist_eq_norm] at hw
    have hwK : w ∈ K := by
      refine ⟨?_, ?_⟩
      · simpa only [Pt.lon_sub, Pt.lon_smul, Pt.lon_e₁, mul_one] using
          (abs_lon_le_norm (w - t • e₁)).trans hw
      · simpa only [trv, Pt.tr_sub_apply, Pt.tr_smul_apply, Pt.tr_e₁_apply, mul_zero] using
          (abs_tr_apply_le_norm (w - t • e₁) 0).trans hw
    have hval := le_ciSup (hb ω) (⟨w, hwK⟩ : K)
    have hz' : F ω ⟨w, hwK⟩ = X.passTime ω x z - ⟪z - x, e⟫ - E := by
      simp only [F, w, g.apply_symm_apply]
    rw [hz'] at hval
    exact sub_le_iff_le_add.mp (hval.trans (le_max_right 0 _))

/-- The two-cell estimate, using the axis-aligned trial-scale connection bound. -/
theorem isOs_cellDev_of_trialScale_of_connect (m M : ℝ)
    (hconnect : ∃ C : ℝ, 0 < C ∧ ∀ (X : Setting.{u} 1)
      (_ : X.IsNormalized) (_ : 0 < m) (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ),
      TrialScale X L A → ∀ t : ℝ, 16 ≤ t → t ≤ L → ∀ D : ℝ, 0 ≤ D →
      ∀ (α β y₀ : ℝ), 0 ≤ α → α ≤ t / 16 → 0 ≤ β → |y₀| + β ≤ D * trialW L A t →
        Cited.IsOs X.P 1 (C * trialQ L A t) (fun ω => max 0
          (⨆ z : {z : Pt 1 // |Pt.lon z - t| ≤ α ∧ |Strip.trv z - y₀| ≤ β},
            (X.passTime ω 0 z - Pt.lon (z : Pt 1)) - C * D ^ 2 * trialQ L A t))) :
    ∀ B : ℝ, 0 < B → ∃ c_B C ε₀ L₀ : ℝ, 0 < c_B ∧ 0 < C ∧
    0 < ε₀ ∧ ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ), L₀ ≤ L → TrialScale X L A → A ≤ ε₀ * L →
    ∀ s : ℝ, L₀ ≤ s → s ≤ c_B * L → ∀ t₀ y₀ y₁ : ℝ, |y₁ - y₀| ≤ B * s →
      Cited.IsOs X.P 1 (C * trialQ L A s)
        (cellDev X (vseg t₀ y₀ (trialW L A s)) (vseg (t₀ + s) y₁ (trialW L A s))) := by
  obtain ⟨Ct, hCt, htree⟩ := hconnect
  intro B hB
  let k := B + 2
  have hk : 1 ≤ k := by dsimp [k]; linarith
  have hk₀ := zero_lt_one.trans_le hk
  let K := Ct + 2 * k
  have hK : 0 < K := by dsimp [K]; positivity
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let Cthin := 6 * K + (256 * Ct + 2) / Real.log 2
  let Cwide := (max M 0 + 1) * ((1 + B) * 128 + 1) * 128 / Real.log 2
  refine ⟨1 / k, max Cthin Cwide, 1, 256, by positivity,
    (show 0 < Cthin by dsimp [Cthin]; positivity).trans_le (le_max_left _ _),
    one_pos, ?_⟩
  intro X hnorm hm hbounds L A _hL htrial _hA s hs hsL t₀ y₀ y₁ hy
  have hs₀ : 0 < s := by linarith only [hs]
  have hL₀ : 0 < L := zero_lt_one.trans_le htrial.1
  have hA₀ : 0 ≤ A := (Real.rpow_nonneg hL₀.le rhoExp).trans htrial.2.1
  have hks : k * s ≤ L := by
    rw [one_div_mul_eq_div, le_div_iff₀ hk₀] at hsL
    simpa only [mul_comm] using hsL
  have hsL' : s ≤ L := (le_mul_of_one_le_left hs₀.le hk).trans hks
  have hQ : 1 ≤ trialQ L A s := pair_one_le_trialQ htrial (by linarith only [hs])
  let q := trialQ L A s
  have hq₀ : 0 < q := zero_lt_one.trans_le hQ
  let w := trialW L A s
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hwsq : w ^ 2 = s * q := Real.sq_sqrt (mul_nonneg hs₀.le hq₀.le)
  let c₁ := pt t₀ y₀
  let c₂ := pt (t₀ + s) y₁
  let I := vseg t₀ y₀ w
  let J := vseg (t₀ + s) y₁ w
  let r := dist c₁ c₂
  have hI : c₁ ∈ I := pair_mem_vseg_center hw t₀ y₀
  have hJ : c₂ ∈ J := pair_mem_vseg_center hw (t₀ + s) y₁
  have hnearI (a : Pt 1) (ha : a ∈ I) : dist a c₁ ≤ w / 2 := pair_dist_vseg_center ha
  have hnearJ (b : Pt 1) (hb : b ∈ J) : dist b c₂ ≤ w / 2 := pair_dist_vseg_center hb
  obtain ⟨hrs, hrB⟩ : s ≤ r ∧ r ≤ (1 + B) * s := pair_dist_centers hs₀.le hy
  obtain ⟨ω₀⟩ : Nonempty X.Ω := nonempty_of_isProbabilityMeasure X.P
  have hM₀ : 0 ≤ M := hm.le.trans ((hbounds ω₀ 0).1.trans (hbounds ω₀ 0).2)
  have hM (ω : X.Ω) (x : Pt 1) : X.ρ ω x ≤ M := (hbounds ω x).2
  have hdist (a : Pt 1) (ha : a ∈ I) (b : Pt 1) (hb : b ∈ J) :
      dist a b ≤ (1 + B) * s + w := by
    have h := dist_triangle4 a c₁ c₂ b
    rw [dist_comm c₂ b] at h
    linarith only [h, hrB, hnearI a ha, hnearJ b hb]
  have hmeas : AEMeasurable (cellDev X I J) X.P := pair_aemeasurable_cellDev hM hM₀ hdist
  have : Nonempty I := ⟨⟨c₁, hI⟩⟩
  have : Nonempty J := ⟨⟨c₂, hJ⟩⟩
  by_cases hthin : w ≤ s / 128
  · have ht : 16 ≤ s / 16 := by linarith only [hs]
    have ht₀ : 0 < s / 16 := by positivity
    have htL : s / 16 ≤ L := (show s / 16 ≤ s by linarith only [hs₀]).trans hsL'
    have hwidth : w / 2 ≤ 8 * trialW L A (s / 16) := by
      have h := pair_width_div_sixteen hL₀ hA₀ hs₀.le
      linarith only [h]
    have hQt : trialQ L A (s / 16) ≤ q :=
      pair_trialQ_mono hL₀ hA₀ ht₀.le (by linarith only [hs₀])
    have hQt₀ : 0 < trialQ L A (s / 16) :=
      zero_lt_one.trans_le (pair_one_le_trialQ htrial (by linarith only [ht]))
    let E := Ct * (8 : ℝ) ^ 2 * trialQ L A (s / 16)
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have hE' : E ≤ 64 * Ct * q := by
      calc
        E ≤ Ct * (8 : ℝ) ^ 2 * q := mul_le_mul_of_nonneg_left hQt (by positivity)
        _ = 64 * Ct * q := by ring
    have hconn := htree X hnorm hm hbounds L A htrial (s / 16) ht htL 8 (by norm_num)
      (w / 2) (w / 2) 0 (by positivity) (by linarith only [hthin]) (by positivity)
      (by simpa only [abs_zero, zero_add] using hwidth)
    have hshort (x c e : Pt 1) (he : ‖e‖ = 1) (hc : x + (s / 16) • e = c) :
        ∃ Z : X.Ω → ℝ, Cited.IsOs X.P 1 (K * q) Z ∧ ∀ ω, 0 ≤ Z ω ∧
          ∀ z, dist z c ≤ w / 2 → X.passTime ω x z - ⟪z - x, e⟫ ≤ Z ω + E := by
      obtain ⟨Z, hZ, hle⟩ := pair_rotated_connection ht₀ he hc hM hM₀ hconn
      refine ⟨Z, hZ.mono_scale zero_le_one (by positivity) ?_, hle⟩
      exact (mul_le_mul_of_nonneg_left hQt hCt.le).trans
        (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith only [hk₀]) hq₀.le)
    have hlong (a b : Pt 1) (hlo : 1 ≤ dist a b) (hhi : dist a b ≤ k * s) :
        Cited.IsOs X.P 1 (K * q) (fun ω => |X.passTime ω a b - dist a b|) := by
      refine (pair_isOs_chord htrial a b hlo (hhi.trans hks)).mono_scale zero_le_one
        (by have := pair_one_le_trialQ htrial hlo; linarith only [this]) ?_
      calc
        2 * trialQ L A (dist a b) ≤ 2 * (k * q) :=
          mul_le_mul_of_nonneg_left (pair_trialQ_mul_le hL₀ hA₀ hs₀.le hk dist_nonneg hhi)
            (by norm_num)
        _ ≤ K * q := by dsimp [K]; nlinarith only [mul_nonneg hCt.le hq₀.le]
    obtain ⟨e, a, b, a', b', he, hc, hab, hab', hi, hi', ha, ha', hb, hb', _, _, _, _⟩ :=
      exists_profile_points hs₀ hrs
    have hne : ‖-e‖ = 1 := by rw [norm_neg, he]
    obtain ⟨Za, HZa, hZa⟩ := hshort a c₁ e he ha
    obtain ⟨Za', HZa', hZa'⟩ := hshort a' c₁ (-e) hne ha'
    obtain ⟨Zb, HZb, hZb⟩ := hshort b c₂ (-e) hne hb
    obtain ⟨Zb', HZb', hZb'⟩ := hshort b' c₂ e he hb'
    have hks' : k * s = (1 + B) * s + s := by dsimp [k]; ring
    have HY := hlong a b (by rw [hab]; linarith only [hrs, hs])
      (by rw [hab, hks']; linarith only [hrB, hs₀])
    have HY' := hlong a' b' (by rw [hab']; linarith only [hrs, hs])
      (by rw [hab', hks']; linarith only [hrB, hs₀])
    have hKq : 0 < K * q := mul_pos hK hq₀
    have H := isOs_of_le_six hKq hKq hKq hKq hKq hKq HZa HZa' HZb HZb' HY HY'
      (E := 4 * E + q) (by positivity) hmeas ?_
    · refine H.mono_scale zero_le_one (by positivity) ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hq₀.le)
      have hd : (4 * E + q + 1) / Real.log 2 ≤ ((256 * Ct + 2) * q) / Real.log 2 := by
        apply div_le_div_of_nonneg_right _ hlog.le
        nlinarith only [hE', hQ]
      calc
        _ ≤ 6 * (K * q) + ((256 * Ct + 2) * q) / Real.log 2 := by linarith only [hd]
        _ = Cthin * q := by dsimp only [Cthin]; ring
    · intro ω
      unfold cellDev
      refine ciSup_le fun u => ciSup_le fun v => ?_
      obtain ⟨_, hex⟩ := profile_excess he hs₀ hc hrs
        (show 4 * (w / 2) ≤ s by linarith only [hthin, hs₀])
        (hnearI u u.property) (hnearJ v v.property)
      have hcurve : 4 * (w / 2) ^ 2 / s = q := by
        rw [div_pow]
        rw [show 4 * (w ^ 2 / 2 ^ 2) = w ^ 2 by ring, hwsq, mul_div_cancel_left₀ _ hs₀.ne']
      rw [hcurve] at hex
      have hproj : ⟪(v : Pt 1) - u, e⟫ ≤ dist (u : Pt 1) v := by
        rw [dist_eq_norm']
        exact inner_le_norm he _
      have h₁ := (hZa ω).2 u (hnearI u u.property)
      have h₂ := (hZa' ω).2 u (hnearI u u.property)
      have h₃ := (hZb ω).2 v (hnearJ v v.property)
      have h₄ := (hZb' ω).2 v (hnearJ v v.property)
      rw [inner_neg_right, sub_neg_eq_add] at h₂ h₃
      have hdev := profile_pointwise hM ω hi hi' h₁ h₂ h₃ h₄ hex hproj
        (add_nonneg (hZa ω).1 hE) (add_nonneg (hZa' ω).1 hE)
        (add_nonneg (hZb ω).1 hE) (add_nonneg (hZb' ω).1 hE)
      simp only [max_eq_left (hZa ω).1, max_eq_left (hZa' ω).1,
        max_eq_left (hZb ω).1, max_eq_left (hZb' ω).1, max_eq_left (abs_nonneg (_ : ℝ))]
      linarith only [hdev]
  · have hsw : s ≤ 128 * w := by linarith only [lt_of_not_ge hthin]
    have hwq : w ≤ 128 * q := by
      apply le_of_mul_le_mul_right _ hs₀
      calc
        w * s ≤ w * (128 * w) := mul_le_mul_of_nonneg_left hsw hw
        _ = (128 * q) * s := by linear_combination 128 * hwsq
    have hW : 0 < Cwide := by dsimp [Cwide]; positivity
    refine (Proofs.Induction.isOs_one_of_le hmeas (show 0 < Cwide * q by positivity)
      (ae_of_all _ fun ω => ?_)).mono_scale zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hq₀.le)
    unfold cellDev
    refine ciSup_le fun a => ciSup_le fun b => ?_
    have hd := (hdist a a.property b b.property).trans (show (1 + B) * s + w ≤ ((1 + B) * 128 + 1) *
        (128 * q) by
      calc
        (1 + B) * s + w ≤ (1 + B) * (128 * w) + w :=
          add_le_add_left (mul_le_mul_of_nonneg_left hsw (show 0 ≤ 1 + B by positivity)) w
        _ = ((1 + B) * 128 + 1) * w := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hwq (by positivity))
    calc
      _ ≤ (M + 1) * dist (a : Pt 1) b := pair_abs_dev_le hM hM₀ ω a b
      _ ≤ (max M 0 + 1) * (((1 + B) * 128 + 1) * (128 * q)) :=
        mul_le_mul (add_le_add_left (le_max_left _ _) 1) hd dist_nonneg (by positivity)
      _ = Cwide * q * Real.log 2 := by
        dsimp only [Cwide]
        rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hlog.ne']
        ring

/-- The two-cell ψ₁ estimate (Lemma `cells`, l.211) at a trial scale, from the dyadic connection
estimate.
-/
theorem isOs_cellDev_of_trialScale (m M : ℝ) : ∀ B : ℝ, 0 < B → ∃ c_B C ε₀ L₀ : ℝ, 0 < c_B ∧ 0 < C ∧
    0 < ε₀ ∧ ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ), L₀ ≤ L → TrialScale X L A → A ≤ ε₀ * L →
    ∀ s : ℝ, L₀ ≤ s → s ≤ c_B * L → ∀ t₀ y₀ y₁ : ℝ, |y₁ - y₀| ≤ B * s →
      Cited.IsOs X.P 1 (C * trialQ L A s)
        (cellDev X (vseg t₀ y₀ (trialW L A s)) (vseg (t₀ + s) y₁ (trialW L A s))) :=
  isOs_cellDev_of_trialScale_of_connect m M (connect_of_trialScale m M)

end FPPFluctuations.Cells
