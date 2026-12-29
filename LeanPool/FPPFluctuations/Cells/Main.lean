/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Cells.Defs
public import LeanPool.FPPFluctuations.Record.Defs
public import LeanPool.FPPFluctuations.Tube.Inputs
import LeanPool.FPPFluctuations.Cells.Connect
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.Profiles
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Localization.LocalSteps
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.TimeConstant.Mean
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FinCases
import LeanPool.FPPFluctuations.Cells.Amp

/-!
# Exponential moments of cell deviations

The two long chords control the two signs of the error. The four short connections
use the trial-scale dyadic bound, with their deterministic allowances kept outside
the exponential moment estimate.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace FPPFluctuations.Cells

open Record Strip
open IsotropicVariance.Paper.Proofs.Profiles
open IsotropicVariance.Paper.Proofs.Localization (frameDir frame_sub inner_frameDir)
open scoped BigOperators
open IsotropicVariance.Infra.TimeConstant (setting_passTime_covariant)

universe u

private theorem main_rho_pos : 0 < rhoExp := by norm_num [rhoExp]

private theorem main_trialQ_mul (L A k s : ℝ) (hL : 0 < L) (hk : 0 ≤ k) (hs : 0 ≤ s) :
    trialQ L A (k * s) = k ^ rhoExp * trialQ L A s := by
  rw [trialQ, mul_div_assoc, Real.mul_rpow hk (div_nonneg hs hL.le), mul_assoc, trialQ]

private theorem main_trialQ_pos {X : Setting.{u} 1} {L A s : ℝ}
    (h : TrialScale X L A) (hs : 0 < s) : 0 < trialQ L A s := by
  have hL : 0 < L := zero_lt_one.trans_le h.1
  exact mul_pos (Real.rpow_pos_of_pos (div_pos hs hL) _)
    ((Real.rpow_pos_of_pos hL _).trans_le h.2.1)

private theorem main_trialScale_reduce {X : Setting.{u} 1} {L A d : ℝ}
    (h : TrialScale X L A) (hd : 0 < d) (hd₁ : d ≤ 1) (hL' : 1 ≤ d * L) :
    TrialScale X (d * L) (d ^ rhoExp * A) := by
  have hL : 0 < L := zero_lt_one.trans_le h.1
  refine ⟨hL', ?_, fun s hs hsd => ?_⟩
  · rw [Real.mul_rpow hd.le hL.le]
    exact mul_le_mul_of_nonneg_left h.2.1 (Real.rpow_nonneg hd.le _)
  · refine (h.2.2 s hs (hsd.trans (by nlinarith only [hd₁, hL]))).trans_eq ?_
    unfold trialQ
    rw [← mul_assoc, ← Real.mul_rpow (by positivity) hd.le]
    congr 2
    field_simp

private theorem main_moment_chord {X : Setting.{u} 1} (a b : Pt 1) (q θ C : ℝ)
    (H : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * |X.TRV (dist a b) ω - dist a b| / q)) ∂X.P
      ≤ ENNReal.ofReal C) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * |X.passTime ω a b - dist a b| / q)) ∂X.P
      ≤ ENNReal.ofReal C := by
  obtain ⟨g, hg, hg0, hg1⟩ := exists_properRigidMotion le_rfl a b
  let f (ω : X.Ω) := ENNReal.ofReal (Real.exp (θ * |X.passTime ω a b - dist a b| / q))
  have hf : AEMeasurable f X.P := by
    exact (by fun_prop : Measurable (fun x : ℝ =>
      ENNReal.ofReal (Real.exp (θ * |x - dist a b| / q)))).comp_aemeasurable
        (aemeasurable_passTime a b)
  have hgP := X.measurePreserving_act g hg
  change (∫⁻ ω, f ω ∂X.P) ≤ _
  rw [← hgP.map_eq, lintegral_map' (hgP.map_eq.symm ▸ hf) hgP.aemeasurable]
  have hcov (ω : X.Ω) : X.passTime (X.act g ω) a b = X.TRV (dist a b) ω := by
    simpa only [Setting.TRV, hg0, hg1] using setting_passTime_covariant X g hg ω 0
      (dist a b • e₁)
  simpa only [f, hcov] using H

private theorem main_vseg_dist {t y ℓ : ℝ} {z : Pt 1} (hz : z ∈ vseg t y ℓ) :
    dist z (pt t y) ≤ ℓ / 2 := by
  have hlon : Pt.lon (z - pt t y) = 0 := by
    rw [Pt.lon_sub, hz.1]
    simp [pt]
  have htr : ‖Pt.tr (z - pt t y)‖ = |trv z - y| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Pt.tr_sub_apply]
    simp [pt, trv, Real.sqrt_sq_eq_abs]
  rw [dist_eq_norm]
  have h := Proofs.Localization.Pt.lon_tr_norm_le (z - pt t y)
  rw [hlon, abs_zero, zero_add, htr] at h
  exact h.trans hz.2

private theorem main_center_dist {B t y₀ y₁ s : ℝ} (hs : 0 ≤ s) (hy : |y₁ - y₀| ≤ B * s) :
    s ≤ dist (pt t y₀) (pt (t + s) y₁) ∧ dist (pt t y₀) (pt (t + s) y₁) ≤ (1 + B) * s := by
  rw [dist_comm, dist_eq_norm]
  have hlon : Pt.lon (pt (t + s) y₁ - pt t y₀) = s := by simp [pt]
  have htr : ‖Pt.tr (pt (t + s) y₁ - pt t y₀)‖ = |y₁ - y₀| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Pt.tr_sub_apply]
    simp [pt, Real.sqrt_sq_eq_abs]
  refine ⟨by simpa only [hlon, abs_of_nonneg hs] using (abs_lon_le_norm (pt (t + s) y₁ - pt t y₀)),
    ?_⟩
  have h := Proofs.Localization.Pt.lon_tr_norm_le (pt (t + s) y₁ - pt t y₀)
  rw [hlon, htr, abs_of_nonneg hs] at h
  linarith only [h, hy]

private theorem main_rotated_connection {X : Setting.{u} 1} {t δ σ E : ℝ}
    (ht : 0 < t) {x c e : Pt 1} (he : ‖e‖ = 1) (hc : x + t • e = c)
    (H : Cited.IsOs X.P 1 σ (fun ω => max 0
      (⨆ z : {z : Pt 1 // |Pt.lon z - t| ≤ δ ∧ |trv z - 0| ≤ δ},
        (X.passTime ω 0 z - Pt.lon (z : Pt 1)) - E))) :
    ∃ Z : X.Ω → ℝ, Cited.IsOs X.P 1 σ Z ∧ ∀ ω, 0 ≤ Z ω ∧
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
  have hgs : IsProperRigidMotion g.symm := by
    change LinearMap.det (g.linearIsometryEquiv.toLinearEquiv.symm.toLinearMap) = 1
    change LinearMap.det (g.linearIsometryEquiv.toLinearEquiv.toLinearMap) = 1 at hg
    rw [LinearEquiv.det_coe_symm, hg, inv_one]
  let F (ω : X.Ω) (w : K) := X.passTime ω 0 w - Pt.lon (w : Pt 1) - E
  let Z₀ (ω : X.Ω) := max 0 (⨆ w : K, F ω w)
  let Z := Z₀ ∘ X.act g.symm
  refine ⟨Z, Infra.Os.isOs_comp_measurePreserving (X.measurePreserving_act _ hgs) H, ?_⟩
  have hb (ω : X.Ω) : BddAbove (range (F ω)) := by
    obtain ⟨m, M, hm, hM⟩ := X.bounds
    have hM₀ : 0 ≤ M := hm.le.trans ((hM ω 0).1.trans (hM ω 0).2)
    have hR : ∀ w ∈ K, dist 0 w ≤ t + 2 * δ := by
      intro w hw
      rw [dist_zero_left]
      have hlon : |Pt.lon w| ≤ t + δ := by
        have hh := abs_le.mp hw.1
        rw [abs_le]
        constructor <;> linarith only [hh.1, hh.2, ht]
      have htr : ‖Pt.tr w‖ ≤ δ := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
        simpa only [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, sq_abs, trv, sub_zero] using hw.2
      exact (Proofs.Localization.Pt.lon_tr_norm_le w).trans (add_le_add hlon htr) |>.trans_eq (by
        ring)
    obtain ⟨R, hR'⟩ := bddAbove_passTime_sub
      (fun ω w => (hM ω w).2) hM₀ ω (Paper.norm_e₁ (m := 1)) hR
    refine ⟨R - E, ?_⟩
    rintro _ ⟨w, rfl⟩
    apply sub_le_sub_right
    have hw := hR' (mem_range_self w)
    simpa only [mem_upperBounds, sub_zero, Proofs.Localization.inner_e₁] using hw
  intro ω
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
  have hgW : g w = z := g.apply_symm_apply z
  have hp : ⟪z - x, e⟫ = Pt.lon w := by
    simpa only [hg0, hgW, hd, sub_zero] using inner_frameDir g 0 w
  have hcov := setting_passTime_covariant X g.symm hgs ω x z
  rw [← hg0, g.symm_apply_apply, hg0] at hcov
  have hval := le_ciSup (hb (X.act g.symm ω)) (⟨w, hwK⟩ : K)
  change X.passTime (X.act g.symm ω) 0 w - Pt.lon w - E ≤ _ at hval
  rw [hp, ← hcov]
  exact (sub_le_iff_le_add).mp (hval.trans (le_max_right 0 _))

/-- Reducing the reference length gives an arbitrary parameter on every fixed chord window. -/
private theorem main_chords_of_chain (m M : ℝ)
    (chain : ∃ θ C : ℝ, 0 < θ ∧ ∀ (X : Setting.{u} 1)
      (_ : X.IsNormalized) (_ : 0 < m) (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ),
      TrialScale X L A → ∀ (k : ℕ), 1 ≤ k → ∀ l : ℝ, (k : ℝ) * L ≤ l → l ≤ 2 * k * L →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * |X.TRV l ω - l| / A)) ∂X.P ≤ ENNReal.ofReal (C ^ k))
    {c₁ c₂ η : ℝ} (hc₁ : 0 < c₁) (hc₁₁ : c₁ ≤ 1) (hη : 0 < η) :
    ∃ C L₀ : ℝ, 1 ≤ C ∧ ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
      (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ), L₀ ≤ L → TrialScale X L A →
      ∀ s : ℝ, c₁ * L ≤ s → ∀ a b : Pt 1, (c₁ / 2) * L ≤ dist a b → dist a b ≤ c₂ * L →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (η * |X.passTime ω a b - dist a b| / trialQ L A s))
          ∂X.P ≤ ENNReal.ofReal C := by
  obtain ⟨θ, C, hθ, hchain⟩ := chain
  let z := θ * c₁ ^ rhoExp / η
  let d := min (c₁ / 2) (z ^ rhoExp⁻¹)
  have hz : 0 < z := div_pos (mul_pos hθ (Real.rpow_pos_of_pos hc₁ _)) hη
  have hd : 0 < d := lt_min (by positivity) (Real.rpow_pos_of_pos hz _)
  have hdc : d ≤ c₁ / 2 := min_le_left _ _
  have hd₁ : d ≤ 1 := by linarith only [hdc, hc₁₁]
  have hdpow : d ^ rhoExp ≤ z := by
    refine (Real.rpow_le_rpow hd.le (min_le_right _ _) main_rho_pos.le).trans_eq ?_
    exact Real.rpow_inv_rpow hz.le main_rho_pos.ne'
  let K := ⌈c₂ / d⌉₊
  refine ⟨max 1 |C| ^ K, 1 / d, one_le_pow₀ (le_max_left _ _),
    fun X hn hm hρ L A hL₀ htrial s hs a b hl hu => ?_⟩
  have hL : 0 < L := zero_lt_one.trans_le htrial.1
  have hA : 0 < A := (Real.rpow_pos_of_pos hL _).trans_le htrial.2.1
  have hs₀ : 0 < s := (mul_pos hc₁ hL).trans_le hs
  have hL' : 1 ≤ d * L := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp hL₀
  have htrial' := main_trialScale_reduce htrial hd hd₁ hL'
  have hl' : 1 ≤ dist a b / (d * L) := by
    rw [le_div_iff₀ (mul_pos hd hL), one_mul]
    exact (mul_le_mul_of_nonneg_right hdc hL.le).trans hl
  let k := ⌊dist a b / (d * L)⌋₊
  have hk : 1 ≤ k := Nat.floor_pos.mpr hl'
  have hkn : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₁ : (k : ℝ) * (d * L) ≤ dist a b :=
    (le_div_iff₀ (mul_pos hd hL)).mp (Nat.floor_le (by positivity))
  have hk₂ : dist a b ≤ 2 * (k : ℝ) * (d * L) := by
    apply (div_le_iff₀ (mul_pos hd hL)).mp
    exact (Nat.lt_floor_add_one _).le.trans (by linarith only [hkn])
  have hkK : k ≤ K := by
    have h : dist a b / (d * L) ≤ c₂ / d := by
      apply (div_le_iff₀ (mul_pos hd hL)).mpr
      rw [← mul_assoc, div_mul_cancel₀ _ hd.ne']
      exact hu
    exact Nat.floor_le_of_le (h.trans (Nat.le_ceil _))
  have hQ : 0 < trialQ L A s := main_trialQ_pos htrial hs₀
  have hA' : 0 < d ^ rhoExp * A := by positivity
  have hcoef : η / trialQ L A s ≤ θ / (d ^ rhoExp * A) := by
    rw [div_le_div_iff₀ hQ hA']
    have hp : c₁ ^ rhoExp ≤ (s / L) ^ rhoExp :=
      Real.rpow_le_rpow hc₁.le ((le_div_iff₀ hL).mpr hs) main_rho_pos.le
    have hz' : η * z = θ * c₁ ^ rhoExp := by
      dsimp only [z]
      field_simp
    calc
      η * (d ^ rhoExp * A) ≤ (η * z) * A := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdpow hA.le) hη.le
      _ ≤ θ * trialQ L A s := by
        rw [hz', trialQ, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hA.le) hθ.le
  apply main_moment_chord
  refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)).trans
    ((hchain X hn hm hρ _ _ htrial' k hk _ hk₁ hk₂).trans (ENNReal.ofReal_le_ofReal ?_))
  · simp only [mul_div_right_comm _ |X.TRV (dist a b) ω - dist a b|]
    exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
  · calc
      C ^ k ≤ |C ^ k| := le_abs_self _
      _ = |C| ^ k := abs_pow _ _
      _ ≤ max 1 |C| ^ K := (pow_le_pow_left₀ (abs_nonneg C)
        (le_max_right 1 |C|) k).trans (pow_le_pow_right₀ (le_max_left 1 |C|) hkK)

private theorem main_sup_le {ι : Type*} (f : ι → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i, f i ≤ a) : iSup f ≤ a := by
  cases isEmpty_or_nonempty ι with
  | inl he => simpa only [iSup_of_empty', Real.sSup_empty] using ha
  | inr hn => exact ciSup_le h

private theorem main_moment_six {X : Setting.{u} 1} {q θ D E : ℝ} (hq : 0 < q)
    (hθ : 0 < θ) (Z : Fin 6 → X.Ω → ℝ) (F : X.Ω → ℝ)
    (hm : ∀ i, AEMeasurable (Z i) X.P)
    (hZ : ∀ i, ∫⁻ ω, ENNReal.ofReal (Real.exp (6 * θ * Z i ω / q)) ∂X.P ≤ ENNReal.ofReal D)
    (hF : ∀ ω, F ω ≤ (∑ i, Z i ω) + E) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * F ω / q)) ∂X.P ≤
      ENNReal.ofReal (Real.exp (θ * E / q) * (6 * D)) := by
  classical
  let f (i : Fin 6) (ω : X.Ω) := ENNReal.ofReal (Real.exp (6 * θ * Z i ω / q))
  let r := ENNReal.ofReal (Real.exp (θ * E / q))
  have hf (i : Fin 6) : AEMeasurable (f i) X.P := by
    exact (by fun_prop : Measurable (fun x : ℝ =>
      ENNReal.ofReal (Real.exp (6 * θ * x / q)))).comp_aemeasurable (hm i)
  have hpt (ω : X.Ω) : ENNReal.ofReal (Real.exp (θ * F ω / q)) ≤
      r * ∑ i, f i ω := by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => Z i ω)
      (Finset.univ_nonempty)
    have hsum : ∑ j, Z j ω ≤ 6 * Z i ω := by
      calc
        ∑ j, Z j ω ≤ ∑ _j : Fin 6, Z i ω := Finset.sum_le_sum hi
        _ = _ := by simp
    have harg : θ * F ω / q ≤ θ * E / q + 6 * θ * Z i ω / q := by
      rw [← add_div, div_le_div_iff_of_pos_right hq]
      have h := mul_le_mul_of_nonneg_left (show F ω ≤ E + 6 * Z i ω by
        linarith only [hF ω, hsum]) hθ.le
      (convert h using 1; ring)
    calc
      _ ≤ r * f i ω := by
        dsimp only [r, f]
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr harg)
      _ ≤ _ := mul_le_mul_right (Finset.single_le_sum (f := fun j : Fin 6 => f j ω)
        (fun _ _ => zero_le) (Finset.mem_univ i)) _
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum' _ (fun i _ => hf i), ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply mul_le_mul_right
  calc
    _ ≤ ∑ _i : Fin 6, ENNReal.ofReal D := Finset.sum_le_sum fun i _ => hZ i
    _ = _ := by simp [nsmul_eq_mul]

/-- The extension and shortening argument, using the dyadic connection estimate and the
chain estimate at reduced reference lengths. -/
theorem lintegral_exp_cellDev_of_chain (m M : ℝ)
    (chain : ∃ θ C : ℝ, 0 < θ ∧ ∀ (X : Setting.{u} 1)
      (_ : X.IsNormalized) (_ : 0 < m) (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ),
      TrialScale X L A → ∀ (k : ℕ), 1 ≤ k → ∀ l : ℝ, (k : ℝ) * L ≤ l → l ≤ 2 * k * L →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * |X.TRV l ω - l| / A)) ∂X.P ≤ ENNReal.ofReal (C ^ k)) :
    ∀ B lam c₁ : ℝ, 0 < B → 0 < lam → 0 < c₁ →
    c₁ ≤ 1 → ∃ C ε₀ L₀ : ℝ, 0 < ε₀ ∧ ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ), L₀ ≤ L → TrialScale X L A → A ≤ ε₀ * L →
    ∀ s : ℝ, c₁ * L ≤ s → s ≤ L → ∀ t₀ y₀ y₁ ℓ₀ ℓ₁ : ℝ, ℓ₀ ≤ trialW L A s → ℓ₁ ≤ trialW L A s →
      |y₁ - y₀| ≤ B * s →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (lam *
        cellDev X (vseg t₀ y₀ ℓ₀) (vseg (t₀ + s) y₁ ℓ₁) ω / trialQ L A s)) ∂X.P ≤ ENNReal.ofReal C
        := by
  intro B lam c₁ hB hlam hc₁ hc₁₁
  obtain ⟨G, hG, hconnect⟩ := connect_of_trialScale.{u} m M
  obtain ⟨C, L₁, _, hchord⟩ :=
    main_chords_of_chain m M chain (c₂ := B + 2) hc₁ hc₁₁ (show 0 < 6 * lam by positivity)
  let τ := min (1 / 16 : ℝ) ((1 / (6 * lam * G)) ^ rhoExp⁻¹)
  have hτ : 0 < τ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hτ₁₆ : τ ≤ 1 / 16 := min_le_left _ _
  have hτρ : τ ^ rhoExp ≤ 1 / (6 * lam * G) := by
    refine (Real.rpow_le_rpow hτ.le (min_le_right _ _) main_rho_pos.le).trans_eq ?_
    exact Real.rpow_inv_rpow (by positivity) main_rho_pos.ne'
  let D := 1 / τ
  let K := 4 * (G * D ^ 2 * τ ^ rhoExp) + 1
  let C' := max 2 C
  refine ⟨Real.exp (lam * K) * (6 * C'), c₁ * (τ / 8) ^ 2, max L₁ (16 / (τ * c₁)),
    by positivity, fun X hn hm hρ L A hL₀ htrial hsmall s hs hsL t₀ y₀ y₁ ℓ₀ ℓ₁ hℓ₀ hℓ₁ hy => ?_⟩
  have hL : 0 < L := zero_lt_one.trans_le htrial.1
  have hA : 0 < A := (Real.rpow_pos_of_pos hL _).trans_le htrial.2.1
  have hs₀ : 0 < s := (mul_pos hc₁ hL).trans_le hs
  let q := trialQ L A s
  have hq : 0 < q := main_trialQ_pos htrial hs₀
  let t := τ * s
  have ht : 0 < t := mul_pos hτ hs₀
  have ht16 : 16 ≤ t := by
    have h := (div_le_iff₀ (mul_pos hτ hc₁)).mp ((le_max_right _ _).trans hL₀)
    calc
      16 ≤ L * (τ * c₁) := h
      _ = τ * (c₁ * L) := by ring
      _ ≤ t := mul_le_mul_of_nonneg_left hs hτ.le
  have hts : t ≤ s := by dsimp only [t]; nlinarith only [hτ₁₆, hs₀]
  have hqt : trialQ L A t = τ ^ rhoExp * q := main_trialQ_mul L A τ s hL hτ.le hs₀.le
  let δ := trialW L A s / 2
  have hδ : 0 ≤ δ := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have hδsq : δ ^ 2 = s * q / 4 := by
    dsimp only [δ, trialW, q]
    rw [div_pow, Real.sq_sqrt (mul_nonneg hs₀.le hq.le)]
    norm_num [q]
  have hδt : δ ≤ t / 16 := by
    have hqa : q ≤ A := by
      unfold q trialQ
      exact mul_le_of_le_one_left hA.le (Real.rpow_le_one (by positivity)
        ((div_le_iff₀ hL).mpr (by simpa only [one_mul] using hsL)) main_rho_pos.le)
    have hqs : q ≤ (τ / 8) ^ 2 * s := by
      calc
        q ≤ c₁ * (τ / 8) ^ 2 * L := hqa.trans hsmall
        _ = (τ / 8) ^ 2 * (c₁ * L) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    apply (pow_le_pow_iff_left₀ hδ (by positivity : 0 ≤ t / 16) two_ne_zero).mp
    rw [hδsq]
    calc
      s * q / 4 ≤ s * ((τ / 8) ^ 2 * s) / 4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hqs hs₀.le) (by norm_num)
      _ = (t / 16) ^ 2 := by dsimp only [t]; ring
  have hwidth : δ ≤ D * trialW L A t := by
    have hτr : τ ≤ τ ^ rhoExp := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hτ
        (hτ₁₆.trans (by norm_num)) (by norm_num [rhoExp] : rhoExp ≤ 1)
    have hW : 0 ≤ D * trialW L A t := mul_nonneg (by positivity : 0 ≤ 1 / τ) (Real.sqrt_nonneg _)
    apply (pow_le_pow_iff_left₀ hδ hW two_ne_zero).mp
    rw [hδsq, mul_pow, trialW, Real.sq_sqrt (mul_nonneg ht.le
      (main_trialQ_pos htrial ht).le), hqt]
    calc
      s * q / 4 ≤ s * q := by linarith only [mul_nonneg hs₀.le hq.le]
      _ = D ^ 2 * (t * (τ * q)) := by dsimp only [D, t]; field_simp
      _ ≤ _ := by gcongr
  let E := G * D ^ 2 * trialQ L A t
  have hE : 0 ≤ E := mul_nonneg (mul_nonneg hG.le (sq_nonneg _)) (main_trialQ_pos htrial ht).le
  have hscale : 0 < G * trialQ L A t := mul_pos hG (main_trialQ_pos htrial ht)
  have hrate : 6 * lam / q ≤ 1 / (G * trialQ L A t) := by
    rw [div_le_div_iff₀ hq hscale, hqt]
    have h := (le_div_iff₀ (show 0 < 6 * lam * G by positivity)).mp hτρ
    (convert mul_le_mul_of_nonneg_right h hq.le using 1; ring)
  have H := hconnect X hn hm hρ L A htrial t ht16 (hts.trans hsL) D
    (by positivity : 0 ≤ 1 / τ) δ δ 0 hδ hδt hδ (by simpa only [abs_zero, zero_add] using hwidth)
  let p := pt t₀ y₀
  let p' := pt (t₀ + s) y₁
  have hdist := main_center_dist (t := t₀) hs₀.le hy
  have hshort : 16 * t ≤ s := by dsimp only [t]; nlinarith only [hτ₁₆, hs₀]
  obtain ⟨e, a, b, a', b', he, heq, hab, hab', hin, hin', ha, ha', hb, hb', _⟩ :=
    exists_profile_points (show 0 < 16 * t by positivity) (hshort.trans hdist.1)
  have hne : ‖-e‖ = 1 := by rw [norm_neg, he]
  obtain ⟨Za, HZa, Hpa⟩ := main_rotated_connection ht (x := a) (c := p) he
    (by simpa only [show 16 * t / 16 = t by ring] using ha) H
  obtain ⟨Za', HZa', Hpa'⟩ := main_rotated_connection ht (x := a') (c := p) hne
    (by simpa only [show 16 * t / 16 = t by ring] using ha') H
  obtain ⟨Zb, HZb, Hpb⟩ := main_rotated_connection ht (x := b) (c := p') hne
    (by simpa only [show 16 * t / 16 = t by ring] using hb) H
  obtain ⟨Zb', HZb', Hpb'⟩ := main_rotated_connection ht (x := b') (c := p') he
    (by simpa only [show 16 * t / 16 = t by ring] using hb') H
  let Δ (x y : Pt 1) (ω : X.Ω) := |X.passTime ω x y - dist x y|
  let Z : Fin 6 → X.Ω → ℝ := ![Za, Za', Zb, Zb', Δ a b, Δ a' b']
  have hM : ∀ ω x, X.ρ ω x ≤ M := fun ω x => (hρ ω x).2
  have hmZ (i : Fin 6) : AEMeasurable (Z i) X.P := by
    fin_cases i
    · exact HZa.1
    · exact HZa'.1
    · exact HZb.1
    · exact HZb'.1
    · exact aemeasurable_abs_passTime_sub_dist X a b
    · exact aemeasurable_abs_passTime_sub_dist X a' b'
  have hconnMoment (Y : X.Ω → ℝ) (HY : Cited.IsOs X.P 1 (G * trialQ L A t) Y)
      (hY : ∀ ω, 0 ≤ Y ω) :
      ∫⁻ ω, ENNReal.ofReal (Real.exp (6 * lam * Y ω / q)) ∂X.P ≤ ENNReal.ofReal C' := by
    refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)).trans
      (HY.2.trans ?_)
    · rw [Real.rpow_one, max_eq_left (hY ω)]
      calc
        6 * lam * Y ω / q = (6 * lam / q) * Y ω := by ring
        _ ≤ (1 / (G * trialQ L A t)) * Y ω := mul_le_mul_of_nonneg_right hrate (hY ω)
        _ = _ := by ring
    · exact (by norm_num : (2 : ℝ≥0∞) = ENNReal.ofReal 2) ▸
        ENNReal.ofReal_le_ofReal (le_max_left 2 C)
  have hchordMoment (x y : Pt 1)
      (hl : (c₁ / 2) * L ≤ dist x y) (hu : dist x y ≤ (B + 2) * L) :
      ∫⁻ ω, ENNReal.ofReal (Real.exp (6 * lam * Δ x y ω / q)) ∂X.P ≤ ENNReal.ofReal C' :=
    (hchord X hn hm hρ L A ((le_max_left _ _).trans hL₀) htrial s hs x y hl hu).trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hs8 : 2 * t ≤ s / 8 := by linarith only [hshort]
  have hBmul : (B + 2) * s ≤ (B + 2) * L :=
    mul_le_mul_of_nonneg_left hsL (by positivity)
  have hZ (i : Fin 6) :
      ∫⁻ ω, ENNReal.ofReal (Real.exp (6 * lam * Z i ω / q)) ∂X.P ≤ ENNReal.ofReal C' := by
    fin_cases i
    · exact hconnMoment _ HZa fun ω => (Hpa ω).1
    · exact hconnMoment _ HZa' fun ω => (Hpa' ω).1
    · exact hconnMoment _ HZb fun ω => (Hpb ω).1
    · exact hconnMoment _ HZb' fun ω => (Hpb' ω).1
    · exact hchordMoment a b (by linarith only [hab, hdist.1, hs, ht, mul_pos hc₁ hL])
        (by linarith only [hab, hdist.2, hs8, hBmul, hs₀])
    · exact hchordMoment a' b' (by linarith only [hab', hdist.1, hs, hs8, mul_pos hc₁ hL])
        (by linarith only [hab', hdist.2, ht, hBmul, hs₀])
  have hbound (ω : X.Ω) :
      cellDev X (vseg t₀ y₀ ℓ₀) (vseg (t₀ + s) y₁ ℓ₁) ω ≤ (∑ i, Z i ω) + K * q := by
    have hnon : 0 ≤ (∑ i, Z i ω) + K * q := by
      have hsum : 0 ≤ ∑ i, Z i ω := by
        apply Finset.sum_nonneg
        intro i _
        fin_cases i
        · exact (Hpa ω).1
        · exact (Hpa' ω).1
        · exact (Hpb ω).1
        · exact (Hpb' ω).1
        · exact abs_nonneg _
        · exact abs_nonneg _
      exact add_nonneg hsum (mul_nonneg (by dsimp only [K, D]; positivity) hq.le)
    refine main_sup_le _ hnon fun u => main_sup_le _ hnon fun v => ?_
    have hu : dist (u : Pt 1) p ≤ δ := (main_vseg_dist u.property).trans
      (div_le_div_of_nonneg_right hℓ₀ (by norm_num))
    have hv : dist (v : Pt 1) p' ≤ δ := (main_vseg_dist v.property).trans
      (div_le_div_of_nonneg_right hℓ₁ (by norm_num))
    have hδs : 4 * δ ≤ s := by linarith only [hδt, hts, hs₀]
    obtain ⟨_, hex⟩ := profile_excess he hs₀ heq hdist.1 hδs hu hv
    have hcurv : 4 * δ ^ 2 / s = q := by
      rw [hδsq]
      field_simp
    rw [hcurv] at hex
    have hau := (Hpa ω).2 u hu
    have ha'u := (Hpa' ω).2 u hu
    have hbv := (Hpb ω).2 v hv
    have hb'v := (Hpb' ω).2 v hv
    rw [inner_neg_right, sub_neg_eq_add] at ha'u hbv
    have hinle : ⟪(v : Pt 1) - u, e⟫ ≤ dist (u : Pt 1) v := by
      rw [dist_comm, dist_eq_norm]
      exact inner_le_norm he _
    have hdev := profile_pointwise hM ω hin hin' hau ha'u hbv hb'v hex hinle
      (add_nonneg (Hpa ω).1 hE) (add_nonneg (Hpa' ω).1 hE)
      (add_nonneg (Hpb ω).1 hE) (add_nonneg (Hpb' ω).1 hE)
    have hsum : (∑ i, Z i ω) = Za ω + Za' ω + Zb ω + Zb' ω + Δ a b ω + Δ a' b' ω := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Z, Matrix.cons_val_zero,
        Matrix.cons_val_succ, add_zero]
      ring
    have hallow : K * q = 4 * E + q := by dsimp only [K, E]; rw [hqt]; ring
    rw [hsum, hallow]
    dsimp only [Δ]
    linarith only [hdev]
  have hmoment := main_moment_six hq hlam Z _ hmZ hZ hbound
  rwa [mul_div_assoc, mul_div_cancel_right₀ K hq.ne'] at hmoment

/-- The tube cell input follows from the same chain estimate. -/
theorem cell_estimate_of_chain (m M : ℝ)
    (chain : ∃ θ C : ℝ, 0 < θ ∧ ∀ (X : Setting.{u} 1)
      (_ : X.IsNormalized) (_ : 0 < m) (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ),
      TrialScale X L A → ∀ (k : ℕ), 1 ≤ k → ∀ l : ℝ, (k : ℝ) * L ≤ l → l ≤ 2 * k * L →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * |X.TRV l ω - l| / A)) ∂X.P ≤ ENNReal.ofReal (C ^ k)) :
    FPPFluctuations.Tube.cellEstimate.{u} m M :=
  lintegral_exp_cellDev_of_chain m M chain

/-- Lemma `cells` (l.195–232) for cells: exponential moments at every parameter `λ`, all ratios `c₁
≤ s/L ≤ 1`.
-/
theorem lintegral_exp_cellDev_of_trialScale (m M : ℝ) : ∀ B lam c₁ : ℝ, 0 < B → 0 < lam → 0 < c₁ →
    c₁ ≤ 1 → ∃ C ε₀ L₀ : ℝ, 0 < ε₀ ∧ ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ), L₀ ≤ L → TrialScale X L A → A ≤ ε₀ * L →
    ∀ s : ℝ, c₁ * L ≤ s → s ≤ L → ∀ t₀ y₀ y₁ ℓ₀ ℓ₁ : ℝ, ℓ₀ ≤ trialW L A s → ℓ₁ ≤ trialW L A s →
      |y₁ - y₀| ≤ B * s →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (lam *
        cellDev X (vseg t₀ y₀ ℓ₀) (vseg (t₀ + s) y₁ ℓ₁) ω / trialQ L A s)) ∂X.P ≤ ENNReal.ofReal C
        :=
  lintegral_exp_cellDev_of_chain m M (lintegral_exp_chain_le m M)

/-- The cell estimate in the form consumed by Lemma `tube`. -/
theorem cell_estimate_holds (m M : ℝ) : FPPFluctuations.Tube.cellEstimate.{u} m M :=
  cell_estimate_of_chain m M (lintegral_exp_chain_le m M)

end FPPFluctuations.Cells
