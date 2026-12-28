/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.StepSpatial

/-! # Summing native work over one centered link -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex Finset LeanDirac Stage1Native.SharedAction
open LeanGauge.Matter (cross)
noncomputable section

private theorem pair_sum_fin (s : Finset CubicSite) (x y : Profile CubicSite) {X Y : ℝ}
    (hx : SpatialBound 2 x X) (hy : SpatialBound 2 y Y) :
    (∑ i ∈ s, |realPair (x i) (y i)|) ≤ X * Y :=
  let H := hx.abs_pair_sum hy
  (H.1.sum_le_tsum s fun _ _ => abs_nonneg _).trans H.2

private theorem cross_sum_fin (s : Finset CubicSite) (x y : Profile CubicSite) {X Y : ℝ}
    (hx : SpatialBound 2 x X) (hy : SpatialBound 2 y Y) :
    (∑ i ∈ s, |cross (x i) (y i)|) ≤ X * Y := by
  have hI : SpatialBound 2 (fun i => I * x i) X := by
    simpa only [norm_I, one_mul] using hx.mul_const I
  have he (i : CubicSite) : cross (x i) (y i) = realPair (I * x i) (y i) := by
    simp [cross, realPair, mul_re, mul_im]; ring
  simp_rw [he]
  exact pair_sum_fin s _ _ hI hy

/-- The true staggered charge source pairs only the regulator deviation
    acting on the reference matter and the full compensated matter input.
    In particular the common leading real onsite term contributes zero. -/
theorem relative_charge_input_bound (h : ℝ) (hh : h ≠ 0) (live ref : History) (n : ℕ)
    {A U K F : ℝ} (hA : 0 < A) (hU : 0 < U) (hK : 0 < K) :
    let p := (ref (n + 1)).1
    let b := fun i => (ref (n + 1)).2 i - 19
    let u := fun i => (live (n + 1)).1 i - p i
    let v := fun i => (live (n + 1)).2 i - (ref (n + 1)).2 i
    SpatialBound 3 p A → SpatialBound 2 u U → SpatialBound 6 v K →
    SpatialBound 2 (fun i => matterErrorInput h live ref n i / (h : ℂ) ^ 2 -
      leadingMatterForce (p i) (b i) (u i) (v i)) F →
    Summable (fun i => |cross (u i) (matterErrorInput h live ref n i)|) ∧
      (∑' i, |cross (u i) (matterErrorInput h live ref n i)|) ≤ h ^ 2 * (38 * A * U * K + U * F)
        := by
  intro p b u v hp hu hv hf
  let R i := matterErrorInput h live ref n i / (h : ℂ) ^ 2 - leadingMatterForce (p i) (b i) (u i)
    (v i)
  let L i := leadingMatterForce (p i) (b i) (u i) (v i)
  have hx (i : CubicSite) : matterErrorInput h live ref n i = (h : ℂ) ^ 2 * (L i + R i) := by
    have hcancel : L i + R i = matterErrorInput h live ref n i / (h : ℂ) ^ 2 := by
      dsimp only [R]
      ring
    rw [hcancel, mul_div_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hh))]
  have hy (i : CubicSite) : cross (u i) ((h : ℂ) ^ 2 * (L i + R i)) =
      h ^ 2 * (cross (u i) (L i) + cross (u i) (R i)) := by
    rw [← ofReal_pow]
    simp only [cross, mul_add, Complex.add_im, Complex.mul_im, Complex.mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero, add_zero]
    ring
  have hfin (s : Finset CubicSite) :
      (∑ i ∈ s, |cross (u i) (matterErrorInput h live ref n i)|) ≤ h ^ 2 * (38 * A * U * K + U *
        F) := by
    calc
      _ ≤ ∑ i ∈ s, h ^ 2 * (|cross (u i) (L i)| + |cross (u i) (R i)|) := by
        apply sum_le_sum
        intro i _
        rw [hx, hy, abs_mul, abs_of_nonneg (sq_nonneg h)]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg h)
      _ ≤ _ := by
        rw [← mul_sum, sum_add_distrib]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (leading_charge_source_sum s p b u v hA hU hK hp hu hv)
            (cross_sum_fin s u R hu hf)) (sq_nonneg h)
  exact ⟨summable_of_sum_le (fun _ => abs_nonneg _) hfin, Real.tsum_le_of_sum_le (fun _ =>
    abs_nonneg _) hfin⟩

private theorem sum_abs_work_parts (s : Finset CubicSite) (w x y z f g : CubicSite → ℝ)
    {X Y Z F G : ℝ}
    (hw : ∀ i, w i = x i + y i + z i + 2 * f i + 2 * g i)
    (hx : (∑ i ∈ s, |x i|) ≤ X) (hy : (∑ i ∈ s, |y i|) ≤ Y)
    (hz : (∑ i ∈ s, |z i|) ≤ Z) (hf : (∑ i ∈ s, |f i|) ≤ F)
    (hg : (∑ i ∈ s, |g i|) ≤ G) :
    (∑ i ∈ s, |w i|) ≤ X + Y + Z + 2 * F + 2 * G := by
  calc
    _ ≤ ∑ i ∈ s, (|x i| + |y i| + |z i| + 2 * |f i| + 2 * |g i|) := by
      apply sum_le_sum
      intro i _
      rw [hw]
      have h₁ := (abs_add_le (x i + y i) (z i)).trans (add_le_add (abs_add_le (x i) (y i)) le_rfl)
      have h₂ := (abs_add_le (x i + y i + z i) (2 * f i)).trans (add_le_add h₁ le_rfl)
      have h := (abs_add_le (x i + y i + z i + 2 * f i) (2 * g i)).trans (add_le_add h₂ le_rfl)
      simpa only [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] using h
    _ ≤ _ := by
      simp only [sum_add_distrib, ← mul_sum]
      exact add_le_add (add_le_add (add_le_add (add_le_add hx hy) hz)
        (mul_le_mul_of_nonneg_left hf (by norm_num))) (mul_le_mul_of_nonneg_left hg (by norm_num))

/-- Integrate every term of the actual compensated work density from
    separate spatial estimates. The force rows here are the exact inputs
    after removal of the phase-aligned reciprocal interaction. -/
theorem compensated_work_one_step (h : ℝ) (z : ℂ) (live ref : History) (n : ℕ)
    {Jp Jc Jalign L Fp Fc A B U K Du Dv : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hU : 0 < U) (hK : 0 < K)
    (hDu : 0 < Du) (hDv : 0 < Dv) :
    let P := fun j i => (live j).1 i - (ref j).1 i
    let C := fun j i => (live j).2 i - (ref j).2 i
    let a := centeredAlignedMean z (fun j => (ref j).1) n
    let b := centeredAlignedMean 1 (fun j i => (ref j).2 i - 19) n
    let u := centeredAlignedMean z P n
    let v := centeredAlignedMean 1 C n
    let da := centeredAlignedIncrement z (fun j => (ref j).1) n
    let db := centeredAlignedIncrement 1 (fun j i => (ref j).2 i - 19) n
    let du := centeredAlignedIncrement z P n
    let dv := centeredAlignedIncrement 1 C n
    let Wp := rotatingTest z (P n) (P (n + 1)) (P (n + 2))
    let Wc := rotatingTest 1 (C n) (C (n + 1)) (C (n + 2))
    let Lp := fun i => leadingMatterForce (a i) (b i) (u i) (v i)
    let Lc := fun i => leadingRegulatorForce (a i) (u i)
    SpatialBound 2 Wp Jp → SpatialBound 2 Wc Jc →
    SpatialBound 2 (fun i => Wp i - 2 * du i) Jalign → SpatialBound 2 Lp L →
    SpatialBound 2 (fun i => matterErrorInput h live ref n i / (h : ℂ) ^ 2 - Lp i) Fp →
    SpatialBound 2 (fun i => regulatorErrorInput h live ref n i / (h : ℂ) ^ 2 - Lc i) Fc →
    SpatialBound 3 da A → (∀ i, ‖db i‖ ≤ B) →
    SpatialBound 2 u U → SpatialBound 6 v K → SpatialBound 2 du Du → SpatialBound 2 dv Dv →
    Summable (fun i => |compensatedWorkDensity h z live ref n i|) ∧
      (∑' i, |compensatedWorkDensity h z live ref n i|) ≤
        Jp * Fp + Jc * Fc + Jalign * L + 2 * (19 * B * U ^ 2 + 38 * A * U * K) + 2 * (19 * (B +
          Dv) * Du ^ 2 + 38 * A * Du * Dv) := by
  intro P C a b u v da db du dv Wp Wc Lp Lc hWp hWc hAlign hLp hp hc hda hdb hu hv hdu hdv
  let X i := realPair (Wp i) (matterErrorInput h live ref n i / (h : ℂ) ^ 2 - Lp i)
  let Y i := realPair (Wc i) (regulatorErrorInput h live ref n i / (h : ℂ) ^ 2 - Lc i)
  let Z i := realPair (Wp i - 2 * du i) (Lp i)
  let F i := 19 * (db i).re * normSq (u i) + 38 * (v i).re * realPair (da i) (u i)
  let G i := 19 * (((db i).re + (dv i).re) * normSq (du i) + 2 * (dv i).re * realPair (da i) (du i))
  let M := Jp * Fp + Jc * Fc + Jalign * L + 2 * (19 * B * U ^ 2 + 38 * A * U * K) + 2 * (19 * (B +
    Dv) * Du ^ 2 + 38 * A * Du * Dv)
  have hcol (x y a r : ℝ) : 19 * ((x + y) * a + 2 * y * r) = 19 * (x + y) * a + 38 * y * r := by
    ring
  have hWork (i : CubicSite) : compensatedWorkDensity h z live ref n i = X i + Y i + Z i + 2 * F i
    + 2 * G i := rfl
  have hG (i : CubicSite) : ‖(db + dv) i‖ ≤ B + Dv :=
    (norm_add_le _ _).trans (add_le_add (hdb i) (hdv.site_le (by decide) i))
  have hfin (s : Finset CubicSite) : (∑ i ∈ s, |compensatedWorkDensity h z live ref n i|) ≤ M := by
    have hX := pair_sum_fin s _ _ hWp hp
    have hY := pair_sum_fin s _ _ hWc hc
    have hZ := pair_sum_fin s _ _ hAlign hLp
    have hR := finite_onsite_work_bound s da db u v hA hB hU hK
      (fun i _ => hdb i) (hda.2 s) (hu.2 s) (hv.2 s)
    have hC := finite_onsite_work_bound s da (db + dv) du dv hA (by positivity : 0 ≤ B + Dv) hDu hDv
      (fun i _ => hG i) (hda.2 s) (hdu.2 s) (hdv.sixth_of_sq.2 s)
    have hC' : (∑ i ∈ s, |G i|) ≤ 19 * (B + Dv) * Du ^ 2 + 38 * A * Du * Dv := by
      simpa only [G, hcol, Pi.add_apply, add_re] using hC
    exact sum_abs_work_parts s _ X Y Z F G hWork hX hY hZ hR hC'
  exact ⟨summable_of_sum_le (fun _ => abs_nonneg _) hfin, Real.tsum_le_of_sum_le (fun _ =>
    abs_nonneg _) hfin⟩

/-- One centered step at the slow-time rate. The hypotheses isolate
    spatial norms of the live profiles, force differences and reference
    increments; none assumes an inequality for the total work itself. -/
theorem slow_step_feedback_bound (h eps : ℝ) (z : ℂ) (live ref : History) (n : ℕ)
    {K A B L M R D : ℝ} (hh : 0 < h) (he : 0 < eps) (he₁ : eps ≤ 1) (hhe : h ≤ eps)
    (hgap : 4 * h ≤ |z.im|) (hK : 0 < K) (hKE : K ≤ eps ^ 2)
    (hA : 0 < A) (hB : 0 ≤ B) (hL : 0 ≤ L) (hR : 0 ≤ R) (hD : 0 ≤ D) :
    let P := fun j i => (live j).1 i - (ref j).1 i
    let C := fun j i => (live j).2 i - (ref j).2 i
    let p := (ref (n + 1)).1
    let q := fun i => (ref (n + 1)).2 i - 19
    let a := centeredAlignedMean z (fun j => (ref j).1) n
    let b := centeredAlignedMean 1 (fun j i => (ref j).2 i - 19) n
    let u := centeredAlignedMean z P n
    let v := centeredAlignedMean 1 C n
    let da := centeredAlignedIncrement z (fun j => (ref j).1) n
    let db := centeredAlignedIncrement 1 (fun j i => (ref j).2 i - 19) n
    let du := centeredAlignedIncrement z P n
    let dv := centeredAlignedIncrement 1 C n
    let Wp := rotatingTest z (P n) (P (n + 1)) (P (n + 2))
    let Wc := rotatingTest 1 (C n) (C (n + 1)) (C (n + 2))
    let Lp := fun i => leadingMatterForce (a i) (b i) (u i) (v i)
    let Lc := fun i => leadingRegulatorForce (a i) (u i)
    let J := fun i => cross (P (n + 1) i) (matterErrorInput h live ref n i)
    SpatialBound 2 Wp (2 * h * K) → SpatialBound 2 Wc (2 * h * K) →
    SpatialBound 2 (fun i => Wp i - 2 * du i) (38 * h ^ 2 * K) → SpatialBound 2 Lp (L * eps * K) →
    SpatialBound 2 (fun i => matterErrorInput h live ref n i / (h : ℂ) ^ 2 - Lp i) (M * eps ^ 2 *
      K + D) →
    SpatialBound 2 (fun i => regulatorErrorInput h live ref n i / (h : ℂ) ^ 2 - Lc i) (M * eps ^ 2
      * K + D) →
    SpatialBound 3 da (h * eps ^ 3 * A) → (∀ i, ‖db i‖ ≤ h * eps ^ 4 * B) →
    SpatialBound 2 u (K / eps) → SpatialBound 6 v K → SpatialBound 2 du (h * K) → SpatialBound 2
      dv (h * K) →
    SpatialBound 3 p (eps * A) → SpatialBound 2 (P (n + 1)) (K / eps) → SpatialBound 6 (C (n + 1))
      K →
    SpatialBound 2 (fun i => matterErrorInput h live ref n i / (h : ℂ) ^ 2 -
      leadingMatterForce (p i) (q i) (P (n + 1) i) (C (n + 1) i)) (R * eps ^ 2 * K + D) →
    Summable (fun i => |compensatedWorkDensity h z live ref n i|) ∧ Summable (fun i => |J i|) ∧
      (∑' i, |compensatedWorkDensity h z live ref n i|) + (4 * eps ^ 2/|z.im|) * (∑' i, |J i|) ≤
        (4 * M + 38 * L + 76 * B + 190 * A + 38 + R) * h * eps ^ 2 * K ^ 2 + 5 * h * K * D := by
  intro P C p q a b u v da db du dv Wp Wc Lp Lc J hWp hWc hAlign hLp hp hc hda hdb hu hv hdu hdv
    hMidp hMidu hMidv hCharge
  have hU : 0 < K / eps := div_pos hK he
  obtain ⟨hWs, hW⟩ := compensated_work_one_step h z live ref n
    (show 0 < h * eps ^ 3 * A by positivity) (show 0 ≤ h * eps ^ 4 * B by positivity) hU hK
    (show 0 < h * K by positivity) (show 0 < h * K by positivity)
    hWp hWc hAlign hLp hp hc hda hdb hu hv hdu hdv
  obtain ⟨hJs, hJ⟩ := relative_charge_input_bound h hh.ne' live ref n
    (show 0 < eps * A by positivity) hU hK hMidp hMidu hMidv hCharge
  refine ⟨hWs, hJs, (add_le_add hW (mul_le_mul_of_nonneg_left hJ (by positivity))).trans ?_⟩
  have hgap₀ : 0 < |z.im| := (by positivity : (0 : ℝ) < 4 * h) |>.trans_le hgap
  have hweight : 4 * eps ^ 2/|z.im| ≤ eps ^ 2 / h := by
    apply (div_le_div_iff₀ hgap₀ hh).2
    nlinarith only [mul_le_mul_of_nonneg_right hgap (sq_nonneg eps)]
  have hcharge : (4 * eps ^ 2/|z.im|) * (h ^ 2 * (38 * (eps * A) * (K / eps) * K + (K / eps) * (R
    * eps ^ 2 * K + D))) ≤
      (38 * A + R) * h * eps ^ 2 * K ^ 2 + h * K * D := by
    refine (mul_le_mul_of_nonneg_right hweight (by positivity)).trans ?_
    have heD := mul_le_mul_of_nonneg_right he₁ (show 0 ≤ h * K * D by positivity)
    have heR := mul_le_mul_of_nonneg_right he₁ (show 0 ≤ R * h * eps ^ 2 * K ^ 2 by positivity)
    calc
      _ = 38 * A * h * eps ^ 2 * K ^ 2 + R * h * eps ^ 3 * K ^ 2 + h * eps * K * D := by
        field_simp [he.ne', hh.ne']; ring
      _ ≤ _ := by nlinarith only [heD, heR]
  have href : 2 * (19 * (h * eps ^ 4 * B) * (K / eps) ^ 2 + 38 * (h * eps ^ 3 * A) * (K / eps) *
    K) =
      (38 * B + 76 * A) * h * eps ^ 2 * K ^ 2 := by field_simp [he.ne']; ring
  have hε₂ : eps ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ he.le he₁ 2
  have hε₄ : eps ^ 4 ≤ eps ^ 2 := by
    rw [show eps ^ 4 = eps ^ 2 * eps ^ 2 by ring]
    exact mul_le_of_le_one_right (sq_nonneg _) hε₂
  have hε₃ : eps ^ 3 ≤ eps ^ 2 := by
    rw [show eps ^ 3 = eps ^ 2 * eps by ring]
    exact mul_le_of_le_one_right (sq_nonneg _) he₁
  have hh₂ : h ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hh.le (hhe.trans he₁) 2
  have hcu : 2 * (19 * (h * eps ^ 4 * B + h * K) * (h * K) ^ 2 + 38 * (h * eps ^ 3 * A) * (h * K)
    * (h * K)) ≤
      (38 * B + 38 + 76 * A) * h * eps ^ 2 * K ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_right hε₄ (show 0 ≤ 38 * B * h ^ 3 * K ^ 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hKE (show 0 ≤ 38 * h ^ 3 * K ^ 2 by positivity)
    have h₃ := mul_le_mul_of_nonneg_right hε₃ (show 0 ≤ 76 * A * h ^ 3 * K ^ 2 by positivity)
    have h₄ := mul_le_mul_of_nonneg_right hh₂ (show 0 ≤ (38 * B + 38 + 76 * A) * h * eps ^ 2 * K ^
      2 by positivity)
    nlinarith only [h₁, h₂, h₃, h₄]
  have hal := mul_le_mul_of_nonneg_right hhe (show 0 ≤ 38 * L * h * eps * K ^ 2 by positivity)
  rw [href]
  nlinarith only [hcharge, hcu, hal]

/-- Convert the absolute feedback estimate into an upper bound on the
    signed energy increment of the native step. Bond-energy hypotheses
    supply the boundary cancellation used in the signed identity. -/
theorem live_energy_step_of_spatial_work (h eps : ℝ) (hh : h ≠ 0) (z : ℂ) (mu : ℝ)
    (carrier : Carrier h z mu) (p0 c0 p1 c1 : Profile CubicSite) (ref : History) (n : ℕ)
    {Jp Jc U Kp Kc B : ℝ} :
    let live := polarizedHistory h p0 c0 p1 c1
    let P := fun j i => (live j).1 i - (ref j).1 i
    let C := fun j i => (live j).2 i - (ref j).2 i
    let W := compensatedWorkDensity h z live ref n
    let J := fun i => cross (P (n + 1) i) (matterErrorInput h live ref n i)
    RelativeLinkSummable h z live ref n → RelativeLinkSummable h z live ref (n + 1) →
    SpatialBound 2 (rotatingTest z (P n) (P (n + 1)) (P (n + 2))) Jp →
    SpatialBound 2 (rotatingTest 1 (C n) (C (n + 1)) (C (n + 2))) Jc →
    SpatialBound 2 (P (n + 1)) U → BondBound 2 (P (n + 1)) Kp → BondBound 2 (C (n + 1)) Kc →
    Summable (fun i => |W i|) → Summable (fun i => |J i|) →
    (∑' i, |W i|) + (4 * eps ^ 2/|z.im|) * (∑' i, |J i|) ≤ B →
    liveRelativeEnergy h eps z live ref (n + 1) - liveRelativeEnergy h eps z live ref n ≤ B := by
  intro live P C W J hold hnext hWp hWc hU hKp hKc hW hJ hbudget
  have hw : Summable W := Summable.of_norm (by simpa only [Real.norm_eq_abs] using hW)
  have hj : Summable J := Summable.of_norm (by simpa only [Real.norm_eq_abs] using hJ)
  have hWle := Summable.tsum_le_tsum (fun i => le_abs_self (W i)) hw hW
  have hJsite (i : CubicSite) : (4 * eps ^ 2 / z.im) * J i ≤ (4 * eps ^ 2/|z.im|) * |J i| := by
    refine (le_abs_self _).trans_eq ?_
    rw [abs_mul, abs_div, abs_of_nonneg (by positivity : 0 ≤ 4 * eps ^ 2)]
  have hJle : (4 * eps ^ 2 / z.im) * (∑' i, J i) ≤ (4 * eps ^ 2/|z.im|) * (∑' i, |J i|) := by
    simpa only [tsum_mul_left] using Summable.tsum_le_tsum hJsite (hj.mul_left _) (hJ.mul_left _)
  have he : liveRelativeEnergy h eps z live ref (n + 1) - liveRelativeEnergy h eps z live ref n =
      (∑' i, W i) + (4 * eps ^ 2 / z.im) * (∑' i, J i) :=
    live_compensated_work_sbp h eps hh z mu carrier p0 c0 p1 c1 ref n
      hold hnext hWp hWc hU hKp hKc
  rw [he]
  exact (add_le_add hWle hJle).trans hbudget

/-- The local estimate has the required form for the earlier slow-time
    continuation theorem once the link energy controls the spatial size
    budget and the reference defect has a uniform bound. -/
theorem slow_step_feedback_young {h eps K D C M N : ℝ}
    (hh : 0 ≤ h) (he : 0 < eps) (hC : 0 ≤ C)
    (hK : K ^ 2 ≤ M) (hD : (D / eps ^ 2) ^ 2 ≤ N) :
    C * h * eps ^ 2 * K ^ 2 + 5 * h * K * D ≤ (C + 5 / 2) * (h * eps ^ 2) * M + (h * eps ^ 2) * (5
      / 2 * N) := by
  have hmul : h * eps ^ 2 * (5 * K * (D / eps ^ 2)) = 5 * h * K * D := by field_simp [he.ne']
  have hy : 5 * K * (D / eps ^ 2) ≤ (5 / 2) * (K ^ 2 + (D / eps ^ 2) ^ 2) := by
    nlinarith only [sq_nonneg (K - D / eps ^ 2)]
  have hsum := mul_le_mul_of_nonneg_left hy (show 0 ≤ h * eps ^ 2 by positivity)
  rw [hmul] at hsum
  have h1 := mul_le_mul_of_nonneg_left hK (show 0 ≤ (C + 5 / 2) * (h * eps ^ 2) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hD (show 0 ≤ (h * eps ^ 2) * (5 / 2) by positivity)
  nlinarith only [hsum, h1, h2]

end
end C19SchrodingerPoisson
