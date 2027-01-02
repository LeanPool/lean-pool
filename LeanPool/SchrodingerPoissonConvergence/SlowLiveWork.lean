/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.AlignedLinkBounds
public import LeanPool.SchrodingerPoissonConvergence.SlowAdmissibility
public import LeanPool.SchrodingerPoissonConvergence.StandingTimeBudget
public import LeanPool.SchrodingerPoissonConvergence.StepWork

/-! # Standing-reference work from an incoming link and the native forces -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex Filter LeanDirac Stage1Native.SharedAction
open scoped Topology
noncomputable section

/-- Exact shared native middle-force remainder bound used by standing and moving reference work. -/
theorem slow_middle_remainders (h eps : ℝ) (hh : h ≠ 0) (he : 0 < eps) (he₁ : eps ≤ 1)
    (z : ℂ) (live ref : History) (n : ℕ) {K D : ℝ} (hK : 0 < K) (hS : 15 * K ≤ eps ^ 2)
    (href : SlowSpatialReference h eps ref n D) :
    let u := fun j i => (live j).1 i - (ref j).1 i
    let v := fun j i => (live j).2 i - (ref j).2 i
    let p := (ref (n + 1)).1
    let b := fun i => (ref (n + 1)).2 i - 19
    IncomingEnergyBounds h eps z u v n K →
    Tendsto (u (n + 1)) cofinite (𝓝 0) → Tendsto (v (n + 1)) cofinite (𝓝 0) →
    SpatialBound 2 (fun i => matterErrorInput h live ref n i / (h : ℂ) ^ 2 -
      leadingMatterForce (p i) (b i) (u (n + 1) i) (v (n + 1) i)) (2000 * eps ^ 2 * K + D) ∧
    SpatialBound 2 (fun i => regulatorErrorInput h live ref n i / (h : ℂ) ^ 2 -
      leadingRegulatorForce (p i) (u (n + 1) i)) (2000 * eps ^ 2 * K + D) := by
  intro u v p b hin hfu hfv
  have hP : eps ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ he.le he₁ 2
  have hA : SpatialBound 3 (stencil infiniteC19 (fun i => (19 + b i) * p i)) (eps ^ 2) := by
    have h (i : CubicSite) : 19 + b i = (ref (n + 1)).2 i := by dsimp only [b]; ring
    simpa only [h] using href.area
  have heq : (15 * K / 3) ^ 2 = (5 * K) ^ 2 := by ring
  obtain ⟨hm, hc⟩ := live_middle_force_from_bonds h hh live ref n
    (P := eps ^ 2) (A := eps) (B := 1) (U := 2 * K / eps) (K := 15 * K) (Dp := D) (Dc := D)
    (sq_pos_of_pos he) hP he zero_lt_one (by positivity) hS href.matterPointwise
      href.regulatorPointwise
    href.matterBonds href.regulatorBonds hA href.matterThird href.regulatorSixth hin.matterMiddle
      hfu hfv
    hin.matterBonds.1 hin.regulatorBonds.1 (heq ▸ hin.matterBonds.2) (heq ▸ hin.regulatorBonds.2)
    href.matterDefect href.regulatorDefect
  have hε₃ : eps ^ 3 ≤ eps ^ 2 := by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg eps) he₁
  have hS₀ : 0 ≤ 15 * K := by positivity
  have hS₁ : 15 * K ≤ 1 := hS.trans hP
  have hS₂ : (15 * K) ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hS₀ hS₁ 2
  have hP4 : eps ^ 4 ≤ eps ^ 2 := by
    rw [show eps ^ 4 = eps ^ 2 * eps ^ 2 by ring]
    exact mul_le_of_le_one_right (sq_nonneg eps) hP
  have hwell₀ := mul_le_mul_of_nonneg_right hS₂ (show 0 ≤ 20 * eps ^ 4 * (15 * K) by positivity)
  have hwell₁ := mul_le_mul_of_nonneg_right hP4 (show 0 ≤ 600 * K by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hε₃ hK.le
  have h₀ : 0 ≤ eps ^ 2 * K := by positivity
  have hdiv (r : ℝ) : r * (eps ^ 2) ^ 2 * (2 * K / eps) = r * (2 * eps ^ 3 * K) := by field_simp
    [he.ne']
  refine ⟨hm.mono (by rw [hdiv 11]; nlinarith only [h₃, h₀]), hc.mono ?_⟩
  rw [hdiv 6]
  nlinarith only [h₃, h₀, hwell₀, hwell₁]

/-- The standing reference gives the compensated one-step bound from the
    incoming error norms. The outgoing work directions are derived from
    the freely evolving pair. The three temporal reference bounds are kept
    in their launch-only form. -/
theorem standing_live_work (h eps : ℝ) (z w : ℂ) (mu : ℝ) (carrier : Carrier h z mu)
    (hw : ‖w‖ = 1) (hh : 0 < h) (he : 0 < eps) (he₁ : eps ≤ 1) (hhe : h ≤ eps)
    (hgap : 4 * h ≤ |z.im|) (p c : Profile CubicSite) (n : ℕ) {K D A : ℝ}
    (hK : 0 < K) (hKs : K ≤ eps ^ 2 / 2000000) (hD : D ≤ eps ^ 2 * K)
    (hA : 1 ≤ A) (hp : SpatialBound 3 p eps) (hc : ∀ i, ‖c i - 19‖ ≤ eps ^ 2 / 1216)
    (hphase : ‖w - z‖ ≤ h * eps ^ 2 * A) :
    let live := standingLive h w p c
    let ref := standingReference w p c
    let u := fun j i => (live j).1 i - (ref j).1 i
    let v := fun j i => (live j).2 i - (ref j).2 i
    let a := centeredAlignedMean z (fun j => (ref j).1) n
    let B := 100000 * K
    SlowSpatialReference h eps ref n D →
    SpatialBound 2 (fun i => a i - (ref (n + 1)).1 i) (eps ^ 2 * K) →
    IncomingEnergyBounds h eps z u v n K →
    Tendsto (u (n + 1)) cofinite (𝓝 0) → Tendsto (v (n + 1)) cofinite (𝓝 0) →
    Tendsto (u (n + 2)) cofinite (𝓝 0) → Tendsto (v (n + 2)) cofinite (𝓝 0) →
    let J := fun i => LeanGauge.Matter.cross (u (n + 1) i) (matterErrorInput h live ref n i)
    Summable (fun i => |compensatedWorkDensity h z live ref n i|) ∧ Summable (fun i => |J i|) ∧
      ((∑' i, |compensatedWorkDensity h z live ref n i|) + (4 * eps ^ 2/|z.im|) * (∑' i, |J i|) ≤
        (4771 + 190 * A) * h * eps ^ 2 * B ^ 2 + 5 * h * B * D) ∧
      (RelativeLinkSummable h z live ref n → RelativeLinkSummable h z live ref (n + 1) →
        liveRelativeEnergy h eps z live ref (n + 1) - liveRelativeEnergy h eps z live ref n ≤
          (4771 + 190 * A) * h * eps ^ 2 * B ^ 2 + 5 * h * B * D) := by
  intro live ref u v a B href haShift hin hfu hfv hnfu hnfv J
  let b := fun i => c i - 19
  let U := centeredAlignedMean z u n
  let V := centeredAlignedMean 1 v n
  let P := (ref (n + 1)).1
  let j := 30000 * h * K
  have hB : 0 < B := by dsimp only [B]; positivity
  have hBK : B ≤ eps ^ 2 := by dsimp only [B]; nlinarith only [hKs, sq_nonneg eps]
  have hh₁ := hhe.trans he₁
  have hsmall : 15 * K ≤ eps ^ 2 := by nlinarith only [hKs, sq_nonneg eps]
  have hp₀ (i : CubicSite) : ‖p i‖ ≤ eps ^ 2 := by
    have ht := href.matterPointwise i
    simpa only [ref, standingReference, phaseScale, norm_mul, norm_pow, hw, one_pow,
      one_mul] using ht
  have ha₃ : SpatialBound 3 a eps := standing_aligned_mean_bound z w carrier.unit hw p c n 3 hp
  have haPt (i : CubicSite) : ‖a i‖ ≤ eps ^ 2 := by
    change ‖(star z * (w ^ (n + 2) * p i) + z * (w ^ n * p i)) / 2‖ ≤ eps ^ 2
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    have ht := norm_add_le (star z * (w ^ (n + 2) * p i)) (z * (w ^ n * p i))
    simp only [norm_mul, norm_pow, norm_star, carrier.unit, hw, one_pow, one_mul] at ht
    linarith only [ht, hp₀ i]
  have ⟨hn, _⟩ := slow_outgoing_admissible h eps z mu carrier hh hh₁ he he₁ p c (phaseScale w p) c
    ref n hK hKs hD href hc hin hfu hfv hnfu hnfv
  have hback : 2 * h * K ≤ j := by dsimp only [j]; nlinarith only [mul_nonneg hh.le hK.le]
  have hfwd : 2 * h * (14010 * K) ≤ j := by dsimp only [j]; nlinarith only [mul_nonneg hh.le hK.le]
  have hbP := hin.matterIncrement.mono hback
  have hfP : SpatialBound 2 (fun i => u (n + 2) i - z * u (n + 1) i) j := hn.matterIncrement.mono
    hfwd
  have hbC : SpatialBound 2 (fun i => v (n + 1) i - 1 * v n i) j := by
    simpa only [one_mul] using hin.regulatorIncrement.mono hback
  have hfC : SpatialBound 2 (fun i => v (n + 2) i - 1 * v (n + 1) i) j := by
    simp only [one_mul]
    exact hn.regulatorIncrement.mono hfwd
  obtain ⟨hWP, hdu, hUdelta⟩ := aligned_link_bounds z carrier.unit u n hbP hfP
  obtain ⟨hWC, hdv, hVdelta⟩ := aligned_link_bounds 1 norm_one v n hbC hfC
  have hmid : (j + j) / 2 = j := by ring
  rw [hmid] at hdu hdv hUdelta hVdelta
  obtain ⟨hU₂, hU₆⟩ := centered_error_bounds z u n hin.matterMiddle hin.matterSixth hUdelta
  have hV₆ : SpatialBound 6 V (3 * (15 * K + j)) :=
    SpatialBound.six_of_norm_add hin.regulatorSixth hVdelta.sixth_of_sq (fun i => by
      have ht := norm_add_le (v (n + 1) i) (V i - v (n + 1) i)
      rw [show v (n + 1) i + (V i - v (n + 1) i) = V i by ring] at ht
      exact ht)
  have hJcap : j ≤ h * B := by dsimp only [j, B]; nlinarith only [mul_nonneg hh.le hK.le]
  have hJ₀ : j ≤ 30000 * K := by
    dsimp only [j]
    have ht := mul_le_mul_of_nonneg_right hh₁ (show 0 ≤ 30000 * K by positivity)
    linarith only [ht]
  have hUcap : 2 * K / eps + j ≤ B / eps := by
    apply (le_div_iff₀ he).mpr
    rw [add_mul, div_mul_cancel₀ _ he.ne']
    have ht := mul_le_of_le_one_right hVdelta.1 he₁
    dsimp only [B]
    nlinarith only [ht, hJ₀, hK.le]
  have hVcap : 3 * (15 * K + j) ≤ B := by dsimp only [B]; nlinarith only [hJ₀, hK.le]
  have hUsmall (i : CubicSite) : ‖U i‖ ≤ eps ^ 2 := (hU₆.site_le (by decide) i).trans (hVcap.trans
    hBK)
  have hVsmall (i : CubicSite) : ‖V i‖ ≤ eps ^ 2 := (hV₆.site_le (by decide) i).trans (hVcap.trans
    hBK)
  have hVms (i : CubicSite) : ‖v (n + 1) i‖ ≤ eps ^ 2 := (hin.regulatorSixth.site_le (by decide)
    i).trans hsmall
  have hUms (i : CubicSite) : ‖u (n + 1) i‖ ≤ eps ^ 2 := (hin.matterSixth.site_le (by decide)
    i).trans hsmall
  have hbSmall (i : CubicSite) : ‖b i‖ ≤ eps ^ 2 := href.regulatorPointwise i
  have hmeanB : centeredAlignedMean 1 (fun j i => (ref j).2 i - 19) n = b := by
    funext i
    simp only [centeredAlignedMean, star_one, one_mul, ref, standingReference, b]
    ring
  have hdB (i : CubicSite) : centeredAlignedIncrement 1 (fun j i => (ref j).2 i - 19) n i = 0 := by
    simp [centeredAlignedIncrement, ref, standingReference]
  have hD₀ := href.matterDefect.1
  have haPos : 0 < A := zero_lt_one.trans_le hA
  have hda : SpatialBound 3 (centeredAlignedIncrement z (fun j => (ref j).1) n) (h * eps ^ 3 * A)
    := by
    refine ((standing_aligned_matter_bounds z w carrier.unit hw p c n 3 hp).1).mono ?_
    have ht := mul_le_mul_of_nonneg_right hphase he.le
    nlinarith only [ht]
  have hL := leading_matter_spatial a b U V (P := 2 * eps ^ 2) (A := eps) (U := B / eps) (K := B)
    (by positivity) he hB (fun i => (norm_add_le _ _).trans (by
      linarith only [hbSmall i, hVsmall i]))
    ha₃ (hU₂.mono hUcap) (hV₆.mono hVcap)
  have hLScale : 38 * (2 * eps ^ 2 * (B / eps) + eps * B) = 114 * eps * B := by
    field_simp [he.ne']
    ring
  rw [hLScale] at hL
  obtain ⟨hm, hχ⟩ := slow_middle_remainders h eps hh.ne' he he₁ z live ref n hK hsmall href hin
    hfu hfv
  obtain ⟨hmc, hχc⟩ := leading_force_centering_spatial P b (u (n + 1)) (v (n + 1)) a b U V
    (P := 2 * eps ^ 2) (Db := 0) (by positivity) le_rfl hin.matterMiddle haShift
    (fun i => by simp) hUdelta hVdelta
    (fun i => by linarith only [href.matterPointwise i, sq_nonneg eps])
    (fun i => by linarith only [haPt i, sq_nonneg eps])
    (fun i => by linarith only [hUms i, sq_nonneg eps])
    (fun i => by linarith only [hUsmall i, sq_nonneg eps])
    (fun i => by linarith only [hVsmall i, sq_nonneg eps])
    (fun i => (norm_add_le _ _).trans (by linarith only [hbSmall i, hVsmall i]))
  have hJ_U : j * (2 * K / eps) ≤ 60000 * eps ^ 2 * K := by
    dsimp only [j]
    rw [show 30000 * h * K * (2 * K / eps) = 60000 * (h / eps) * K ^ 2 by ring]
    have h := div_le_one he |>.mpr hhe
    have ht := mul_le_of_le_one_left (show 0 ≤ 60000 * K ^ 2 by positivity) h
    have hKeps : K ≤ eps ^ 2 := by nlinarith only [hKs, sq_nonneg eps]
    have hs := mul_le_mul_of_nonneg_right hKeps (show 0 ≤ 60000 * K by positivity)
    nlinarith only [ht, hs]
  have hJ_P := mul_le_mul_of_nonneg_left hJ₀ (show 0 ≤ eps ^ 2 by positivity)
  have hP₁ : eps ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ he.le he₁ 2
  have hDa := mul_le_of_le_one_left (show 0 ≤ eps ^ 2 * K by positivity) hP₁
  have hsplit (x y z : ℂ) : ‖x - z‖ ≤ ‖x - y‖ + ‖z - y‖ := by
    calc
      _ = ‖(x - y) + (y - z)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖x - y‖ + ‖y - z‖ := norm_add_le _ _
      _ = _ := by rw [norm_sub_rev y z]
  have hremP : SpatialBound 2 (fun i => matterErrorInput h live ref n i / (h : ℂ) ^ 2 -
      leadingMatterForce (a i) (b i) (U i) (V i)) (100 * eps ^ 2 * B + D) := by
    refine (SpatialBound.sq_of_norm_add hm hmc (fun i => hsplit _ _ _)).mono ?_
    · dsimp only [B]
      simp only [zero_add, div_eq_mul_inv] at hJ_U ⊢
      nlinarith only [hJ_U, hJ_P, hDa, mul_nonneg (sq_nonneg eps) hK.le]
  have hremC : SpatialBound 2 (fun i => regulatorErrorInput h live ref n i / (h : ℂ) ^ 2 -
      leadingRegulatorForce (a i) (U i)) (100 * eps ^ 2 * B + D) := by
    refine (SpatialBound.sq_of_norm_add hχ hχc (fun i => hsplit _ _ _)).mono ?_
    · dsimp only [B]
      nlinarith only [hJ_P, hDa, sq_nonneg eps, mul_nonneg (sq_nonneg eps) hK.le]
  have hal := work_alignment_l2 h hh.le z mu carrier u n hbP hfP
  have hpmCap : 2 * K / eps ≤ B / eps := by
    apply div_le_div_of_nonneg_right ?_ he.le
    dsimp only [B]
    linarith only [hK.le]
  have hvmCap : 15 * K ≤ B := by dsimp only [B]; linarith only [hK.le]
  have hbP₃ : SpatialBound 3 P (eps * A) := href.matterThird.mono (le_mul_of_one_le_right he.le hA)
  have hmRate : 2000 * eps ^ 2 * K + D ≤ 1 * eps ^ 2 * B + D := by
    dsimp only [B]
    nlinarith only [mul_nonneg (sq_nonneg eps) hK.le]
  have hWP' := hWP.mono (show j + j ≤ 2 * h * B by nlinarith only [hJcap])
  have hWC' := hWC.mono (show j + j ≤ 2 * h * B by nlinarith only [hJcap])
  have hal' : SpatialBound 2 (fun i => rotatingTest z (u n) (u (n + 1)) (u (n + 2)) i -
      2 * centeredAlignedIncrement z u n i) (38 * h ^ 2 * B) :=
    hal.mono (by nlinarith only [mul_le_mul_of_nonneg_left hJcap (show 0 ≤ 38 * h by positivity)])
  have hshift : ∀ i, ‖centeredAlignedIncrement 1 (fun j i => (ref j).2 i - 19) n i‖ ≤ h * eps ^ 4
    * 0 :=
    fun i => by rw [hdB]; simp
  let ba := centeredAlignedMean 1 (fun j i => (ref j).2 i - 19) n
  have hL' : SpatialBound 2 (fun i => leadingMatterForce (a i) (ba i) (U i) (V i)) (114 * eps * B)
    := by
    dsimp only [ba]
    rw [hmeanB]
    exact hL
  have hremP' : SpatialBound 2 (fun i => matterErrorInput h live ref n i / (h : ℂ) ^ 2 -
      leadingMatterForce (a i) (ba i) (U i) (V i)) (100 * eps ^ 2 * B + D) := by
    dsimp only [ba]
    rw [hmeanB]
    exact hremP
  have hbudget := slow_step_feedback_bound h eps z live ref n (K := B) (A := A) (B := 0)
    (L := 114) (M := 100) (R := 1) (D := D) hh he he₁ hhe hgap hB hBK haPos le_rfl
    (by norm_num) zero_le_one hD₀ hWP' hWC' hal' hL'
    hremP' hremC hda hshift
    (hU₂.mono hUcap) (hV₆.mono hVcap) (hdu.mono hJcap) (hdv.mono hJcap) hbP₃
    (hin.matterMiddle.mono hpmCap) (hin.regulatorSixth.mono hvmCap) (hm.mono hmRate)
  obtain ⟨hWs, hJs, hBound⟩ := hbudget
  have hcoef : (4 * 100 + 38 * 114 + 76 * 0 + 190 * A + 38 + 1 : ℝ) = 4771 + 190 * A := by ring
  rw [hcoef] at hBound
  refine ⟨hWs, hJs, hBound, fun hold hnext => ?_⟩
  exact live_energy_step_of_spatial_work h eps hh.ne' z mu carrier p c (phaseScale w p) c ref n
    hold hnext hWP hWC hin.matterMiddle
    (bond_bound_from_energy (by positivity : 0 ≤ 5 * K) hin.matterBonds.1 hin.matterBonds.2)
    (bond_bound_from_energy (by positivity : 0 ≤ 5 * K) hin.regulatorBonds.1 hin.regulatorBonds.2)
    hWs hJs hBound

end
end C19SchrodingerPoisson
