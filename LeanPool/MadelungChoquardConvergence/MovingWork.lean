/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.LiveNeighborWindow
public import LeanPool.SchrodingerPoissonConvergence.SlowLiveWork

/-! # Compensated work with a moving regulator reference

The provider's standing work proof uses zero regulator reference increment.
Here the mean and increment of the moving comparison enter separately.
The live forces, spatial coercivity and energy identity are imported.
-/

@[expose] public section

namespace C19Madelung

open Complex Filter LeanDirac C19SchrodingerPoisson Stage1Native.SharedAction
open scoped Topology
noncomputable section

/-- Temporal data of a moving comparison alone. The matter is measured in
the carrier frame, and the regulator is measured against its native offset. -/
structure MovingTemporalBudget (h eps : ℝ) (z : ℂ) (ref : History)
    (n : ℕ) (K A B : ℝ) : Prop where
  /-- Third-norm bound for the carrier-aligned matter midpoint. -/
  matterMeanThird : SpatialBound 3 (centeredAlignedMean z (fun j => (ref j).1) n) eps
  /-- Pointwise bound for the carrier-aligned matter midpoint. -/
  matterMeanPointwise : ∀ i, ‖centeredAlignedMean z (fun j => (ref j).1) n i‖ ≤ eps ^ 2
  /-- Pointwise bound for the regulator offset midpoint. -/
  regulatorMeanPointwise : ∀ i,
    ‖centeredAlignedMean 1 (fun j i => (ref j).2 i - 19) n i‖ ≤ eps ^ 2
  /-- Square-norm error of the aligned matter midpoint against the middle layer. -/
  matterCentering : SpatialBound 2 (fun i =>
    centeredAlignedMean z (fun j => (ref j).1) n i - (ref (n + 1)).1 i) (eps ^ 2 * K)
  /-- Pointwise regulator midpoint error against the middle layer. -/
  regulatorCentering : ∀ i,
    ‖centeredAlignedMean 1 (fun j i => (ref j).2 i - 19) n i - ((ref (n + 1)).2 i - 19)‖ ≤ eps ^ 3
      * K
  /-- Third-norm bound for the aligned centered matter increment. -/
  matterChange : SpatialBound 3
    (centeredAlignedIncrement z (fun j => (ref j).1) n) (h * eps ^ 3 * A)
  /-- Pointwise bound for the centered regulator increment. -/
  regulatorChange : ∀ i,
    ‖centeredAlignedIncrement 1 (fun j i => (ref j).2 i - 19) n i‖ ≤ h * eps ^ 4 * B

private theorem middle_force_budget (h eps : ℝ) (hh : h ≠ 0) (he : 0 < eps) (he₁ : eps ≤ 1)
    (z : ℂ) (live ref : History) (n : ℕ) {K D : ℝ} (hK : 0 < K) (hS : 15 * K ≤ eps ^ 2)
    (href : SlowSpatialReference h eps ref n D) :
    let u := fun j i => (live j).1 i - (ref j).1 i
    let v := fun j i => (live j).2 i - (ref j).2 i
    let p := (ref (n + 1)).1
    let b := fun i => (ref (n + 1)).2 i - 19
    IncomingEnergyBounds h eps z u v n K →
    Tendsto (u (n + 1)) cofinite (𝓝 0) → Tendsto (v (n + 1)) cofinite (𝓝 0) →
    SpatialBound 2 (fun i => matterErrorInput h live ref n i / (h : ℂ) ^ 2-
      leadingMatterForce (p i) (b i) (u (n + 1) i) (v (n + 1) i)) (2000 * eps ^ 2 * K + D) ∧
    SpatialBound 2 (fun i => regulatorErrorInput h live ref n i / (h : ℂ) ^ 2-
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
  have hdiv (r : ℝ) : r * (eps ^ 2) ^ 2 * (2 * K / eps) = r * (2 * eps ^ 3 * K) := by
    field_simp [he.ne']
  refine ⟨hm.mono (by rw [hdiv 11]; nlinarith only [h₃, h₀]), hc.mono ?_⟩
  rw [hdiv 6]
  nlinarith only [h₃, h₀, hwell₀, hwell₁]

/-- One native slow-time energy inequality with a time-varying comparison.
The outgoing error norms used to bound work are derived from the incoming
link. No outgoing small-energy assumption is used. -/
theorem Launch.moving_relative_work (u₀ : Launch) (ref : History) (n : ℕ)
    (eps : ℝ) (z : ℂ) (mu : ℝ) (carrier : Carrier u₀.h z mu)
    (hh : 0 < u₀.h) (he : 0 < eps) (he₁ : eps ≤ 1) (hhe : u₀.h ≤ eps)
    (hgap : 4 * u₀.h ≤ |z.im|) {K D A Bχ : ℝ}
    (hK : 0 < K) (hKs : K ≤ eps ^ 2 / 2000000) (hD : D ≤ eps ^ 2 * K)
    (hA : 1 ≤ A) (hBχ : 0 ≤ Bχ) (href : SlowSpatialReference u₀.h eps ref n D)
    (htime : MovingTemporalBudget u₀.h eps z ref n K A Bχ)
    (hcNext : ∀ i, ‖(ref (n + 2)).2 i - 19‖ ≤ eps ^ 2 / 1216)
    (hPrep : Tendsto u₀.p0 cofinite (𝓝 0) ∧ Tendsto u₀.c0 cofinite (𝓝 19) ∧
      Tendsto u₀.p1 cofinite (𝓝 0) ∧ Tendsto u₀.c1 cofinite (𝓝 19))
    (hRefFar : ∀ j, Tendsto (ref j).1 cofinite (𝓝 0) ∧ Tendsto (ref j).2 cofinite (𝓝 19))
    (hin : IncomingEnergyBounds u₀.h eps z (u₀.matterError ref) (u₀.regulatorError ref) n K) :
    let E := liveRelativeEnergy u₀.h eps z u₀.layer ref
    let B := 100000 * K
    RelativeLinkSummable u₀.h z u₀.layer ref n →
    RelativeLinkSummable u₀.h z u₀.layer ref (n + 1) →
    E (n + 1) - E n ≤ (4771 + 190 * A + 76 * Bχ) * u₀.h * eps ^ 2 * B ^ 2 + 5 * u₀.h * B * D := by
  intro E B hold hnext
  let h := u₀.h
  let live := u₀.layer
  let u := u₀.matterError ref
  let v := u₀.regulatorError ref
  let a := centeredAlignedMean z (fun j => (ref j).1) n
  let ba := centeredAlignedMean 1 (fun j i => (ref j).2 i - 19) n
  let b := fun i => (ref (n + 1)).2 i - 19
  let U := centeredAlignedMean z u n
  let V := centeredAlignedMean 1 v n
  let P := (ref (n + 1)).1
  let j := 30000 * h * K
  change 0 < h at hh
  change h ≤ eps at hhe
  have hB : 0 < B := by dsimp only [B]; positivity
  have hBK : B ≤ eps ^ 2 := by dsimp only [B]; nlinarith only [hKs, sq_nonneg eps]
  have hh₁ := hhe.trans he₁
  have hsmall : 15 * K ≤ eps ^ 2 := by nlinarith only [hKs, sq_nonneg eps]
  have hfar (m : ℕ) : Tendsto (live m).1 cofinite (𝓝 0) ∧
      Tendsto (live m).2 cofinite (𝓝 19) :=
    live_quiet_far_field h u₀.p0 u₀.c0 u₀.p1 u₀.c1 hPrep.1 hPrep.2.1 hPrep.2.2.1 hPrep.2.2.2 m
  have hfu : Tendsto (u (n + 1)) cofinite (𝓝 0) := by
    change Tendsto (fun i => (live (n + 1)).1 i - (ref (n + 1)).1 i) cofinite (𝓝 0)
    simpa only [sub_self] using (hfar (n + 1)).1.sub (hRefFar (n + 1)).1
  have hfv : Tendsto (v (n + 1)) cofinite (𝓝 0) := by
    change Tendsto (fun i => (live (n + 1)).2 i - (ref (n + 1)).2 i) cofinite (𝓝 0)
    simpa only [sub_self] using (hfar (n + 1)).2.sub (hRefFar (n + 1)).2
  obtain ⟨hn, _, _, _⟩ := u₀.outgoing_neighbor_budget ref n carrier hh hh₁ he he₁ hK hKs
    hD href hcNext hPrep hRefFar hin
  have haPos : 0 < A := zero_lt_one.trans_le hA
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
    i).trans
    hsmall
  have hbSmall (i : CubicSite) : ‖ba i‖ ≤ eps ^ 2 := htime.regulatorMeanPointwise i
  have hD₀ := href.matterDefect.1
  have hL := leading_matter_spatial a ba U V (P := 2 * eps ^ 2) (A := eps) (U := B / eps) (K := B)
    (by positivity) he hB (fun i => (norm_add_le _ _).trans (by
      linarith only [hbSmall i, hVsmall i]))
    htime.matterMeanThird (hU₂.mono hUcap) (hV₆.mono hVcap)
  rw [show 38 * (2 * eps ^ 2 * (B / eps) + eps * B) = 114 * eps * B by
    field_simp [he.ne']
    ring] at hL
  obtain ⟨hm, hχ⟩ := middle_force_budget h eps hh.ne' he he₁ z live ref n hK hsmall href hin hfu hfv
  obtain ⟨hmc, hχc⟩ := leading_force_centering_spatial P b (u (n + 1)) (v (n + 1)) a ba U V
    (P := 2 * eps ^ 2) (Db := eps ^ 3 * K) (by positivity) (by positivity) hin.matterMiddle
      htime.matterCentering
    htime.regulatorCentering hUdelta hVdelta
    (fun i => by linarith only [href.matterPointwise i, sq_nonneg eps])
    (fun i => by linarith only [htime.matterMeanPointwise i, sq_nonneg eps])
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
  have hCenteringχ : eps ^ 3 * K * (2 * K / eps) = 2 * eps ^ 2 * K ^ 2 := by field_simp [he.ne']
  have hJ_P := mul_le_mul_of_nonneg_left hJ₀ (show 0 ≤ eps ^ 2 by positivity)
  have hP₁ : eps ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ he.le he₁ 2
  have hK₁ : K ≤ 1 := by linarith only [hKs, hP₁]
  have hχshift : 2 * eps ^ 2 * K ^ 2 ≤ 2 * eps ^ 2 * K := by
    calc
      _ = (2 * eps ^ 2 * K) * K := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hK₁
  have hDa := mul_le_of_le_one_left (show 0 ≤ eps ^ 2 * K by positivity) hP₁
  have hsplit (x y z : ℂ) : ‖x - z‖ ≤ ‖x - y‖ + ‖z - y‖ := by
    calc
      _ = ‖(x - y) + (y - z)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖x - y‖ + ‖y - z‖ := norm_add_le _ _
      _ = _ := by rw [norm_sub_rev y z]
  have hremP : SpatialBound 2 (fun i => matterErrorInput h live ref n i / (h : ℂ) ^ 2-
      leadingMatterForce (a i) (ba i) (U i) (V i)) (100 * eps ^ 2 * B + D) := by
    refine (SpatialBound.sq_of_norm_add hm hmc (fun i => hsplit _ _ _)).mono ?_
    · dsimp only [B]
      rw [add_mul, hCenteringχ]
      nlinarith only [hJ_U, hJ_P, hDa, hχshift, mul_nonneg (sq_nonneg eps) hK.le]
  have hremC : SpatialBound 2 (fun i => regulatorErrorInput h live ref n i / (h : ℂ) ^ 2-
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
  have hal' : SpatialBound 2 (fun i => rotatingTest z (u n) (u (n + 1)) (u (n + 2)) i-
      2 * centeredAlignedIncrement z u n i) (38 * h ^ 2 * B) :=
    hal.mono (by nlinarith only [mul_le_mul_of_nonneg_left hJcap (show 0 ≤ 38 * h by positivity)])
  have hbudget := slow_step_feedback_bound h eps z live ref n (K := B) (A := A) (B := Bχ)
    (L := 114) (M := 100) (R := 1) (D := D) hh he he₁ hhe hgap hB hBK haPos hBχ
    (by norm_num) zero_le_one hD₀ hWP' hWC' hal' hL
    hremP hremC htime.matterChange htime.regulatorChange
    (hU₂.mono hUcap) (hV₆.mono hVcap) (hdu.mono hJcap) (hdv.mono hJcap) hbP₃
    (hin.matterMiddle.mono hpmCap) (hin.regulatorSixth.mono hvmCap) (hm.mono hmRate)
  obtain ⟨hWs, hJs, hBound⟩ := hbudget
  have hcoef : (4 * 100 + 38 * 114 + 76 * Bχ + 190 * A + 38 + 1 : ℝ) = 4771 + 190 * A + 76 * Bχ :=
    by ring
  rw [hcoef] at hBound
  exact live_energy_step_of_spatial_work h eps hh.ne' z mu carrier u₀.p0 u₀.c0 u₀.p1 u₀.c1 ref n
    hold hnext hWP hWC hin.matterMiddle
    (bond_bound_from_energy (by positivity : 0 ≤ 5 * K) hin.matterBonds.1 hin.matterBonds.2)
    (bond_bound_from_energy (by positivity : 0 ≤ 5 * K) hin.regulatorBonds.1 hin.regulatorBonds.2)
    hWs hJs hBound

end
end C19Madelung
