/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.ProjectedCropBudget
public import LeanPool.C182DirectionalRank.U22P.NormalExponentialRate

/-! Full floor-dependent relative spectral cropping exponent. A positive
gap to zero gives a uniform exponential estimate on the spatial crop loss
relative to the actual window norm. -/

@[expose] public section
noncomputable section
namespace U22P
open Real U22V.Laguerre Filter
open scoped Topology
/-- Limiting exponential rate of the crop-loss bound relative to the target-window energy. -/
def cropExp (b η r H δ ρ : ℝ) :=
  2*δ*Real.log 2 + 2*ρ*Real.log r⁻¹ + 6*b*η +
    2*stripCost b r H-2*H^2+b^2+(η+16*δ/b)^2

/-- Constant prefactor in the relative crop-loss bound. -/
def cropConst (b H r : ℝ) := 16*b/(3*H)*(1-r)⁻¹^2

theorem log_cropRelative (n N : ℕ) {R b η r H : ℝ} (hb : 0 < b) (hr : 0 < r) (h1 : r < 1) (hH : 0
    < H) :
    Real.log (cropRelative n N R b η r H) = Real.log (cropConst b H r) +
      Real.log ((N:ℝ)+1) + 2*Real.log ((n:ℝ)+1) + 2*n*Real.log 2 + 2*N*Real.log r⁻¹ +
      2* |2*b*R*η| + R*cropGrowth R b η r H n := by
  have pos : 0<cropConst b H r := by unfold cropConst; positivity
  have fact : cropRelative n N R b η r H = cropConst b H r*((N:ℝ)+1)*((n:ℝ)+1)^2*
      ((2:ℝ)^n)^2*(r⁻¹^N)^2*Real.exp (2* |2*b*R*η|)*Real.exp (R*cropGrowth R b η r H n) := by
    unfold cropRelative cropConst coeffUpper
    rw [show Real.exp (2* |2*b*R*η|)=(Real.exp |2*b*R*η|)^2 by rw [two_mul,Real.exp_add,sq]]
    ring
  rw [fact]; repeat rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow,Real.log_exp,Nat.cast_ofNat]
  ring

private theorem floor_log_vanish {d : ℝ} (hd : 0 < d) :
    Tendsto (fun R : ℝ => Real.log ((⌊d*R⌋₊:ℝ)+1)/R) atTop (𝓝 0) := by
  have h := tendsto_nat_floor_mul_div_atTop hd.le
  have z : Tendsto (fun R : ℝ => 1/R) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have hr : Tendsto (fun R : ℝ => ((⌊d*R⌋₊:ℝ)+1)/R) atTop (𝓝 d) := by
    simpa only [add_div, add_zero] using h.add z
  have t := ((Real.continuousAt_log hd.ne').tendsto.comp hr).div_atTop (tendsto_id : Tendsto (fun
      x : ℝ => x) atTop atTop)
  have res := t.add Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  rw [zero_add] at res
  refine res.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  dsimp; rw [Real.log_div (by positivity) hR.ne']; ring

theorem cropRateLimit {b η r H δ ρ : ℝ} (hb : 0 < b) (hη : 0 ≤ η) (hr : 0 < r) (h1 : r < 1) (hH :
    0 < H)
    (hδ : 0 < δ) (hρ : 0 < ρ) :
    Tendsto (fun R : ℝ => Real.log (cropRelative ⌊δ*R⌋₊ ⌊ρ*R⌋₊ R b η r H)/R) atTop
      (𝓝 (cropExp b η r H δ ρ)) := by
  let n := fun R : ℝ => (⌊δ*R⌋₊:ℝ)
  let N := fun R : ℝ => (⌊ρ*R⌋₊:ℝ)
  have c0 (x : ℝ) : Tendsto (fun R : ℝ => x/R) atTop (𝓝
      0) := tendsto_const_nhds.div_atTop tendsto_id
  have d := tendsto_nat_floor_mul_div_atTop hδ.le
  have v := tendsto_nat_floor_mul_div_atTop hρ.le
  have dx : Tendsto (fun R => (n R+1)/R) atTop (𝓝 δ) := by
    simpa only [n,add_div,add_zero] using d.add (c0 1)
  have h := (((((((c0 (Real.log (cropConst b H r))).add (floor_log_vanish hρ)).add
    ((floor_log_vanish hδ).const_mul 2)).add ((d.const_mul 2).mul_const (Real.log 2))).add
    ((v.const_mul 2).mul_const (Real.log r⁻¹))).add_const (6*b*η)).add_const
    (2*stripCost b r H-2*H^2+b^2)).add (((dx.const_mul 16).div_const b |>.const_add η).pow 2)
  have hlim : 0+0+2*0+2*δ*Real.log 2+2*ρ*Real.log r⁻¹+6*b*η+(2*stripCost b r
      H-2*H^2+b^2)+(η+16*δ/b)^2 =
      cropExp b η r H δ ρ := by unfold cropExp; ring
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  dsimp [n]
  rw [log_cropRelative _ _ hb hr h1 hH,abs_of_nonneg (by positivity)]
  unfold cropGrowth window
  field_simp; ring

theorem exp_crop_relative {b η r H δ ρ : ℝ} (hb : 0 < b) (hη : 0 ≤ η) (hr : 0 < r) (h1 : r <
    1) (hH : 0 < H)
    (hδ : 0 < δ) (hρ : 0 < ρ) (hneg : cropExp b η r H δ ρ < 0) :
    ∃ γ : ℝ, 0<γ ∧ ∀ᶠ R : ℝ in atTop,
      cropRelative ⌊δ*R⌋₊ ⌊ρ*R⌋₊ R b η r H ≤ (Real.exp (-γ*R))^2 := by
  let γ := -cropExp b η r H δ ρ/4
  have lt : cropExp b η r H δ ρ < -2*γ := by dsimp [γ]; linarith
  refine ⟨γ,by dsimp [γ]; linarith,?_⟩
  filter_upwards [(cropRateLimit hb hη hr h1 hH hδ hρ).eventually (gt_mem_nhds lt),
      eventually_gt_atTop (0:ℝ)] with R hR hRpos
  have h := Real.exp_le_exp.mpr ((div_lt_iff₀ hRpos).mp hR).le
  have pos : 0<cropRelative ⌊δ*R⌋₊ ⌊ρ*R⌋₊ R b η r H := by unfold cropRelative coeffUpper; positivity
  rw [Real.exp_log pos] at h
  apply h.trans_eq; rw [sq,←Real.exp_add]; congr 1; ring

end U22P
