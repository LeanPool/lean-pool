/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.ExteriorExponents
public import LeanPool.C182DirectionalRank.U22P.ExponentialNormalMatch

/-! Simultaneous four-way normal estimates for the target, uncut packet,
and exact inverse crop: the full-mass budget need only be small *after*
multiplying by the exponentially small transverse leakage. -/

@[expose] public section
noncomputable section
namespace U22P
open Real Filter U22V.Laguerre MeasureTheory Set
open scoped Topology
private theorem log_gain {a τ : ℝ} {A : ℝ → ℝ} (p : ∀ᶠ R : ℝ in atTop, 0 < A R)
    (h : Tendsto (fun R => Real.log (A R) / R) atTop (𝓝 a)) (gap : a < τ) :
    ∃ k : ℝ, 0<k ∧ ∀ᶠ R : ℝ in atTop, Real.exp (-τ*R)*A R ≤ Real.exp (-k*R) := by
  let k := (τ-a)/2
  have hk : 0<k := by dsimp [k]; linarith
  refine ⟨k,hk,?_⟩
  have lt : a<τ-k := by dsimp [k]; linarith
  filter_upwards [p,h.eventually (gt_mem_nhds lt),eventually_gt_atTop (0:ℝ)] with R hA hsmall hR
  rw [←Real.exp_log hA,←Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [(div_lt_iff₀ hR).mp hsmall])

theorem four_normal_rates {K b η r H S δ ρ σ τ : ℝ} (hK : 1 + |σ| ≤ K) (hb : 0 < b) (hη : 0 ≤ η)
    (hr : 0 < r) (h1 : r < 1) (hH : 0 < H) (hS : b < S) (hδ : 0 < δ) (hρ : 0 < ρ)
    (gnorm : normalExponent K b δ ρ η < 0) (gcrop : cropExp b η r H δ ρ < 0)
    (gdeep : deepExp b η r S δ ρ < 0) (gfull : fullExp b η r δ ρ < τ) :
    ∃ κ : ℝ, 0<κ ∧ ∀ᶠ R : ℝ in atTop,
      let n := ⌊δ*R⌋₊
      let N := ⌊ρ*R⌋₊
      let k := 2*b*R
      let e := Real.exp (-κ*R)
      cropRelative n N R b η r H ≤ e ∧ deepRelative n N R b η r S ≤ e ∧
      Real.exp (-τ*R)*fullRelative n N R b η r ≤ e ∧
      ∀ c : Fin (n+1) → ℂ,
        (∫ x in Ioi (0:ℝ), Real.exp (-R*(x+b)^2)*‖lagResidual c σ (k*η) N
            (k*x)‖^2) ≤ e*windowEnergy c R b η := by
  obtain ⟨γ,hγ,hm⟩ := exponentialNormalMatch hK hb hδ hρ hη gnorm
  obtain ⟨c,hc,cs⟩ := log_gain (τ:=0) (A:=fun R => cropRelative ⌊δ*R⌋₊ ⌊ρ*R⌋₊ R b η r H)
    (.of_forall (fun _ => by unfold cropRelative coeffUpper; positivity)) (cropRateLimit hb hη hr
        h1 hH hδ hρ) gcrop
  obtain ⟨d,hd,ds⟩ := log_gain (τ:=0) (A:=fun R => deepRelative ⌊δ*R⌋₊ ⌊ρ*R⌋₊ R b η r S)
    (.of_forall (fun _ => by unfold deepRelative coeffUpper; positivity)) (deepRateLimit hb hη hr
        h1 hS hδ hρ) gdeep
  obtain ⟨f,hf,fs⟩ := log_gain (τ:=τ) (A:=fun R => fullRelative ⌊δ*R⌋₊ ⌊ρ*R⌋₊ R b η r)
    (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      unfold fullRelative coeffUpper
      positivity)
    (fullRateLimit hb hη hr h1 hδ hρ) gfull
  let κ := min (min c d) (min f (2*γ))
  refine ⟨κ,lt_min (lt_min hc hd) (lt_min hf (by positivity)),?_⟩
  filter_upwards [cs,ds,fs,hm,eventually_gt_atTop (0:ℝ)] with R v1 v2 v3 v4 hR
  simp only [neg_zero,zero_mul,Real.exp_zero,one_mul] at v1 v2
  have ub (v : ℝ) (hv : κ≤v) : Real.exp (-v*R) ≤ Real.exp (-κ*R) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hv) hR.le)
  refine ⟨v1.trans (ub c ((min_le_left ..).trans (min_le_left ..))),
      v2.trans (ub d ((min_le_left ..).trans (min_le_right ..))),
    v3.trans (ub f ((min_le_right ..).trans (min_le_left ..))),?_⟩
  intro v
  have q := v4 v
  have ex : (Real.exp (-γ*R))^2=Real.exp (-(2*γ)*R) := by rw [sq,←Real.exp_add]; congr 1; ring
  rw [ex] at q
  exact q.trans (mul_le_mul_of_nonneg_right (ub (2*γ) ((min_le_right ..).trans (min_le_right ..)))
    (show 0≤windowEnergy v R b η from integral_nonneg fun _ => by positivity))

end U22P
