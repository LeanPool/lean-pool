/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.GaussianStrip
public import LeanPool.C182DirectionalRank.U22P.HorizontalContour
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Fourier offsets outside the allowed normal band: the raw full-line
transform of the actual analytic packet obeys a signed contour estimate.
Integrating both tails gives explicit discarded spectral mass. No hypothesis
on the Fourier transform, its decay, or the contour equality is supplied. -/

@[expose] public section
noncomputable section
namespace U22P
open Complex MeasureTheory Set Filter
open scoped Topology
/-- Frequency-independent prefactor in the Gaussian packet Fourier decay bound. -/
def cropPref {N : ℕ} (q : Fin (N + 1) → ℂ) (R b r H : ℝ) :=
  coeffAmp q r * Real.exp (R*stripCost b r H) * Real.sqrt (Real.pi/(R/4))

private theorem horiz_decay {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x : ℝ => Real.exp (-a*(x+b)^2)) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => Real.exp (-a*(x+b)^2)) atBot (𝓝 0) := by
  have g := Real.tendsto_exp_atBot.comp (tendsto_neg_const_mul_pow_atTop (two_ne_zero)
      (neg_lt_zero.mpr ha))
  have h : Tendsto (fun x : ℝ => x+b) atTop atTop := tendsto_id.atTop_add tendsto_const_nhds
  have h' : Tendsto (fun x : ℝ => -(x+b)) atBot atTop :=
    tendsto_neg_atBot_atTop.comp (tendsto_id.atBot_add tendsto_const_nhds)
  exact ⟨g.comp h,by simpa only [Function.comp_def,neg_sq] using g.comp h'⟩

theorem gaussian_fourier_decay {N : ℕ} (q : Fin (N + 1) → ℂ) {R b r H : ℝ}
    (hR : 0 < R) (hb : 0 ≤ b) (hr : 0 < r) (h1 : r < 1) (hH : 0 ≤ H) (k : ℝ) :
    ‖rawFourier (gaussPacket q R b) k‖ ≤ cropPref q R b r H * Real.exp (-H* |k|) := by
  let A := coeffAmp q r * Real.exp (R*stripCost b r H)
  let D := fun x : ℝ => A * Real.exp (-(R/4)*(x+b)^2)
  let h := if 0≤k then -H else H
  have habs : |h|=H := by unfold h; split_ifs <;> simp [abs_of_nonneg hH]
  have e : k*h= -H* |k| := by
    unfold h; split_ifs with hh
    · rw [abs_of_nonneg hh]; ring
    · rw [abs_of_neg (lt_of_not_ge hh)]; ring
  have hi : Integrable D := ((integrable_exp_neg_mul_sq (show 0<R/4 by positivity)).comp_add_right
      b).const_mul A
  obtain ⟨gt,gm⟩ := horiz_decay (show 0<R/4 by positivity) b
  have v := rawFourier_bound (gaussPacket q R b) (gaussPacket_diff q R b) h k D hi
    (by simpa [D] using gt.const_mul A) (by simpa [D] using gm.const_mul A)
    (fun x y hy => gaussian_strip_bound q hR hb hr h1 x y (habs ▸ hy))
  change _ ≤ Real.exp (k*h)*(∫ x : ℝ, A*Real.exp (-(R/4)*(x+b)^2)) at v
  rw [integral_const_mul,integral_add_right_eq_self (fun x : ℝ => Real.exp (-(R/4)*x^2)),
      integral_gaussian,e] at v
  simpa [cropPref,A,mul_comm] using v

theorem rawFourier_measurable (g : ℂ → ℂ) (hg : Continuous g) : Measurable (rawFourier g) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  change Measurable (fun p : ℝ × ℝ => Complex.exp (-I*p.1*p.2) * g p.2)
  fun_prop

theorem outsideNormalBand {N : ℕ} (q : Fin (N + 1) → ℂ) {R b r H : ℝ}
    (hR : 0 < R) (hb : 0 ≤ b) (hr : 0 < r) (h1 : r < 1) (hH : 0 < H) (L : ℝ) (hL : 0 ≤ L) :
    let f := rawFourier (gaussPacket q R b)
    (∫ k in Iic (-L), ‖f k‖^2) + (∫ k in Ioi L, ‖f k‖^2) ≤
      (cropPref q R b r H)^2 * Real.exp (-2*H*L) / H := by
  dsimp only
  let A := cropPref q R b r H
  let f := rawFourier (gaussPacket q R b)
  have ht (k : ℝ) : ‖f k‖^2 ≤ A^2 * Real.exp (-2*H* |k|) := by
    have p := gaussian_fourier_decay q hR hb hr h1 hH.le k
    have sq' := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans p)).mpr p
    have e : (Real.exp (-H* |k|))^2=Real.exp (-2*H* |k|) := by rw [sq,←Real.exp_add]; congr 1; ring
    simpa only [mul_pow,e] using sq'
  have left : (∫ k in Iic (-L), ‖f k‖^2) ≤ ∫ k in Iic (-L), A^2*Real.exp ((2*H)*k) := by
    apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((integrableOn_exp_mul_Iic
        (by positivity) (-L)).const_mul _)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Iic (a:=-L))] with k hk
    have hx : k≤0 := hk.trans (neg_nonpos.mpr hL)
    simpa [abs_of_nonpos hx] using ht k
  have right : (∫ k in Ioi L, ‖f k‖^2) ≤ ∫ k in Ioi L, A^2*Real.exp ((-2*H)*k) := by
    apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((integrableOn_exp_mul_Ioi
        (by linarith) L).const_mul _)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=L))] with k hk
    simpa [abs_of_nonneg (hL.trans (le_of_lt hk))] using ht k
  have bound := add_le_add left right
  rw [integral_const_mul,integral_const_mul,integral_exp_mul_Iic (by positivity),
      integral_exp_mul_Ioi (by linarith)] at bound
  apply bound.trans_eq
  rw [show 2*H * -L= -2*H*L by ring]
  dsimp [A]
  field_simp
  ring

end U22P
