/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.FastPairC6Analytic

public import Mathlib.Analysis.Complex.Exponential

public import Mathlib.Analysis.Real.Sqrt

/-! # Literal C.3 moving harmonics: drift and balanced diffusion scalings -/

@[expose] public section

noncomputable section
open Matrix Finset Set Filter
open scoped Matrix.Norms.Operator Topology BigOperators

namespace C153.MovingC3
open C153.FastPairC6 C153.BoundedLostMass C153.ThreeStateC1

/-- The positive harmonic weight minus the negative harmonic weight. -/
def imbalance (m : PhysicalThree) : ℝ := νplus m-νminus m

/-- The moving Fourier point at the chosen scale and displacement parameter. -/
def movingPoint (s : ℝ) (y : ℂ) : ℂ :=
  -Complex.exp ((s : ℂ)*(Complex.I*y)/2)

/-- The reciprocal of the absolute harmonic imbalance. -/
def driftScale (m : PhysicalThree) : ℝ := |imbalance m|⁻¹

/-- Twice the reciprocal square root of harmonic mass. -/
def diffusionScale (m : PhysicalThree) : ℝ := 2/Real.sqrt (harmonicMass m)

theorem νplus_nonneg (m : PhysicalThree) : 0 ≤ νplus m :=
  div_nonneg (mul_nonneg (m.rates_nonneg _ _ _) (m.rates_nonneg _ _ _)) (offExit_nonneg m 0)

theorem νminus_nonneg (m : PhysicalThree) : 0 ≤ νminus m :=
  div_nonneg (mul_nonneg (m.rates_nonneg _ _ _) (m.rates_nonneg _ _ _)) (offExit_nonneg m 0)

theorem harmonicMass_nonneg (m : PhysicalThree) : 0 ≤ harmonicMass m :=
  add_nonneg (νplus_nonneg m) (νminus_nonneg m)

theorem movingPoint_zero (s : ℝ) : movingPoint s 0 = -1 := by
  simp [movingPoint]

theorem movingPoint_norm_real (s y : ℝ) : ‖movingPoint s (y : ℂ)‖ = 1 := by
  simp [movingPoint, Complex.norm_exp, Complex.div_ofNat_re, Complex.mul_re, Complex.mul_im]

theorem movingPoint_tendsto (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 0)) (y : ℂ) :
    Tendsto (fun k => movingPoint (s k) y) atTop (𝓝 (-1)) := by
  have hr := (Complex.continuous_ofReal.tendsto 0).comp hs
  have h : Tendsto (fun k => (s k : ℂ)*(Complex.I*y)/2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul, div_eq_mul_inv] using
      (hr.mul (tendsto_const_nhds (x := Complex.I*y))).mul
        (tendsto_const_nhds (x := ((2:ℂ)⁻¹)))
  simpa only [Function.comp_def, Complex.exp_zero, movingPoint] using
    ((Complex.continuous_exp.tendsto (0:ℂ)).comp h).neg

theorem movingPoint_drift_formula (m : PhysicalThree) (y : ℂ) :
    movingPoint (driftScale m) y = -Complex.exp (Complex.I*y/(2*(|imbalance m| : ℝ))) := by
  have he : (driftScale m : ℂ) = ((|imbalance m| : ℝ) : ℂ)⁻¹ := by
    rw [driftScale, Complex.ofReal_inv]
  rw [movingPoint, he]
  apply congrArg (fun q : ℂ => -Complex.exp q)
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

theorem movingPoint_diffusion_formula (m : PhysicalThree) (y : ℂ) :
    movingPoint (diffusionScale m) y =
      -Complex.exp (Complex.I*y/(Real.sqrt (harmonicMass m) : ℝ)) := by
  unfold movingPoint diffusionScale
  push_cast
  congr 1
  ring_nf

private theorem movingPoint_sq (s : ℝ) (y : ℂ) :
    (movingPoint s y)^2 = Complex.exp ((s : ℂ)*(Complex.I*y)) := by
  rw [movingPoint, neg_sq, pow_two, ← Complex.exp_add]
  congr 1
  ring

theorem moving_harmonics_exact (m : PhysicalThree) (s : ℝ) (y : ℂ) :
    highModes m (movingPoint s y) =
      (νplus m : ℂ)*(Complex.exp ((s:ℂ)*(Complex.I*y))-1) +
      (νminus m : ℂ)*(Complex.exp (-((s:ℂ)*(Complex.I*y)))-1) := by
  rw [highModes, inv_pow, movingPoint_sq, Complex.exp_neg]

private theorem exp_remainder₂_bound (x : ℂ) :
    ‖Complex.exp x-1-x-x^2/2‖ ≤ ‖x‖^3 * Real.exp ‖x‖ := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp x 3
  have hsum : (∑ m ∈ Finset.range 3, x^m / (m.factorial : ℂ)) = 1+x+x^2/2 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h
  have he : Complex.exp x-(1+x+x^2/2) = Complex.exp x-1-x-x^2/2 := by ring
  rwa [he] at h

theorem harmonic_taylor_bound (m : PhysicalThree) (s : ℝ) (y : ℂ) :
    ‖highModes m (movingPoint s y) -
        (imbalance m : ℂ)*((s:ℂ)*(Complex.I*y)) -
        (harmonicMass m : ℂ)*((s:ℂ)*(Complex.I*y))^2/2‖ ≤
      harmonicMass m * (‖(s:ℂ)*(Complex.I*y)‖^3 * Real.exp ‖(s:ℂ)*(Complex.I*y)‖) := by
  let x : ℂ := (s:ℂ)*(Complex.I*y)
  rw [moving_harmonics_exact]
  change ‖(νplus m:ℂ)*(Complex.exp x-1)+(νminus m:ℂ)*(Complex.exp (-x)-1) -
      (imbalance m:ℂ)*x-(harmonicMass m:ℂ)*x^2/2‖ ≤ _
  have he :
      (νplus m:ℂ)*(Complex.exp x-1)+(νminus m:ℂ)*(Complex.exp (-x)-1) -
        (imbalance m:ℂ)*x-(harmonicMass m:ℂ)*x^2/2 =
      (νplus m:ℂ)*(Complex.exp x-1-x-x^2/2) +
        (νminus m:ℂ)*(Complex.exp (-x)-1-(-x)-(-x)^2/2) := by
    unfold imbalance harmonicMass
    push_cast
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg
      (νplus_nonneg m), abs_of_nonneg (νminus_nonneg m)]
  have hneg := exp_remainder₂_bound (-x)
  rw [norm_neg] at hneg
  calc
    _ ≤ νplus m*(‖x‖^3*Real.exp ‖x‖)+νminus m*(‖x‖^3*Real.exp ‖x‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (exp_remainder₂_bound x) (νplus_nonneg m))
        (mul_le_mul_of_nonneg_left hneg (νminus_nonneg m))
    _ = _ := by unfold harmonicMass; ring

/-- One quadratic-rescaling lemma for the actual C.6 even-harmonic terms;
s, v*s, and h*s² retain their distinct scales. -/
theorem moving_harmonics_limit_of_scales (m : ℕ → PhysicalThree) (s : ℕ → ℝ)
    (b e : ℝ) (hs : Tendsto s atTop (𝓝 0))
    (hpos : ∀ᶠ k in atTop, 0 ≤ s k)
    (hv : Tendsto (fun k => imbalance (m k) * s k) atTop (𝓝 b))
    (hh : Tendsto (fun k => harmonicMass (m k) * (s k) ^ 2) atTop (𝓝 e)) (y : ℂ) :
    Tendsto (fun k => highModes (m k) (movingPoint (s k) y)) atTop
      (𝓝 ((b:ℂ)*(Complex.I*y)+(e:ℂ)*(Complex.I*y)^2/2)) := by
  let x := Complex.I*y
  let L := fun k => (imbalance (m k) : ℂ)*((s k : ℂ)*x)
  let Q := fun k => (harmonicMass (m k):ℂ)*((s k:ℂ)*x)^2/2
  have hL : Tendsto L atTop (𝓝 ((b:ℂ)*x)) := by
    have hc : Tendsto (fun k => ((imbalance (m k)*s k : ℝ) : ℂ)) atTop (𝓝 (b:ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hv
    simpa only [L, Complex.ofReal_mul, mul_assoc] using hc.mul (tendsto_const_nhds (x := x))
  have hQ : Tendsto Q atTop (𝓝 ((e:ℂ)*x^2/2)) := by
    have hc : Tendsto (fun k => ((harmonicMass (m k)*(s k)^2 : ℝ) : ℂ)) atTop (𝓝 (e:ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hh
    have ht := (hc.mul (tendsto_const_nhds (x := x^2))).mul
      (tendsto_const_nhds (x := ((2:ℂ)⁻¹)))
    simpa only [Q, Complex.ofReal_mul, Complex.ofReal_pow, mul_pow,
      mul_assoc, div_eq_mul_inv] using ht
  let R := fun k => highModes (m k) (movingPoint (s k) y) - L k-Q k
  have hR : Tendsto R atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsx : Tendsto (fun k => s k*‖x‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using hs.mul (tendsto_const_nhds (x := ‖x‖))
    have he0 : Tendsto (fun k => Real.exp (s k*‖x‖)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hsx
    have hboundlim : Tendsto (fun k => (harmonicMass (m k)*(s k)^2)*s k*
        (‖x‖^3*Real.exp (s k*‖x‖))) atTop (𝓝 0) := by
      simpa only [mul_one, mul_zero, zero_mul] using
        (hh.mul hs).mul ((tendsto_const_nhds (x := ‖x‖^3)).mul he0)
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hboundlim
    filter_upwards [hpos] with k hk
    have he := harmonic_taylor_bound (m k) (s k) y
    change ‖R k‖ ≤ _
    refine he.trans_eq ?_
    change harmonicMass (m k)*(‖(s k:ℂ)*x‖^3*Real.exp ‖(s k:ℂ)*x‖) = _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk, mul_pow]
    ring
  have ht := (hR.add hL).add hQ
  simp only [zero_add] at ht
  apply ht.congr
  intro k
  unfold R
  ring

private theorem sqrt_divergent {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) :
    Tendsto (fun k => Real.sqrt (h k)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [tendsto_atTop.1 hh (b^2)] with k hk
  exact Real.le_sqrt_of_sq_le hk

theorem drift_scale_limits (m : ℕ → PhysicalThree) (ε : ℝ)
    (hh : Tendsto (fun k => harmonicMass (m k)) atTop atTop)
    (hd : Tendsto (fun k => |imbalance (m k)| / Real.sqrt (harmonicMass (m k))) atTop atTop)
    (hsign : ∀ᶠ k in atTop, imbalance (m k) = ε * |imbalance (m k)|) :
    Tendsto (fun k => driftScale (m k)) atTop (𝓝 0) ∧
    Tendsto (fun k => imbalance (m k)*driftScale (m k)) atTop (𝓝 ε) ∧
    Tendsto (fun k => harmonicMass (m k)*(driftScale (m k))^2) atTop (𝓝 0) := by
  have hsqrt := sqrt_divergent hh
  have hAbs : Tendsto (fun k => |imbalance (m k)|) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_atTop.1 hsqrt 1, tendsto_atTop.1 hd (max 0 b)] with k hk hv
    have hp : 0 < Real.sqrt (harmonicMass (m k)) := (by norm_num : (0:ℝ) < 1).trans_le hk
    exact (le_max_right _ _).trans ((le_mul_of_one_le_right (le_max_left 0 b) hk).trans
      ((le_div_iff₀ hp).1 hv))
  have hs : Tendsto (fun k => driftScale (m k)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hAbs
  have hv : Tendsto (fun k => imbalance (m k)*driftScale (m k)) atTop (𝓝 ε) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hsign,tendsto_atTop.1 hAbs 1] with k hs hk
    have hp : |imbalance (m k)| ≠ 0 := ((by norm_num : (0:ℝ) < 1).trans_le hk).ne'
    rw [driftScale]
    nth_rw 1 [hs]
    rw [mul_assoc,mul_inv_cancel₀ hp,mul_one]
  have hq := (tendsto_inv_atTop_zero.comp hd).pow 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at hq
  have ht : Tendsto (fun k => harmonicMass (m k)*(driftScale (m k))^2) atTop (𝓝 0) := by
    apply hq.congr
    intro k
    change (|imbalance (m k)|/Real.sqrt (harmonicMass (m k)))⁻¹^2 = _
    rw [inv_div, div_eq_mul_inv, mul_pow, Real.sq_sqrt (harmonicMass_nonneg (m k))]
    rfl
  exact ⟨hs,hv,ht⟩

theorem diffusion_scale_limits (m : ℕ → PhysicalThree) (b : ℝ)
    (hh : Tendsto (fun k => harmonicMass (m k)) atTop atTop)
    (hb : Tendsto (fun k => imbalance (m k) / Real.sqrt (harmonicMass (m k))) atTop (𝓝 b)) :
    Tendsto (fun k => diffusionScale (m k)) atTop (𝓝 0) ∧
    Tendsto (fun k => imbalance (m k)*diffusionScale (m k)) atTop (𝓝 (2*b)) ∧
    Tendsto (fun k => harmonicMass (m k)*(diffusionScale (m k))^2) atTop (𝓝 4) := by
  have hsqrt := sqrt_divergent hh
  have hs : Tendsto (fun k => diffusionScale (m k)) atTop (𝓝 0) := by
    simpa only [diffusionScale, div_eq_mul_inv, Function.comp_def, mul_zero] using
      (tendsto_const_nhds (x := (2:ℝ))).mul (tendsto_inv_atTop_zero.comp hsqrt)
  have hv : Tendsto (fun k => imbalance (m k)*diffusionScale (m k)) atTop (𝓝 (2*b)) := by
    apply ((tendsto_const_nhds (x := (2:ℝ))).mul hb).congr
    intro k
    unfold diffusionScale
    ring
  have hvar : Tendsto (fun k => harmonicMass (m k)*(diffusionScale (m k))^2) atTop (𝓝 4) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_atTop.1 hh 1] with k hk
    have hp : 0 < harmonicMass (m k) := (by norm_num : (0:ℝ) < 1).trans_le hk
    rw [diffusionScale, div_pow, Real.sq_sqrt hp.le]
    field_simp
    norm_num
  exact ⟨hs,hv,hvar⟩

theorem actual_drift_harmonics (m : ℕ → PhysicalThree) (ε : ℝ)
    (hh : Tendsto (fun k => harmonicMass (m k)) atTop atTop)
    (hd : Tendsto (fun k => |imbalance (m k)| / Real.sqrt (harmonicMass (m k))) atTop atTop)
    (hsign : ∀ᶠ k in atTop, imbalance (m k) = ε * |imbalance (m k)|) (y : ℂ) :
    Tendsto (fun k => highModes (m k) (movingPoint (driftScale (m k)) y)) atTop
      (𝓝 ((ε:ℂ)*Complex.I*y)) := by
  obtain ⟨hs,hv,hvar⟩ := drift_scale_limits m ε hh hd hsign
  simpa only [Complex.ofReal_zero, zero_mul, zero_div, add_zero, mul_assoc] using
    moving_harmonics_limit_of_scales m (fun k => driftScale (m k)) ε 0 hs
      (Eventually.of_forall fun _ => inv_nonneg.mpr (abs_nonneg _)) hv hvar y

theorem actual_diffusion_harmonics (m : ℕ → PhysicalThree) (b : ℝ)
    (hh : Tendsto (fun k => harmonicMass (m k)) atTop atTop)
    (hb : Tendsto (fun k => imbalance (m k) / Real.sqrt (harmonicMass (m k))) atTop (𝓝 b)) (y : ℂ) :
    Tendsto (fun k => highModes (m k) (movingPoint (diffusionScale (m k)) y)) atTop
      (𝓝 (2*Complex.I*(b:ℂ)*y-2*y^2)) := by
  obtain ⟨hs,hv,hvar⟩ := diffusion_scale_limits m b hh hb
  have h := moving_harmonics_limit_of_scales m (fun k => diffusionScale (m k)) (2*b) 4 hs
    (Eventually.of_forall fun _ => div_nonneg (by norm_num) (Real.sqrt_nonneg _)) hv hvar y
  convert h using 2
  rw [mul_pow,Complex.I_sq]
  push_cast
  ring

end C153.MovingC3
