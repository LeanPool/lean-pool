/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.OneSidedMatch
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Exponential rate of the relative one-sided bound, including both floors
in the degree cutoffs. A negative limiting exponent gives an actual
exponential relative error, uniformly over all input coefficient vectors. -/

@[expose] public section
noncomputable section
namespace U22P
open U22V.Laguerre MeasureTheory Filter Set
open scoped Topology

/-- The radius step used in the fixed-parameter normal estimate. -/
def dStep (K : ℝ) : ℝ := radiusStep K
/-- The reciprocal of one plus the radius step, used as the geometric decay factor. -/
def qStep (K : ℝ) : ℝ := (1+dStep K)⁻¹
/-- The geometric-series constant used in the fixed-parameter normal estimate. -/
def fixedC (K : ℝ) : ℝ := (4*K)^2/(1-(qStep K)^2)
private theorem factors {K : ℝ} (hK : 0 < K) :
    0 < dStep K ∧ 0 < qStep K ∧ qStep K < 1 ∧ 0 < fixedC K := by
  have d : 0 < dStep K := by unfold dStep radiusStep; positivity
  have q : 0 < qStep K := by unfold qStep; positivity
  have q' : qStep K < 1 := inv_lt_one_of_one_lt₀ (by linarith : 1<1+dStep K)
  have den : 0 < 1-qStep K^2 := by nlinarith [mul_pos (sub_pos.mpr q') (add_pos q zero_lt_one)]
  exact ⟨d,q,q',div_pos (by positivity) den⟩

theorem logTailC {K : ℝ} (hK : 0 < K) (n N : ℕ) (Y : ℝ) :
    Real.log (tailC K n N Y) =
    Real.log (fixedC K) + 3*Real.log ((n:ℝ)+1) +
      2*n*Real.log (2/dStep K) + 2*(N+1:ℝ)*Real.log (qStep K) + 2*|Y| := by
  obtain ⟨d,q,q',_⟩ := factors hK
  have den : 0 < 1-qStep K^2 := by nlinarith [mul_pos (sub_pos.mpr q') (add_pos q zero_lt_one)]
  have e : tailC K n N Y = fixedC K * ((n:ℝ)+1)^3 * ((2/dStep K)^n)^2 *
      (qStep K^(N+1))^2 * Real.exp (2*|Y|) := by
    change (4*K*(dStep K)⁻¹^n*(qStep K)^(N+1))^2*((n:ℝ)+1)*
      (((n:ℝ)+1)*(Real.exp |Y| * 2^n))^2/(1-(qStep K)^2) =
      ((4*K)^2/(1-(qStep K)^2))*((n:ℝ)+1)^3*((2/dStep K)^n)^2*((qStep K)^(N+1))^2*Real.exp (2*|Y|)
    rw [div_pow,show Real.exp (2*|Y|) = (Real.exp |Y|)^2 by rw [two_mul,Real.exp_add,sq]]
    simp only [inv_pow,div_eq_mul_inv]
    ring
  rw [e]
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_exp]
  simp only [Real.log_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring

/-- The combined exponent in the fixed-parameter normal estimate. -/
def normalExponent (K b δ ρ η : ℝ) :=
  2*δ*Real.log (2/dStep K) + 2*ρ*Real.log (qStep K) + 6*b*η + (η+16*δ/b)^2

/-- Log of projection constant measured relative to the proved Gaussian window,
after the common exp(-Rb²) and Jacobian have cancelled. -/
def logRelative (K b δ ρ η R : ℝ) :=
  Real.log (tailC K ⌊δ*R⌋₊ ⌊ρ*R⌋₊ (2*b*R*η)) + 2*R*b*η +
  R*(η + window ⌊δ*R⌋₊/(2*b*R))^2 - Real.log (3/4)

theorem normalRateLimit {K b δ ρ η : ℝ} (hK : 0 < K) (hb : 0 < b) (hδ : 0 < δ)
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η) :
    Tendsto (fun R : ℝ => logRelative K b δ ρ η R / R) atTop (𝓝 (normalExponent K b δ ρ η)) := by
  let n := fun R : ℝ => (⌊δ*R⌋₊ : ℝ)
  let N := fun R : ℝ => (⌊ρ*R⌋₊ : ℝ)
  have nd : Tendsto (fun R => n R/R) atTop (𝓝 δ) := tendsto_nat_floor_mul_div_atTop hδ.le
  have Nr : Tendsto (fun R => N R/R) atTop (𝓝 ρ) := tendsto_nat_floor_mul_div_atTop hρ
  have invR : Tendsto (fun R : ℝ => 1/R) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have nd' : Tendsto (fun R => (n R+1)/R) atTop (𝓝 δ) := by
    simpa only [add_div, add_zero] using nd.add invR
  have Nr' : Tendsto (fun R => (N R+1)/R) atTop (𝓝 ρ) := by
    simpa only [add_div, add_zero] using Nr.add invR
  have nlog : Tendsto (fun R => Real.log (n R+1)/R) atTop (𝓝 0) := by
    have hlog := (Real.continuousAt_log hδ.ne').tendsto.comp nd'
    have hzero := hlog.div_atTop (tendsto_id : Tendsto (fun R:ℝ => R) atTop atTop)
    have hsmall := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have ht := hzero.add hsmall
    rw [zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    dsimp only [id_eq,Function.comp_apply]
    rw [Real.log_div (by dsimp [n]; positivity) hR.ne']
    ring
  have const0 (x : ℝ) : Tendsto (fun R : ℝ => x/R) atTop (𝓝
      0) := tendsto_const_nhds.div_atTop tendsto_id
  let F := fun R : ℝ => Real.log (fixedC K)/R + 3*(Real.log (n R+1)/R) +
    2*(n R/R)*Real.log (2/dStep K) + 2*((N R+1)/R)*Real.log (qStep K) +
    6*b*η + (η+16*((n R+1)/R)/b)^2 - Real.log (3/4)/R
  have ht : Tendsto F atTop (𝓝 (normalExponent K b δ ρ η)) := by
    have s := ((((((const0 (Real.log (fixedC K))).add (nlog.const_mul 3)).add
      ((nd.const_mul 2).mul_const (Real.log (2/dStep K)))).add
      ((Nr'.const_mul 2).mul_const (Real.log (qStep K)))).add_const (6*b*η)).add
      (((nd'.const_mul 16).div_const b).const_add η |>.pow 2)).sub (const0 (Real.log (3/4)))
    simpa [F,normalExponent] using s
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  dsimp [F,logRelative,n,N,window]
  rw [logTailC hK,abs_of_nonneg (by positivity)]
  field_simp; ring

end U22P
