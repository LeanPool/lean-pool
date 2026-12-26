/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183Rare.Block
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Original DRE9 majority-minus rare window. Only the actual vertical
current is identified; this theorem does not use or claim a dilute
temperature-to-strict-odds transfer. -/

@[expose] public section

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory unitInterval Asymptotics
namespace C183Rare

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
theorem signedPoisson_char (r : ℝ≥0) (u : ℝ) :
    charFun (signedPoissonLaw r : Measure ℝ) u=Complex.exp ((r:ℂ)*phaseFactor u) := by
  change charFun (signedPoissonPair r) u=_
  unfold signedPoissonPair
  rw [charFun_conv,charFun_map_mul,neg_one_mul]
  unfold poissonReal
  rw [charFun_map_cast_poissonMeasure,charFun_map_cast_poissonMeasure,←Complex.exp_add]
  congr 1
  unfold phaseFactor phase
  simp
  ring

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private theorem retained_rate {τ : ℝ} (p : ℕ → I) (L : ℕ → ℕ) (b : ℕ) (bp : 0 < b)
    (side : Tendsto L atTop atTop)
    (rate : Tendsto (fun n => ((L n : ℕ) : ℝ) ^ 2 * (p n : ℝ) ^ 3) atTop (𝓝 τ)) :
    Tendsto (fun n=>(((L n/b:ℕ):ℝ)^2)*(p n:ℝ)^3) atTop (𝓝 ((1/(b:ℝ))^2*τ)) := by
  have ratio := ((fixed_native_block_count_ratio bp).comp side).pow 2
  apply (ratio.mul rate).congr'
  filter_upwards [side.eventually_ge_atTop (1:ℕ)] with n hn
  have h : ((L n:ℕ):ℝ)≠0 := by exact_mod_cast (by omega : L n≠0)
  dsimp only [Function.comp_apply]
  field_simp [h]

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private theorem telescoped_power {z : ℕ → ℂ} {m : ℕ → ℕ} {v : ℂ}
    (hz : Tendsto z atTop (𝓝 0)) (h : Tendsto (fun n => (m n : ℂ) * z n) atTop (𝓝 v)) :
    Tendsto (fun n=>(1+z n)^(m n)) atTop (𝓝 (Complex.exp v)) := by
  have tiny : (fun n=>Complex.log (1+z n)-z n) =O[atTop] (fun n=>z n^2) :=
    Complex.log_sub_self_isBigO.comp_tendsto hz
  have small : (fun n=>(m n:ℂ)*(Complex.log (1+z n)-z n)) =O[atTop]
      (fun n=>(m n:ℂ)*(z n)^2) := (isBigO_refl _ _).mul tiny
  have l : Tendsto (fun n=>(m n:ℂ)*(z n)^2) atTop (𝓝 0) := by
    have q := h.mul hz
    simpa only [pow_two,mul_assoc,mul_zero] using q
  have zero := small.trans_tendsto l
  have loglim : Tendsto (fun n=>(m n:ℂ)*Complex.log (1+z n)) atTop (𝓝 v) := by
    have out := h.add zero
    rw [add_zero] at out
    apply out.congr
    intro n
    ring
  apply ((Complex.continuous_exp.tendsto v).comp loglim).congr'
  filter_upwards [hz.eventually_ne (show (0:ℂ)≠ -1 by simp)] with n hn
  have q : (1:ℂ)+z n≠0 := by
    intro h
    apply hn
    calc
      z n=(1+z n)-1 := by ring
      _=-1 := by rw [h,zero_sub]
  change Complex.exp ((m n:ℂ)*Complex.log (1+z n))=_
  rw [Complex.exp_natCast_mul,Complex.exp_log q]

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private theorem actual_retained_limit {τ : ℝ} (p : ℕ → I) (L : ℕ → ℕ)
    (b : ℕ) (b3 : 3 ≤ b) (u : ℝ)
    (small : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 0))
    (side : Tendsto L atTop atTop)
    (rate : Tendsto (fun n => ((L n : ℕ) : ℝ) ^ 2 * (p n : ℝ) ^ 3) atTop (𝓝 τ)) :
    Tendsto (fun n=>(blockChar (p n) b u)^((L n/b)^2)) atTop
      (𝓝 (Complex.exp ((2*(τ:ℂ))*((((b-1:ℕ):ℝ)/(b:ℝ)):ℂ)^2*phaseFactor u))) := by
  let M (n : ℕ) := (L n/b)^2
  let v (n : ℕ) := ((p n:ℝ):ℂ)
  let W := blockFirst b u
  let Z (n : ℕ) := blockChar (p n) b u-1
  have re := retained_rate p L b (by omega) side rate
  have V0 : Tendsto v atTop (𝓝 0) := by simpa [v] using small.ofReal
  have word (n : ℕ) : ‖Z n-W*(v n)^3‖≤blockError b*(p n:ℝ)^4 := by
    have eq : Z n-W*(v n)^3=blockChar (p n) b u-(1+W*(v n)^3) := by unfold Z; ring
    rw [eq]
    exact actual_rare_block_expansion (p n) b3 u
  have er0 : Tendsto (fun n=>Z n-W*(v n)^3) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa using (small.pow 4).const_mul (blockError b))
      (Eventually.of_forall (fun _=>norm_nonneg _)) (Eventually.of_forall word)
  have hz : Tendsto Z atTop (𝓝 0) := by
    have out := er0.add ((V0.pow 3).const_mul W)
    rw [zero_pow (by decide : (3:ℕ)≠0),mul_zero,add_zero] at out
    apply out.congr
    intro n
    simp
  have er1 : Tendsto (fun n=>(M n:ℂ)*(Z n-W*(v n)^3)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    have q := (re.mul small).const_mul (blockError b)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using q)
      (Eventually.of_forall (fun _=>norm_nonneg _))
    exact Eventually.of_forall fun n=> by
      rw [norm_mul,Complex.norm_natCast]
      have h := mul_le_mul_of_nonneg_left (word n) (Nat.cast_nonneg (M n))
      convert h using 1
      unfold M
      push_cast
      ring
  have RE : Tendsto (fun n=>(M n:ℂ)*(v n)^3) atTop
      (𝓝 ((((1/(b:ℝ))^2*τ):ℝ):ℂ)) := by
    apply re.ofReal.congr
    intro n
    unfold M v
    push_cast
    ring
  have E : Tendsto (fun n=>(M n:ℂ)*Z n) atTop (𝓝 (W*(((1/(b:ℝ))^2*τ:ℝ):ℂ))) := by
    have zz := er1.add (RE.const_mul W)
    rw [zero_add] at zz
    apply zz.congr
    intro n
    ring
  have Power := telescoped_power hz E
  have idx : W*(((1/(b:ℝ))^2*τ:ℝ):ℂ)=
      (2*(τ:ℂ))*((((b-1:ℕ):ℝ)/(b:ℝ)):ℂ)^2*phaseFactor u := by
    unfold W blockFirst
    push_cast
    ring
  rw [idx] at Power
  apply Power.congr
  intro n
  simp [M,Z]

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private def ratioB (b : ℕ) : ℝ := ((b-1:ℕ):ℝ)/(b:ℝ)

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private theorem ratioB_limit : Tendsto ratioB atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have c := (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1)).sub h
  rw [sub_zero] at c
  apply c.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  unfold ratioB
  rw [Nat.cast_sub hn]
  have no : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
  field_simp [no]
  ring

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private theorem seam_rate {τ : ℝ} (p : ℕ → I) (L : ℕ → ℕ) (b : ℕ) (bp : 0 < b)
    (side : Tendsto L atTop atTop)
    (rate : Tendsto (fun n => ((L n : ℕ) : ℝ) ^ 2 * (p n : ℝ) ^ 3) atTop (𝓝 τ)) :
    Tendsto (fun n=>8*((L n)^2-(L n/b)^2*(b-1)^2:ℕ)*(p n:ℝ)^3) atTop
      (𝓝 (8*τ*(1-(ratioB b)^2))) := by
  have h := ((rate.sub ((retained_rate p L b bp side rate).mul_const (((b-1:ℕ):ℝ)^2))).const_mul 8)
  have target : 8*(τ-(1/(b:ℝ))^2*τ*((b-1:ℕ):ℝ)^2)=8*τ*(1-(ratioB b)^2) := by
    unfold ratioB
    ring
  rw [target] at h
  apply h.congr'
  filter_upwards [side.eventually_ge_atTop (3:ℕ)] with n hn
  let : NeZero (L n) := ⟨by omega⟩
  have hle : (L n/b)^2*(b-1)^2≤(L n)^2 := by
    rw [←exact_actual_kept_origin_count,←grid_card]
    exact card_le_univ _
  rw [Nat.cast_sub hle]
  push_cast
  ring

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
/-- Original DRE9 rare-defect signed current: the literal native vertical
current under iid physical marks tends to the difference of independent
Poisson variables of rates (2τ). No assertion for strict rare log odds. -/
theorem actual_rare_vertical_current_skellam {τ : ℝ} (positive : 0 < τ) (p : ℕ → I) (L : ℕ → ℕ)
    (small : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 0))
    (side : Tendsto L atTop atTop)
    (rate : Tendsto (fun n => ((L n : ℕ) : ℝ) ^ 2 * (p n : ℝ) ^ 3) atTop (𝓝 τ)) :
    Tendsto (fun n=>nativeRareCurrentLaw (p n) (L n)) atTop
      (𝓝 (signedPoissonLaw (Real.toNNReal (2*τ)))) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro u
  rw [signedPoisson_char]
  have r : ((Real.toNNReal (2*τ):ℝ≥0):ℂ)=2*(τ:ℂ) := by
    exact_mod_cast Real.coe_toNNReal _ (by positivity : 0≤2*τ)
  rw [r]
  apply Metric.tendsto_nhds.2
  intro ε e0
  let T := 2*(τ:ℂ)*phaseFactor u
  have limitB : Tendsto (fun b=>Complex.exp ((2*(τ:ℂ))*(ratioB b:ℂ)^2*phaseFactor u))
      atTop (𝓝 (Complex.exp T)) := by
    have s := (ratioB_limit.ofReal.pow 2).const_mul (2*(τ:ℂ))
    have s' := (s.mul_const (phaseFactor u)).cexp
    simpa [T] using s'
  have limitS : Tendsto (fun b=>8*τ*(1-(ratioB b)^2)) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1)).sub
      (ratioB_limit.pow 2)).const_mul (8*τ)
    simpa using h
  have eb := Metric.tendsto_nhds.1 limitB (ε/4) (by positivity)
  have er := limitS.eventually (Iio_mem_nhds (show (0:ℝ)<ε/4 by positivity))
  obtain ⟨b,b3,cb,cs⟩ := (eventually_ge_atTop (3:ℕ) |>.and (eb.and er)).exists
  have CB := actual_retained_limit p L b b3 u small side rate
  have CS := seam_rate p L b (by omega) side rate
  have sc := CS.eventually (Iio_mem_nhds ((Set.mem_Iio.mp cs).trans (by linarith : ε/4<ε/2)))
  have bc := Metric.tendsto_nhds.1 CB (ε/4) (by positivity)
  filter_upwards [side.eventually_ge_atTop (3:ℕ),sc,bc] with n n3 ns nb
  let : NeZero (L n) := ⟨by omega⟩
  rw [nativeRareCurrentLaw_actual]
  let F := charFun ((biasedWords (p n) (Site (L n))).map (fun a=>verticalCurrent (curryMarks a))) u
  let G := (blockChar (p n) b u)^((L n/b)^2)
  let H := Complex.exp ((2*(τ:ℂ))*(ratioB b:ℂ)^2*phaseFactor u)
  have seam : dist F G<ε/2 := by
    apply (actual_rare_seam_char n3 (p n) u b).trans_lt
    rw [exact_actual_seam_origin_count]
    exact Set.mem_Iio.mp ns
  have hh : dist G H<ε/4 := by
    simpa only [G,H,ratioB,Complex.ofReal_div,Complex.ofReal_natCast] using nb
  have cc : dist H (Complex.exp T)<ε/4 := cb
  exact ((dist_triangle F G (Complex.exp T)).trans
    (add_le_add le_rfl (dist_triangle G H (Complex.exp T)))).trans_lt (by linarith only [seam,
      hh,cc])

end C183Rare
