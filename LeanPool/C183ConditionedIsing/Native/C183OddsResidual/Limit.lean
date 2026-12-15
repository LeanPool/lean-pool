/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183OddsResidual.Thermal
public import LeanPool.C183ConditionedIsing.Native.C183OddsResidual.Fiber
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The Gaussian residual limit for the conditional strict Gibbs odds. -/

@[expose] public section
namespace C183OddsResidual
open C183Inference C183Centered C183Dipole C183Gradient C183BiasStrict
  C183BiasLimit Filter MeasureTheory ProbabilityTheory unitInterval
noncomputable section

open scoped Classical Topology in
private theorem e_le {L : ℕ} [NeZero L] (p : I) {f g : Word L → ℝ}
    (h : ∀ a, f a ≤ g a) : E p f≤E p g :=
  integral_mono (finiteIntegrable p _) (finiteIntegrable p _) h

open scoped Classical Topology in
private theorem abs_test_bound (f : BoundedContinuousFunction ℝ ℝ) (x y : ℝ) :
    |f x-f y|≤2*(‖f‖+1) := by
  calc
    _≤|f x|+|f y| := abs_sub _ _
    _≤‖f‖+‖f‖ := add_le_add
      (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x)
      (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm y)
    _≤_ := by linarith

open scoped Classical Topology in
/-- Compact continuity cut, allowing the strict odds to have arbitrarily
large errors on rare bad words. Only the comparison current is truncated. -/
private theorem test_cut (f : BoundedContinuousFunction ℝ ℝ) {η R : ℝ} (hη : 0 < η) (hR : 0 < R) :
    ∃ d>0,∀ x y : ℝ,|f x-f y|≤η+2*(‖f‖+1)*
      ((if d < |x-y| then 1 else 0)+y^2/R^2) := by
  have hcomp : IsCompact (Set.Icc (-(R+1)) (R+1)) := isCompact_Icc
  obtain ⟨s,s0,uni⟩ := Metric.uniformContinuousOn_iff.1
    (IsCompact.uniformContinuousOn_of_continuous hcomp f.continuous.continuousOn) η hη
  let d := min 1 (s/2)
  have d0 : 0<d := lt_min (by norm_num) (by positivity)
  have d1 : d≤1 := min_le_left _ _
  have ds : d<s := (min_le_right _ _).trans_lt (by linarith)
  have C0 : 0≤2*(‖f‖+1) := by positivity
  refine ⟨d,d0,?_⟩
  intro x y
  by_cases h : d < |x-y|
  · rw [ite_eq_left h]
    have nn : 0≤y^2/R^2 := by positivity
    have m := mul_le_mul_of_nonneg_left (show (1:ℝ)≤1+y^2/R^2 by linarith) C0
    exact (abs_test_bound f x y).trans (by linarith)
  · rw [ite_eq_right h,zero_add]
    have hxy : |x-y|≤d := le_of_not_gt h
    by_cases hy : R < |y|
    · have hr : 1≤y^2/R^2 := by
        apply (le_div_iff₀ (sq_pos_of_pos hR)).mpr
        rw [one_mul,←sq_abs y]
        exact pow_le_pow_left₀ hR.le hy.le _
      have hh := mul_le_mul_of_nonneg_left hr C0
      exact (abs_test_bound f x y).trans (by linarith)
    · have yb : |y|≤R := le_of_not_gt hy
      have xb : |x|≤R+1 := calc
        _=|(x-y)+y| := by ring_nf
        _≤|x-y|+|y| := abs_add_le _ _
        _≤R+1 := by linarith
      have xp : x∈Set.Icc (-(R+1)) (R+1) := abs_le.mp xb
      have yp : y∈Set.Icc (-(R+1)) (R+1) := abs_le.mp (yb.trans (by linarith))
      have near := uni x xp y yp (by simpa only [Real.dist_eq] using hxy.trans_lt ds)
      rw [Real.dist_eq] at near
      exact near.le.trans (le_add_of_nonneg_right (by positivity))

open scoped Classical Topology in
private theorem variance_bound {L : ℕ} [NeZero L] (L3 : 3 ≤ L) (p : I)
    (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) {t k K : ℝ} (ht : 0 < t)
    (hk : |(L : ℝ) * k| ≤ K) :
    E p (fun w : Word L=>(currentResidual p t k w)^2)≤16*K^2 := by
  have h := current_residual_second_le (L:=L) p hp hq (k:=k) ht
  have eq := (C183Bias.exact_biased_vertical_current L3 p).2
  rw [actual_bias_expectation_integral] at eq
  change E p (fun a : Word L=>(verticalCurrent (Function.curry a))^2)=
    4*(L:ℝ)^2*((p:ℝ)*(1-(p:ℝ)))^3 at eq
  rw [eq] at h
  have p3 : ((p:ℝ)*(1-(p:ℝ)))^3≤1 := by
    have p0 : 0≤(p:ℝ)*(1-(p:ℝ)) := mul_nonneg hp.le (sub_nonneg.mpr hq.le)
    have p1 : (p:ℝ)*(1-(p:ℝ))≤1 := by nlinarith [sq_nonneg ((p:ℝ)-1/2)]
    simpa using pow_le_pow_left₀ p0 p1 3
  have k2 : ((L:ℝ)*k)^2≤K^2 :=
    (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hk _)
  have k2' : (L:ℝ)^2*k^2≤K^2 := by simpa only [mul_pow] using k2
  calc
    _≤4*k^2*(4*(L:ℝ)^2*((p:ℝ)*(1-(p:ℝ)))^3) := h
    _=16*((L:ℝ)^2*k^2)*((p:ℝ)*(1-(p:ℝ)))^3 := by ring
    _≤16*K^2*1 := mul_le_mul (mul_le_mul_of_nonneg_left k2' (by norm_num)) p3
      (by positivity) (by positivity)
    _=_ := by ring

open scoped Classical Topology in
private theorem current_strict_test_difference {L : ℕ} [NeZero L] (p : I)
    (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) (β J : ℝ) {t : ℝ} (ht : 0 < t)
    (f : BoundedContinuousFunction ℝ ℝ) {η R d : ℝ}
    (cut : ∀ x y : ℝ,|f x-f y|≤η+2*(‖f‖+1)*
      ((if d < |x-y| then 1 else 0)+y^2/R^2)) :
    E p (fun w : Word L=>|strictTest p β J t w f-
      residualTest p t (quantum β J t) (Function.curry w) f|)≤
      η+2*(‖f‖+1)*(gridEvent (fun _ : Site L=>p) (fun w=>d < |nativeDiff β J t w|)+
        (E p (fun w : Word L=>(currentResidual p t (quantum β J t) w)^2))/R^2) := by
  let X := strictResidual (L:=L) p β J t
  let Y := currentResidual (L:=L) p t (quantum β J t)
  have same (w : Word L) : X w-Y w=nativeDiff β J t w := by
    unfold X Y strictResidual currentResidual nativeDiff
    ring
  calc
    _≤E p (fun w : Word L=>average p t w (fun a=>|f (X a)-f (Y a)|)) := by
      apply e_le p
      intro w
      rw [current_test_average]
      exact average_abs_difference p hp hq ht w (fun a=>f (X a)) (fun a=>f (Y a))
    _=E p (fun a : Word L=>|f (X a)-f (Y a)|) := actual_fiber_tower p hp hq ht _
    _≤E p (fun a : Word L=>η+2*(‖f‖+1)*
      ((if d < |nativeDiff β J t a| then 1 else 0)+(Y a)^2/R^2)) := by
      apply e_le p
      intro a
      simpa only [same a] using cut (X a) (Y a)
    _=_ := by
      rw [e_add,e_const,e_const_mul,e_add,event_read]
      simp only [div_eq_mul_inv, mul_comm _ (R^2)⁻¹,e_const_mul,Y]

open scoped Classical Topology in
private theorem actual_strict_test_difference_vanishes {J t K ℓ : ℝ} (ht : 0 < t) (gap : t < J)
    (β : ℕ → ℝ) (p : ℕ → I) (hβ : Tendsto β atTop atTop)
    (vol : ∀ᶠ L : ℕ in atTop, Real.log (L : ℝ) ≤ K * β L)
    (fit : ∀ᶠ L : ℕ in atTop, 4 * ⌈(β L) ^ 2⌉₊ < L)
    (hp : ∀ᶠ L : ℕ in atTop, 0 < (p L : ℝ) ∧ (p L : ℝ) < 1)
    (hk : Tendsto (fun L : ℕ=>(L:ℝ)*sideQuantum β J t L) atTop (𝓝 ℓ))
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n : ℕ=>E (p (n+3)) (fun w : Word (n+3)=>|strictTest (p (n+3)) (β (n+3)) J t w f-
      residualTest (p (n+3)) t (sideQuantum β J t (n+3)) (Function.curry w) f|)) atTop (𝓝 0) := by
  let Kc := |ℓ|+1
  let M := 16*Kc^2
  let B := 2*(‖f‖+1)
  have B0 : 0<B := by unfold B; positivity
  have side := tendsto_add_atTop_nat 3
  have sc := ((hk.abs).comp side).eventually (Iio_mem_nhds (show |ℓ|<Kc by unfold Kc;linarith))
  refine Metric.tendsto_nhds.2 (fun ε ε0=>?_ )
  let R := 1+4*B*M/ε
  have R1 : 1≤R := by
    have z : 0≤4*B*M/ε := by unfold M; positivity
    unfold R; linarith only [z]
  have R0 : 0<R := zero_lt_one.trans_le R1
  have tight : B*(M/R^2)≤ε/4 := by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos R0)).mpr
    have h : R*ε=ε+4*B*M := by unfold R;field_simp [ε0.ne']
    have r2 : R≤R^2 := by nlinarith only [R1,mul_nonneg R0.le (sub_nonneg.mpr R1)]
    nlinarith only [h,ε0.le,mul_le_mul_of_nonneg_right r2 ε0.le]
  obtain ⟨d,d0,cut⟩ := test_cut f (show 0<ε/4 by positivity) R0
  have close := (actual_same_word_cold_odds_tail ht gap β p hβ vol fit hp hk d0).const_mul B
  rw [mul_zero] at close
  filter_upwards [sc,side.eventually hp,
    close.eventually (Iio_mem_nhds (show (0:ℝ)<ε/4 by positivity))]
    with n hs hn hclose
  let L := n+3
  let b := β L
  let Y := currentResidual (L:=L) (p L) t (quantum b J t)
  have hsc : |(L:ℝ)*quantum b J t|≤Kc := (Set.mem_Iio.mp hs).le
  have hY : E (p L) (fun w=>(Y w)^2)≤M :=
    variance_bound (by omega) (p L) hn.1 hn.2 ht hsc
  have hc : B*gridEvent (fun _ : Site L=>p L) (fun w=>d < |nativeDiff b J t w|)<ε/4 := hclose
  let W (w : Word L) := |strictTest (p L) b J t w f-
      residualTest (p L) t (quantum b J t) (Function.curry w) f|
  change dist (E (p L) W) 0<ε
  have hW : 0≤E (p L) W := by exact integral_nonneg (fun _=>abs_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hW]
  have bound := current_strict_test_difference (L:=L) (p L) hn.1 hn.2 b J ht f cut
  have cmp := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hY (sq_nonneg R)) B0.le
  change E (p L) W≤ε/4+B*(gridEvent (fun _ : Site L=>p L) (fun w=>d < |nativeDiff b J t w|)+
    (E (p L) (fun w=>(Y w)^2))/R^2) at bound
  rw [mul_add] at bound
  linarith only [ε0,tight,cmp,bound,hc]

open scoped Classical Topology in
/-- C183 DRE9's actual conditional limit for the centered finite-volume
strict-sector Gibbs log odds on the original side-indexed cold family.
The posterior is over iid disorder at fixed physical field magnitudes,
not over an equilibrium thermal draw. There is no log-odds moment claim. -/
theorem actual_conditional_strict_odds_residual_gaussian_mean
    {J t K ρ ℓ : ℝ} (ht : 0 < t) (gap : t < J)
    (β : ℕ → ℝ) (p : ℕ → I) (hβ : Tendsto β atTop atTop)
    (vol : ∀ᶠ L : ℕ in atTop, Real.log (L : ℝ) ≤ K * β L)
    (fit : ∀ᶠ L : ℕ in atTop, 4 * ⌈(β L) ^ 2⌉₊ < L)
    (hp : ∀ᶠ L : ℕ in atTop, 0 < (p L : ℝ) ∧ (p L : ℝ) < 1)
    (hm : Tendsto (fun L => meanSign (p L) * Real.sqrt (L : ℝ)) atTop (𝓝 ρ))
    (hk : Tendsto (fun L : ℕ=>(L:ℝ)*sideQuantum β J t L) atTop (𝓝 ℓ))
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n : ℕ=>E (p (n+3)) (fun w : Word (n+3)=>|strictTest (p (n+3)) (β (n+3)) J t w f-
      ∫ x,f x ∂(residualGaussian ρ ℓ : Measure ℝ)|)) atTop (𝓝 0) := by
  let k := sideQuantum β J t
  have phys := actual_strict_test_difference_vanishes ht gap β p hβ vol fit hp hk f
  have current := actual_centered_residual_gaussian_mean p k ht hp hm hk f
  refine squeeze_zero (fun n=>integral_nonneg (fun a=>abs_nonneg _))
    (g:=fun n : ℕ=>E (p (n+3)) (fun w : Word (n+3)=>|strictTest (p (n+3)) (β (n+3)) J t w f-
        residualTest (p (n+3)) t (k (n+3)) (Function.curry w) f|)+
      E (p (n+3)) (fun w : Word (n+3)=>|residualTest (p (n+3)) t (k (n+3)) (Function.curry w) f-
        ∫ x,f x ∂(residualGaussian ρ ℓ : Measure ℝ)|)) ?_ ?_
  · intro n
    rw [←e_add]
    apply e_le _
    intro a
    exact abs_sub_le _ _ _
  · simpa only [zero_add] using phys.add current

end
end C183OddsResidual
