/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183Centered.Characteristic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The conditional Gaussian limit for the centered current. -/

@[expose] public section
namespace C183Centered
open C183Inference C183Posterior C183Dipole C183Gradient C183LocalBias
open MeasureTheory ProbabilityTheory Filter Finset unitInterval
noncomputable section

open scoped Classical Topology NNReal in
private theorem target_nonneg (ρ ℓ : ℝ) : 0≤residualTarget ρ ℓ := by
  have h : 0≤posteriorFraction ρ := integral_nonneg (fun _=>by unfold sechSq;positivity)
  unfold residualTarget
  positivity

open scoped Classical Topology NNReal in
private theorem e_mono {L : ℕ} [NeZero L] (p : I) {f g : Word L → ℝ}
    (h : ∀ a, f a ≤ g a) : E p f≤E p g :=
  integral_mono (finiteIntegrable p _) (finiteIntegrable p _) h

open scoped Classical Topology NNReal in
private theorem e_nonneg {L : ℕ} [NeZero L] (p : I) {f : Word L → ℝ}
    (h : ∀ a, 0 ≤ f a) : 0≤E p f := integral_nonneg h

open scoped Classical Topology NNReal in
private theorem native_cap_moment {L : ℕ} [NeZero L] (hL : 3 ≤ L) (p : I) (k K : ℝ)
    (kK : (L : ℝ) * |k| ≤ K) (y : ZMod L) (j : ℕ) (j34 : j = 3 ∨ j = 4) :
    E p (fun a : Word L=>(rowCap k (Function.curry a) y)^j)≤
      ((2*K)/Real.sqrt (L:ℝ))^j*(if j=3 then 1+48*Real.exp (3/8) else 48*Real.exp (3/8)) := by
  let s := Real.sqrt (L:ℝ)
  have L0 : 0<(L:ℝ) := by exact_mod_cast (show 0<L by omega)
  have s0 : 0<s := Real.sqrt_pos.2 L0
  have s2 : s^2=(L:ℝ) := Real.sq_sqrt L0.le
  have K0 : 0≤K := (mul_nonneg L0.le (abs_nonneg _)).trans kK
  let z (a : Word L) := |W y a|/s
  have z0 (a : Word L) : 0≤z a := by unfold z; positivity
  let c := (2*K)/s
  have c0 : 0≤c := by unfold c; positivity
  have R (a : Word L) : rowCap k (Function.curry a) y≤c*z a := by
    unfold rowCap c z
    rw [canonical_weight_abs]
    change 2*|k| * |W y a|≤(2*K/s)*(|W y a|/s)
    have e : (2*K/s)*(|W y a|/s)=(2*K/(L:ℝ))*|W y a| := by
      rw [←s2]
      field_simp
    rw [e]
    have h : |k|≤K/(L:ℝ) := by apply (le_div_iff₀ L0).2;simpa only [mul_comm] using kK
    have h2 : 2*|k|≤2*K/(L:ℝ) := by
      calc
        _ ≤ 2*(K/(L:ℝ)) := mul_le_mul_of_nonneg_left h (by norm_num)
        _ = _ := by ring
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have fourth : E p (fun a=>z a ^ 4)≤48*Real.exp (3/8) := by
    have e (a : Word L) : z a^4 = (((L:ℝ)^2)⁻¹)*(W y a)^4 := by
      unfold z
      rw [div_pow,
        show |W y a|^4=(W y a)^4 by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,←pow_mul],
        show s^4=(L:ℝ)^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,s2]]
      ring
    simp_rw [e,e_const_mul]
    apply (mul_le_mul_of_nonneg_left (actual_row_fourth_bound hL p y) (by positivity)).trans_eq
    field_simp
  have third : E p (fun a=>z a ^ 3)≤1+48*Real.exp (3/8) := by
    have h (a : Word L) : z a^3≤1+z a^4 := by
      by_cases h : z a≤1
      · have e : z a^3≤1 := by
          simpa using pow_le_pow_left₀ (z0 a) h 3
        exact e.trans (le_add_of_nonneg_right (pow_nonneg (z0 a) _))
      · have e : z a^3≤z a^4 := by
          calc
            _ = (z a)^3*1 := by ring
            _ ≤ (z a)^3*z a := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge h))
              (pow_nonneg (z0 a) _)
            _ = _ := by ring
        exact e.trans (le_add_of_nonneg_left (by norm_num))
    apply (e_mono p h).trans
    rw [e_add,e_const]
    linarith only [fourth]
  apply (e_mono p (g:=fun a=>c^j*(z a)^j) (fun a=>by
    rw [←mul_pow]; exact pow_le_pow_left₀ (row_cap_nonneg k _ y) (R a) j)).trans
  rw [e_const_mul]
  rcases j34 with e|e
  · subst j
    simp only [ite_true]
    exact mul_le_mul_of_nonneg_left third (pow_nonneg c0 _)
  · subst j
    norm_num only [show (4:ℕ)≠3 by decide,ite_false]
    exact mul_le_mul_of_nonneg_left fourth (pow_nonneg c0 _)

open scoped Classical Topology NNReal in
private theorem native_cap_sum_third {L : ℕ} [NeZero L] (hL : 3 ≤ L) (p : I) (k K : ℝ)
    (kK : (L : ℝ) * |k| ≤ K) :
    E p (fun a : Word L=>∑ y,(rowCap k (Function.curry a) y)^3)≤
      ((2*K)^3*(1+48*Real.exp (3/8)))*(Real.sqrt (L:ℝ))⁻¹ := by
  rw [e_sum]
  trans (∑ _y : ZMod L,((2*K)/Real.sqrt (L:ℝ))^3*(1+48*Real.exp (3/8)))
  · exact sum_le_sum (fun y _=>by simpa using native_cap_moment hL p k K kK y 3 (.inl rfl))
  · apply le_of_eq
    simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    have l : (0:ℝ)<L := by exact_mod_cast (show 0<L by omega)
    let s := Real.sqrt (L:ℝ)
    have z : s≠0 := (Real.sqrt_pos.2 l).ne'
    have e : s^2=(L:ℝ) := Real.sq_sqrt l.le
    change (L:ℝ)*((2*K/s)^3*(1+48*Real.exp (3/8)))=_
    rw [←e]
    rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
    field_simp
    unfold s
    ring

open scoped Classical Topology NNReal in
private theorem native_cap_sum_fourth {L : ℕ} [NeZero L] (hL : 3 ≤ L) (p : I) (k K : ℝ)
    (kK : (L : ℝ) * |k| ≤ K) :
    E p (fun a : Word L=>∑ y,(rowCap k (Function.curry a) y)^4)≤
      ((2*K)^4*(48*Real.exp (3/8)))*(L:ℝ)⁻¹ := by
  rw [e_sum]
  trans (∑ _y : ZMod L,((2*K)/Real.sqrt (L:ℝ))^4*(48*Real.exp (3/8)))
  · exact sum_le_sum (fun y _=>by simpa using native_cap_moment hL p k K kK y 4 (.inr rfl))
  · apply le_of_eq
    simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    have l : (0:ℝ)<L := by exact_mod_cast (show 0<L by omega)
    let s := Real.sqrt (L:ℝ)
    have z : s≠0 := (Real.sqrt_pos.2 l).ne'
    have e : s^2=(L:ℝ) := Real.sq_sqrt l.le
    change (L:ℝ)*((2*K/s)^4*(48*Real.exp (3/8)))=_
    rw [←e]
    field_simp

open scoped Classical Topology NNReal in
private theorem abs_scaled_eventual (k : ℕ → ℝ) {ℓ : ℝ}
    (hk : Tendsto (fun n : ℕ=>(n:ℝ)*k n) atTop (𝓝 ℓ)) :
    ∃ K>0,∀ᶠ n : ℕ in atTop,((n+3:ℕ):ℝ)*|k (n+3)|≤K := by
  have h := (hk.abs).comp (tendsto_add_atTop_nat 3)
  refine ⟨|ℓ|+1,by positivity,?_⟩
  filter_upwards [h.eventually (Iio_mem_nhds (show (|ℓ|) < |ℓ|+1 by linarith))] with n hn
  have z : 0≤((n+3:ℕ):ℝ) := by positivity
  change |((n+3:ℕ):ℝ)*k (n+3)| < |ℓ|+1 at hn
  rw [abs_mul,abs_of_nonneg z] at hn
  exact hn.le

open scoped Classical Topology NNReal in
private theorem native_variance_L1 (p : ℕ → I) (k : ℕ → ℝ) {ρ ℓ t : ℝ} (ht : 0 < t)
    (hp : ∀ᶠ n in atTop, 0 < (p n : ℝ) ∧ (p n : ℝ) < 1)
    (hm : Tendsto (fun n => meanSign (p n) * Real.sqrt (n : ℝ)) atTop (𝓝 ρ))
    (hk : Tendsto (fun n : ℕ=>(n:ℝ)*k n) atTop (𝓝 ℓ)) :
    Tendsto (fun n : ℕ=>E (p (n+3)) (fun a : Word (n+3)=>
      |(k (n+3))^2*posteriorVariance (p (n+3)) t (Function.curry a)-residualTarget ρ ℓ|))
      atTop (𝓝 0) := by
  let g (n : ℕ) (a : Word (n+3)) :=
    (k (n+3))^2*posteriorVariance (p (n+3)) t (Function.curry a)-residualTarget ρ ℓ
  have h : Tendsto (fun n=>E (p (n+3)) (fun a=>(g n a)^2)) atTop (𝓝 0) :=
    actual_posterior_variance_L2_limit p k ht hp hm hk
  refine Metric.tendsto_nhds.2 (fun ε e0=>?_ )
  let δ := ε/2
  have δ0 : 0<δ := by unfold δ;positivity
  filter_upwards [h.eventually (Iio_mem_nhds (show (0:ℝ)<δ^2 by positivity))] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (e_nonneg _ (fun _=>abs_nonneg _))]
  change E (p (n+3)) (fun a=>|g n a|)<ε
  have q (a : Word (n+3)) : |g n a|≤δ+δ⁻¹*(g n a)^2 := by
    have hh : 0≤(|g n a|-δ)^2 := sq_nonneg _
    have ee : (|g n a|)^2=(g n a)^2 := sq_abs _
    calc
      _ ≤ (δ^2+(g n a)^2)/δ := by
        apply (le_div_iff₀ δ0).2
        nlinarith only [hh,ee]
      _ = _ := by field_simp
  apply (e_mono (p (n+3)) q).trans_lt
  rw [e_add,e_const,e_const_mul]
  have x : δ⁻¹*E (p (n+3)) (fun a=>(g n a)^2)<δ := by
    rw [←div_eq_inv_mul]
    exact (div_lt_iff₀ δ0).2 (by simpa [pow_two] using hn)
  unfold δ at *
  linarith

open scoped Classical Topology NNReal in
/-- The error controlling the conditional characteristic functions tends
to zero in mean on the unchanged physical data-generating experiment. -/
theorem native_mean_fiber_error (p : ℕ → I) (k : ℕ → ℝ) {ρ ℓ t : ℝ} (ht : 0 < t)
    (hp : ∀ᶠ n in atTop, 0 < (p n : ℝ) ∧ (p n : ℝ) < 1)
    (hm : Tendsto (fun n => meanSign (p n) * Real.sqrt (n : ℝ)) atTop (𝓝 ρ))
    (hk : Tendsto (fun n : ℕ=>(n:ℝ)*k n) atTop (𝓝 ℓ)) :
    Tendsto (fun n : ℕ=>E (p (n+3)) (fun a : Word (n+3)=>
      fiberError (p (n+3)) t (k (n+3)) (residualTarget ρ ℓ) (Function.curry a))) atTop (𝓝 0) := by
  obtain ⟨K,K0,kas⟩ := abs_scaled_eventual k hk
  let s3 (n : ℕ) := E (p (n+3)) (fun a : Word (n+3)=>∑ y,(rowCap (k (n+3)) (Function.curry a) y)^3)
  let s4 (n : ℕ) := E (p (n+3)) (fun a : Word (n+3)=>∑ y,(rowCap (k (n+3)) (Function.curry a) y)^4)
  have inv : Tendsto (fun n : ℕ=>((n+3:ℕ):ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 3))
  have rootInv : Tendsto (fun n : ℕ=>(Real.sqrt ((n+3:ℕ):ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 3)))
  have h3 : Tendsto s3 atTop (𝓝 0) := by
    refine squeeze_zero' (g:=fun n : ℕ=>((2*K)^3*(1+48*Real.exp (3/8)))*
      (Real.sqrt ((n+3:ℕ):ℝ))⁻¹) (Eventually.of_forall (fun _=>e_nonneg _ (fun _=>sum_nonneg
      fun _ _=>pow_nonneg (row_cap_nonneg _ _ _) _))) ?_ ?_
    · filter_upwards [kas] with n hn
      exact native_cap_sum_third (L:=n+3) (by omega) (p (n+3)) (k (n+3)) K hn
    · simpa only [mul_zero] using rootInv.const_mul ((2*K)^3*(1+48*Real.exp (3/8)))
  have h4 : Tendsto s4 atTop (𝓝 0) := by
    refine squeeze_zero' (g:=fun n : ℕ=>((2*K)^4*(48*Real.exp (3/8)))*((n+3:ℕ):ℝ)⁻¹)
      (Eventually.of_forall (fun _=>e_nonneg _ (fun _=>sum_nonneg
      fun _ _=>pow_nonneg (row_cap_nonneg _ _ _) _))) ?_ ?_
    · filter_upwards [kas] with n hn
      exact native_cap_sum_fourth (L:=n+3) (by omega) (p (n+3)) (k (n+3)) K hn
    · simpa only [mul_zero] using inv.const_mul ((2*K)^4*(48*Real.exp (3/8)))
  have h := (h3.add h4).add (native_variance_L1 p k ht hp hm hk)
  simp only [add_zero] at h
  apply h.congr
  intro n
  simp [fiberError,e_add,s3,s4]

open scoped Classical Topology NNReal in
private theorem uniform_weak_test (ν : ProbabilityMeasure ℝ) (K : ℝ)
    (f : BoundedContinuousFunction ℝ ℝ) {η : ℝ} (η0 : 0 < η) :
    ∃ δ>0,∀ μ : ProbabilityMeasure ℝ,
      (∀ u : ℝ,‖charFun (μ:Measure ℝ) u-charFun (ν:Measure ℝ) u‖≤cfConstant K u*δ) →
      |(∫ x,f x ∂(μ:Measure ℝ)) - ∫ x,f x ∂(ν:Measure ℝ)|≤η := by
  by_contra! h
  have ex (n : ℕ) := h (((n+1:ℕ):ℝ)⁻¹) (by positivity)
  choose μ hcf hbad using ex
  have iv : Tendsto (fun n : ℕ=>((n+1:ℕ):ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1))
  have hm : Tendsto μ atTop (𝓝 ν) := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.2
    intro u
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _=>norm_nonneg _) (fun n=>hcf n u) ?_
    simpa only [mul_zero] using iv.const_mul (cfConstant K u)
  have L := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hm f
  rw [tendsto_iff_norm_sub_tendsto_zero] at L
  obtain ⟨n,hn⟩ := (L.eventually (Iio_mem_nhds η0)).exists
  change ‖(∫ x,f x ∂(μ n:Measure ℝ)) - ∫ x,f x ∂(ν:Measure ℝ)‖<η at hn
  exact (not_lt_of_ge (hbad n).le) (by simpa [Real.norm_eq_abs] using hn)

open scoped Classical Topology NNReal in
private theorem abs_integral_bounded (μ : ProbabilityMeasure ℝ)
    (f : BoundedContinuousFunction ℝ ℝ) :
    |∫ x,f x ∂(μ:Measure ℝ)|≤‖f‖ := by
  rw [←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have h : Integrable (fun x=>‖f x‖) (μ:Measure ℝ) :=
    (integrable_const ‖f‖).mono' (by fun_prop) (Eventually.of_forall (fun x=>by
      simpa only [Real.norm_of_nonneg (norm_nonneg (f x))] using f.norm_coe_le_norm x))
  exact (integral_mono h (integrable_const _) f.norm_coe_le_norm).trans_eq (by simp)

open scoped Classical Topology NNReal in
/-- Original conditional residual weak normal law for the same observed
full real magnitude field. For every bounded continuous test the
conditional expectation converges in mean over genuinely random data.
Only the native domino current is asserted here. -/
theorem actual_centered_residual_gaussian_mean (p : ℕ → I) (k : ℕ → ℝ) {ρ ℓ t : ℝ} (ht : 0 < t)
    (hp : ∀ᶠ n in atTop, 0 < (p n : ℝ) ∧ (p n : ℝ) < 1)
    (hm : Tendsto (fun n => meanSign (p n) * Real.sqrt (n : ℝ)) atTop (𝓝 ρ))
    (hk : Tendsto (fun n : ℕ=>(n:ℝ)*k n) atTop (𝓝 ℓ))
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n : ℕ=>E (p (n+3)) (fun a : Word (n+3)=>
      |residualTest (p (n+3)) t (k (n+3)) (Function.curry a) f-
        ∫ x,f x ∂(residualGaussian ρ ℓ : Measure ℝ)|)) atTop (𝓝 0) := by
  let ν := residualGaussian ρ ℓ
  let s := residualTarget ρ ℓ
  have s0 : 0≤s := target_nonneg ρ ℓ
  let R (n : ℕ) (a : Word (n+3)) := fiberError (p (n+3)) t (k (n+3)) s (Function.curry a)
  let U (n : ℕ) (a : Word (n+3)) := |residualTest (p (n+3)) t (k (n+3)) (Function.curry a) f-
    ∫ x,f x ∂(ν : Measure ℝ)|
  have hR : Tendsto (fun n=>E (p (n+3)) (R n)) atTop (𝓝 0) :=
    native_mean_fiber_error p k ht hp hm hk
  obtain ⟨K,K0,kas⟩ := abs_scaled_eventual k hk
  refine Metric.tendsto_nhds.2 (fun ε ε0=>?_ )
  let η := ε/2
  have η0 : 0<η := by unfold η;positivity
  obtain ⟨δ,δ0,hδ⟩ := uniform_weak_test ν K f η0
  let c := 2*‖f‖/δ
  have c0 : 0≤c := by unfold c;positivity
  have L := hR.const_mul c
  have L' : Tendsto (fun n=>c*E (p (n+3)) (R n)) atTop (𝓝 0) := by simpa only [mul_zero] using L
  filter_upwards [kas,(tendsto_add_atTop_nat 3).eventually hp,L'.eventually (Iio_mem_nhds η0)]
    with n kn pn bn
  change dist (E (p (n+3)) (U n)) 0<ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (e_nonneg _ (fun _=>abs_nonneg _))]
  have pt (a : Word (n+3)) : U n a≤η+c*R n a := by
    let b := Function.curry a
    let μ := residualLaw (p (n+3)) pn.1 pn.2 (k (n+3)) b
    have rd : U n a=|(∫ x,f x ∂(μ:Measure ℝ)) - ∫ x,f x ∂(ν:Measure ℝ)| := by
      unfold U
      rw [residual_test_law (p (n+3)) pn.1 pn.2 ht (k (n+3)) b f f.continuous.measurable]
    rw [rd]
    by_cases hh : R n a≤δ
    · apply (hδ μ ?_).trans
      · exact le_add_of_nonneg_right (mul_nonneg c0 (fiber_error_nonneg _ _ _ _ b))
      · intro u
        have C : 0≤cfConstant K u := by unfold cfConstant;positivity
        have hh' (y : ZMod (n+3)) : rowCap (k (n+3)) b y≤K := (native_cap_scale _ _ y).trans kn
        exact (actual_residual_cf_bound (p (n+3)) pn.1 pn.2 ht (k (n+3)) K u s s0 b hh').trans
          (mul_le_mul_of_nonneg_left hh C)
    · have b1 := abs_integral_bounded μ f
      have b2 := abs_integral_bounded ν f
      have bc : 2*‖f‖≤c*R n a := by
        have hh' : δ≤R n a := le_of_lt (lt_of_not_ge hh)
        have e : c*δ=2*‖f‖ := by unfold c; field_simp
        rw [←e]
        exact mul_le_mul_of_nonneg_left hh' c0
      calc
        _ ≤ |∫ x,f x ∂(μ:Measure ℝ)|+|-(∫ x,f x ∂(ν:Measure ℝ))| := abs_add_le _ _
        _ ≤ 2*‖f‖ := by rw [abs_neg];linarith
        _ ≤ _ := bc.trans (le_add_of_nonneg_left η0.le)
  apply (e_mono (p (n+3)) pt).trans_lt
  rw [e_add,e_const,e_const_mul]
  change c*E (p (n+3)) (R n)<η at bn
  unfold η at *
  linarith

end
end C183Centered
