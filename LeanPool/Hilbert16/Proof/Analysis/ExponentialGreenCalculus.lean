/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.ExponentialKernelMoments

/-!
# Scalar exponential Green calculus on the nonnegative half-line

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
`lem:dulac`, lines 265–267; `coord/PROOF_ROUTE.md`, Section 2, item 4.
DAG node: `G09A2D_ExponentialGreenCalculus`.

The manuscript invokes invariant manifolds without the analytic construction. This
agent expansion supplies the scalar integration and time differentiation needed by
the selected Lyapunov–Perron route. The forcing is continuous and bounded only on
`Ici 0`; its values at negative times are unrestricted.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace Hilbert16

/-- The stable and unstable positive exponential Green transforms of a continuous
bounded half-line forcing are absolutely integrable, bounded, continuous, and have
explicit time derivatives and tail estimates.

Source: §2.4, proof of `lem:dulac`, lines 265–267 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`; the nine-step agent expansion
in DAG node `G09A2D_ExponentialGreenCalculus`. These scalar calculations fill an
omitted ingredient of the manuscript's invariant-manifold argument.

The local lets give the actual integrals, not auxiliary unknown functions. The
finite integral is oriented, and the infinite integral uses Lebesgue measure on
`Ioi t`. Absolute integrability is asserted separately. `ContinuousOn f (Ici 0)`
and the bound on `Ici 0` impose no condition at negative times. All conclusions
about the transforms are restricted accordingly, except for limits at positive
infinity, which also disregard negative times.

The conjunction records integrability of both transforms, continuity, ordinary
derivatives for positive time, derivatives within the closed half-line, the sharp
stable bound and common bound `M / c`, absolute integrability and a bound for every
later tail, convergence of finite tails, and decay of the weighted forcing.
The within-derivative assertion at zero is the right derivative. It does not assert
ordinary differentiability there for arbitrary total extensions. No global uniform
continuity or differentiability of the forcing is assumed.

Proof:

1. Fix c>0, M>=0 and the given continuous half-line forcing f. Set p(s)=max(0,s) and
F(s)=f(p(s)), regarding p(s) as an element of H=Ici 0. The clamp p is continuous into H, so F is
continuous on R by composition. Also |F(s)|<=M for every real s, and F(s)=f(s) on H. For a
representation by a total function with ContinuousOn f H, the same argument is
ContinuousOn.comp_continuous applied to the clamp. Continuous real functions are strongly
measurable, hence AE strongly measurable for every restricted Lebesgue measure. No assertion
about the given total extension on negative times is used. All subsequent algebraic identities
between integrands hold on their stated integration domains.

2. Specialize ExponentialKernelMoments to n=0 and the given c. It gives IntegrableOn k (Ioi 0),
with k(s)=exp(-c*s), and integral_(s>0) k(s) ds=1/c. Multiply k by F using IntegrableMulBounded
with bound M and the restricted measure volume.restrict(Ioi 0); h(s)=k(s)*F(s) is absolutely
integrable there. For any T>=0, restriction to Ioi T preserves integrability. For fixed t>=0,
exp(-c*(s-t))*F(s)=exp(c*t)*h(s), by ExpAdd and real algebra. IntegrableConstMul therefore gives
absolute integrability of the unstable integrand on Ioi t and on Ioi T for T>=t. For the stable
integrand s↦exp(-c*(t-s))*F(s), continuity on [0,t] and ContinuousIntervalIntegrable give
absolute interval integrability; the same argument works on every finite interval needed below.
In particular, no conclusion is inferred merely from a value of Lean's total integral.

3. The exponential derivative and scalar chain rule, together with elementary differentiation of
affine functions and constant multiples, give derivatives (exp(c*s)/c)prime=exp(c*s) and
(-exp(-c*s)/c)prime=exp(-c*s). Here c!=0 follows from c>0. Each primitive and integrand is
continuous. Finite FTC on [0,t] gives integral_0^t exp(c*s) ds=(exp(c*t)-1)/c and integral_0^t
k(s) ds=(1-exp(-c*t))/c. Multiplying the first identity by exp(-c*t) and using ExpAdd gives
integral_0^t exp(-c*(t-s)) ds=(1-exp(-c*t))/c. Apply TailIntegralDifference to k with endpoints
0<=T and the integrability of step 2. The total mass 1/c minus the finite mass (1-exp(-c*T))/c
equals integral_(s>T) k(s) ds=exp(-c*T)/c. Thus for every T>=t>=0, integral_(s>T) exp(-c*(s-t))
ds=exp(c*t)*exp(-c*T)/c=exp(-c*(T-t))/c. Endpoint t=0 or T=0 is included by the empty finite
interval. Constant-factor integral rules are ordinary linearity, with all integrability already
established.

4. Both exponential kernels are positive by ExpPos. Thus the absolute value of a kernel
multiplied by F(s) is at most M times that kernel on every relevant integration domain. Apply
IntegralNormMajorant with measure volume.restrict(Ioc 0 t) for A; since 0<=t, this set integral
equals the oriented interval integral. Apply the same leaf with volume.restrict(Ioi T) to the
unstable tail, for T>=t. The majorants are integrable by constant multiplication of the kernels
from steps 2 and 3 (and finite-interval continuity for the first). Their integrals are evaluated
in step 3. This gives |A_c f(t)|<=M*(1-exp(-c*t))/c and |integral_(s>T) exp(-c*(s-t))*f(s)
ds|<=(M/c)*exp(-c*(T-t)). Taking T=t gives |B_c f(t)|<=M/c. Since -c*t<=0, ExpMonotone and
exp(0)=1 show 0<=1-exp(-c*t)<=1, so |A_c f(t)|<=M/c also. M=0, t=0 and T=t need no divisions by
M or t.

5. Let H0=integral_(s>0) h(s) ds, Jplus(t)=integral_0^t exp(c*s)*F(s) ds, and
Jminus(t)=integral_0^t exp(-c*s)*F(s) ds, with both J functions defined for every real t by
oriented interval integrals. For t>=0, TailIntegralDifference applied to h on Ioi 0 gives
integral_(s>t) h(s) ds=H0-Jminus(t). Therefore on H, A_c f(t)=exp(-c*t)*Jplus(t) and B_c
f(t)=exp(c*t)*(H0-Jminus(t)). These are only restrictions of auxiliary total functions Atilde
and Btilde; their values at negative times make no claim about the original f. ExpAdd,
constant-factor linearity, and SetIntegralCongr on Ioi t or Ioc 0 t justify every replacement of
F by f and every kernel factorization. The case t=0 gives Jplus(0)=Jminus(0)=0, A_c f(0)=0 and
B_c f(0)=H0.

6. The integrands exp(c*s)*F(s) and exp(-c*s)*F(s) are globally continuous. At every real t they
are interval integrable from 0 to t: apply ContinuousIntervalIntegrable to the ordered interval
with endpoints min(0,t), max(0,t), then use interval symmetry if t<0. Global continuity supplies
strong measurability at the endpoint filter and continuity at t, so IntegralPrimitiveDerivative
gives Jplus_prime(t)=exp(c*t)*F(t) and Jminus_prime(t)=exp(-c*t)*F(t). The exponential chain
rule and product rule now yield Atilde_prime(t)=-c*exp(-c*t)*Jplus(t)+F(t)=-c*Atilde(t)+F(t),
and Btilde_prime(t)=c*exp(c*t)*(H0-Jminus(t))-F(t)=c*Btilde(t)-F(t). The cancellation
exp(c*t)*exp(-c*t)=1 follows from ExpAdd. The minus sign in Btilde comes from differentiating
H0-Jminus, not from differentiating an unjustified improper integral.

7. Every differentiable auxiliary function is continuous, hence its restriction to H is
continuous. By step 5 this proves continuity of A and B on the closed half-line, and step 4
gives boundedness. If t>0, the interval (t/2,3*t/2) is contained in H, so each original formula
agrees locally with its auxiliary function; their ordinary derivatives agree and equal
-c*A(t)+f(t), respectively c*B(t)-f(t). At t=0, equality of the functions for all t>=0 including
0 identifies their right difference quotients with those of Atilde and Btilde. The right
derivatives therefore equal f(0) and c*B(0)-f(0). Equivalently one has HasDerivWithinAt on Ici 0
at every nonnegative t. This does not imply an ordinary derivative at zero for an arbitrary
total extension of the original forcing or path.

8. Fix t>=0 and define g_t(s)=exp(-c*(s-t))*F(s). Step 2 gives IntegrableOn g_t (Ioi t). For
every T>=t, TailIntegralDifference gives B_c f(t)-integral_t^T g_t(s) ds=integral_(s>T) g_t(s)
ds. Step 4 bounds the absolute difference by (M/c)*exp(-c*(T-t)). Since c>0, -c*(T-t) tends to
negative infinity as T tends to positive infinity; explicitly, for each real L it is <=L once
T>=max(t,t-L/c). ExpAtBotZero composed with this affine function shows that the exponential
error tends to zero. The elementary squeeze argument now gives convergence of the finite
interval integrals to B_c f(t), with exactly the error asserted in the statement. The order T>=t
holds eventually and causes no issue with the atTop limit.

9. For t>=0, ExpPos gives |exp(-c*t)*f(t)|<=M*exp(-c*t). As in step 8 with fixed t=0 in the
affine limit, ExpAtBotZero gives exp(-c*t)→0 as t→infinity. Multiplication by the fixed M and
squeeze prove exp(-c*t)*f(t)→0; when M=0 the function is already zero on H. Continuity was
needed for the Green derivatives, not for this last estimate. Every integral defining A, B, or
its remainder uses only nonnegative s, and SetIntegralCongr shows that two total representatives
agreeing on H give the same formulas. Their positive-time and right-endpoint derivatives are the
intrinsic derivatives already established. This completes all assertions without uniform
continuity of f, without differentiability of f, and without any extra ODE hypothesis.
-/
theorem exponentialGreenCalculus
    (c M : ℝ) (hc : 0 < c) (hM : 0 ≤ M) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 0)) (hbound : ∀ t ∈ Ici (0 : ℝ), |f t| ≤ M) :
    let A : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s)) * f s
    let B : ℝ → ℝ := fun t ↦ ∫ s in Ioi t, Real.exp (-c * (s - t)) * f s
    (∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s ↦ Real.exp (-c * (t - s)) * f s) volume 0 t ∧
      IntegrableOn (fun s ↦ Real.exp (-c * (s - t)) * f s) (Ioi t)) ∧
    ContinuousOn A (Ici 0) ∧ ContinuousOn B (Ici 0) ∧
    (∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt A (-c * A t + f t) t ∧ HasDerivAt B (c * B t - f t) t) ∧
    (∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt A (-c * A t + f t) (Ici 0) t ∧
      HasDerivWithinAt B (c * B t - f t) (Ici 0) t) ∧
    (∀ t ∈ Ici (0 : ℝ),
      |A t| ≤ M * (1 - Real.exp (-c * t)) / c ∧ |A t| ≤ M / c ∧ |B t| ≤ M / c) ∧
    (∀ t ∈ Ici (0 : ℝ), ∀ T : ℝ, t ≤ T →
      IntegrableOn (fun s ↦ Real.exp (-c * (s - t)) * f s) (Ioi T) ∧
      |∫ s in Ioi T, Real.exp (-c * (s - t)) * f s| ≤
        (M / c) * Real.exp (-c * (T - t))) ∧
    (∀ t ∈ Ici (0 : ℝ),
      Tendsto (fun T : ℝ ↦ ∫ s in t..T, Real.exp (-c * (s - t)) * f s)
        atTop (𝓝 (B t))) ∧
    Tendsto (fun t : ℝ ↦ Real.exp (-c * t) * f t) atTop (𝓝 0) := by
  let A : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s)) * f s
  let B : ℝ → ℝ := fun t ↦ ∫ s in Ioi t, Real.exp (-c * (s - t)) * f s
  change (∀ t ∈ Ici (0 : ℝ), _) ∧ _
  let F : ℝ → ℝ := fun s ↦ f (max 0 s)
  have hF : Continuous F :=
    hf.comp_continuous (continuous_const.max continuous_id) (fun s ↦ le_max_left 0 s)
  have hFeq (s : ℝ) (hs : 0 ≤ s) : F s = f s := by simp [F, max_eq_right hs]
  have hFb (s : ℝ) : |F s| ≤ M := hbound _ (le_max_left 0 s)
  have he (a : ℝ) : Continuous (fun s : ℝ ↦ Real.exp (a * s)) := by fun_prop
  have heder (a s : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.exp (a * s))
      (a * Real.exp (a * s)) s := by
    convert ((hasDerivAt_id s).const_mul a).exp using 1 <;> simp [mul_comm]
  have hcancel (s : ℝ) : Real.exp (-c * s) * Real.exp (c * s) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have hfactor (t s : ℝ) : Real.exp (-c * (s - t)) =
      Real.exp (c * t) * Real.exp (-c * s) := by
    rw [← Real.exp_add]; congr 1; ring
  have hfactorA (t s : ℝ) : Real.exp (-c * (t - s)) =
      Real.exp (-c * t) * Real.exp (c * s) := by
    rw [← Real.exp_add]; congr 1; ring
  have hk : IntegrableOn (fun s : ℝ ↦ Real.exp (-c * s)) (Ioi 0) := by
    simpa using (exponentialKernelMoments 0 c hc).2.1
  have hkmass : (∫ s in Ioi (0 : ℝ), Real.exp (-c * s)) = 1 / c := by
    simpa using (exponentialKernelMoments 0 c hc).2.2.2.1
  let h : ℝ → ℝ := fun s ↦ Real.exp (-c * s) * F s
  have hhcont : Continuous h := (he (-c)).mul hF
  have hh : IntegrableOn h (Ioi 0) :=
    hk.mul_bdd hF.aestronglyMeasurable (Eventually.of_forall (fun s ↦ by
      simpa only [Real.norm_eq_abs] using hFb s))
  have htail (t T : ℝ) (hT : 0 ≤ T) :
      IntegrableOn (fun s ↦ Real.exp (-c * (s - t)) * f s) (Ioi T) := by
    apply ((hh.mono_set (fun s hs ↦ hT.trans_lt hs)).const_mul (Real.exp (c * t))).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    dsimp [h]
    rw [hFeq s (hT.trans (le_of_lt hs)), hfactor]
    ring
  have hfinite (t : ℝ) (ht : 0 ≤ t) :
      IntervalIntegrable (fun s ↦ Real.exp (-c * (t - s)) * f s) volume 0 t := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht
    exact (by fun_prop : Continuous (fun s : ℝ ↦ Real.exp (-c * (t - s)))).continuousOn.mul
      (hf.mono (fun _ hs ↦ hs.1))
  let Jp : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (c * s) * F s
  let Jm : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, h s
  let H : ℝ := ∫ s in Ioi (0 : ℝ), h s
  let At : ℝ → ℝ := fun t ↦ Real.exp (-c * t) * Jp t
  let Bt : ℝ → ℝ := fun t ↦ Real.exp (c * t) * (H - Jm t)
  have hA (t : ℝ) (ht : 0 ≤ t) : A t = At t := by
    dsimp [A, At, Jp]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    have hs0 : 0 ≤ s := (uIcc_of_le ht ▸ hs).1
    dsimp only
    rw [hFeq s hs0, hfactorA]
    ring
  have hB (t : ℝ) (ht : 0 ≤ t) : B t = Bt t := by
    have hd := intervalIntegral.integral_Ioi_sub_Ioi hh ht
    change H - (∫ s in Ioi t, h s) = Jm t at hd
    dsimp [B, Bt]
    rw [show H - Jm t = ∫ s in Ioi t, h s by linarith, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    dsimp [h]
    rw [hFeq s (ht.trans hs.le), hfactor]
    ring
  have hJp (t : ℝ) : HasDerivAt Jp (Real.exp (c * t) * F t) t :=
    intervalIntegral.integral_hasDerivAt_right (((he c).mul hF).intervalIntegrable 0 t)
      ((he c).mul hF).aestronglyMeasurable.stronglyMeasurableAtFilter
      ((he c).mul hF).continuousAt
  have hJm (t : ℝ) : HasDerivAt Jm (h t) t :=
    intervalIntegral.integral_hasDerivAt_right (hhcont.intervalIntegrable 0 t)
      hhcont.aestronglyMeasurable.stronglyMeasurableAtFilter hhcont.continuousAt
  have hAt (t : ℝ) : HasDerivAt At (-c * At t + F t) t := by
    convert (heder (-c) t).mul (hJp t) using 1
    dsimp [At]
    nlinarith only [congrArg (fun x : ℝ ↦ x * F t) (hcancel t)]
  have hBt (t : ℝ) : HasDerivAt Bt (c * Bt t - F t) t := by
    convert (heder c t).mul ((hJm t).const_sub H) using 1
    dsimp [Bt, h]
    nlinarith only [congrArg (fun x : ℝ ↦ x * F t) (hcancel t)]
  have hwithin (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt A (-c * A t + f t) (Ici 0) t ∧
      HasDerivWithinAt B (c * B t - f t) (Ici 0) t := by
    rw [hA t ht, hB t ht, ← hFeq t ht]
    exact ⟨(hAt t).hasDerivWithinAt.congr_of_mem (fun s hs ↦ hA s hs) ht,
      (hBt t).hasDerivWithinAt.congr_of_mem (fun s hs ↦ hB s hs) ht⟩
  have hAc : ContinuousOn A (Ici 0) :=
    (continuous_iff_continuousAt.mpr (fun t ↦ (hAt t).continuousAt)).continuousOn.congr
      (fun t ht ↦ hA t ht)
  have hBc : ContinuousOn B (Ici 0) :=
    (continuous_iff_continuousAt.mpr (fun t ↦ (hBt t).continuousAt)).continuousOn.congr
      (fun t ht ↦ hB t ht)
  -- Evaluate finite kernel masses by the fundamental theorem of calculus.
  have hexpint (a t : ℝ) (ha : a ≠ 0) (ht : 0 ≤ t) :
      (∫ s in (0 : ℝ)..t, Real.exp (a * s)) = (Real.exp (a * t) - 1) / a := by
    have hd (s : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.exp (a * s) / a)
        (Real.exp (a * s)) s := by
      convert (heder a s).div_const a using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      ((he a).div_const a).continuousOn (fun s _ ↦ hd s) ((he a).intervalIntegrable 0 t)]
    simp only [mul_zero, Real.exp_zero]
    ring
  have hAmass (t : ℝ) (ht : 0 ≤ t) :
      (∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s))) = (1 - Real.exp (-c * t)) / c := by
    simp_rw [hfactorA]
    rw [intervalIntegral.integral_const_mul, hexpint c t hc.ne' ht]
    rw [← mul_div_assoc, mul_sub, hcancel, mul_one]
  have hktail (T : ℝ) (hT : 0 ≤ T) :
      (∫ s in Ioi T, Real.exp (-c * s)) = Real.exp (-c * T) / c := by
    have hd := intervalIntegral.integral_Ioi_sub_Ioi hk hT
    rw [hkmass, hexpint (-c) T (neg_ne_zero.mpr hc.ne') hT] at hd
    rw [div_neg] at hd
    rw [sub_div] at hd
    linarith
  have hKtail (t T : ℝ) (hT : 0 ≤ T) :
      IntegrableOn (fun s : ℝ ↦ Real.exp (-c * (s - t))) (Ioi T) := by
    simp_rw [hfactor]
    exact (hk.mono_set (fun s hs ↦ hT.trans_lt hs)).const_mul _
  have hBmass (t T : ℝ) (hT : 0 ≤ T) :
      (∫ s in Ioi T, Real.exp (-c * (s - t))) = Real.exp (-c * (T - t)) / c := by
    simp_rw [hfactor]
    rw [integral_const_mul, hktail T hT, ← mul_div_assoc]
  have htailbound (t T : ℝ) (hT : 0 ≤ T) :
      |∫ s in Ioi T, Real.exp (-c * (s - t)) * f s| ≤
        (M / c) * Real.exp (-c * (T - t)) := by
    have hb : ∀ᵐ s ∂volume.restrict (Ioi T),
        ‖Real.exp (-c * (s - t)) * f s‖ ≤ M * Real.exp (-c * (s - t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hbound s (hT.trans (le_of_lt hs)))
        (Real.exp_pos _).le
    have hn := norm_integral_le_of_norm_le ((hKtail t T hT).const_mul M) hb
    rw [Real.norm_eq_abs, integral_const_mul, hBmass t T hT] at hn
    convert hn using 1
    ring
  have hAbound (t : ℝ) (ht : 0 ≤ t) : |A t| ≤ M * (1 - Real.exp (-c * t)) / c := by
    have hmaj : IntervalIntegrable (fun s : ℝ ↦ M * Real.exp (-c * (t - s)))
        volume 0 t := (by fun_prop : Continuous _).intervalIntegrable 0 t
    have hb : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
        ‖Real.exp (-c * (t - s)) * f s‖ ≤ M * Real.exp (-c * (t - s)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hbound s (le_of_lt hs.1)) (Real.exp_pos _).le
    have hn := norm_integral_le_of_norm_le hmaj.1 hb
    rw [Real.norm_eq_abs, ← intervalIntegral.integral_of_le ht,
      ← intervalIntegral.integral_of_le ht, intervalIntegral.integral_const_mul, hAmass t ht] at hn
    exact hn.trans_eq (by ring)
  have hcommon (t : ℝ) (ht : 0 ≤ t) :
      |A t| ≤ M * (1 - Real.exp (-c * t)) / c ∧ |A t| ≤ M / c ∧ |B t| ≤ M / c := by
    refine ⟨hAbound t ht, (hAbound t ht).trans ?_, ?_⟩
    · apply div_le_div_of_nonneg_right _ hc.le
      nlinarith [Real.exp_pos (-c * t)]
    · simpa only [sub_self, mul_zero, Real.exp_zero, mul_one] using htailbound t t ht
  have hdecay : Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hc) tendsto_id)
  have hweighted : Tendsto (fun t : ℝ ↦ Real.exp (-c * t) * f t) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using hdecay.mul_const M)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    simpa only [neg_mul] using
      mul_le_mul_of_nonneg_left (hbound t ht) (Real.exp_pos (-c * t)).le
  refine ⟨fun t ht ↦ ⟨hfinite t ht, htail t t ht⟩, hAc, hBc, ?_, hwithin, hcommon, ?_,
    ?_, hweighted⟩
  · intro t ht
    have ht' : 0 < t := ht
    exact ⟨((hwithin t ht'.le).1).hasDerivAt (Ici_mem_nhds ht'),
      ((hwithin t ht'.le).2).hasDerivAt (Ici_mem_nhds ht')⟩
  · intro t ht T htT
    exact ⟨htail t T (ht.trans htT), htailbound t T (ht.trans htT)⟩
  · intro t ht
    exact intervalIntegral_tendsto_integral_Ioi t (htail t t ht) tendsto_id

end Hilbert16
