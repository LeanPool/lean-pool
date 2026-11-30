/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Absolute moments of exponential Green kernels

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
`lem:dulac`, lines 265–267; `coord/PROOF_ROUTE.md`, Section 2, item 4.
DAG node: `G09A2B2A_ExponentialKernelMoments`.

The manuscript invokes smooth invariant manifolds. This scalar moment calculation
is an ingredient of the selected Lyapunov–Perron expansion: it bounds all parameter
derivative kernels of the exponential Green operators. The Gamma integral supplies
the exact factorial constant, with absolute integrability asserted separately.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace Hilbert16

/-- Positive-rate exponential kernels have the exact factorial absolute moments on
both the open and the closed nonnegative half-line.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
`lem:dulac`, lines 265–267; the eight-step agent expansion in
`G09A2B2A_ExponentialKernelMoments`. This elementary calculation supplies the kernel
mass for the Green-operator construction; it is not quoted from the manuscript.

All powers in `m` and `k` are natural powers, including the exponent `n + 1` in the
moment value. The definitions are explicit scalar expressions. `IntegrableOn` for
these real functions means absolute Lebesgue integrability, so none of the integral
identities relies on a default value for a nonintegrable function. The two domains
are `Ioi 0` and `Ici 0`; no assertion is made on a negative half-line. Nonnegativity
is claimed for `m` only, as `k` may be negative when `n` is odd.

At `n = 0`, both kernels equal `Real.exp (-c * u)` even at `u = 0`, and both moment
formulas simplify to `1 / c`. At positive natural orders both kernels vanish at
zero. Lebesgue measure gives zero mass to this endpoint in either case. No bound
uniform as `c` tends to zero is claimed, and `c = 0` is excluded.

Proof:

1. Fix n∈N and c>0. Write m(u)=u^n*exp(-c*u), k(u)=(-u)^n*exp(-c*u), and a=(n:R)+1. The natural
cast is nonnegative, so a>0. For u>=0, u^n>=0 and exp(-c*u)>0 by the existing exponential-
positivity leaf; hence m(u)>=0. Elementary natural-power and absolute-value identities give
|k(u)|=|u|^n*exp(-c*u)=m(u) for u>=0. At n=0 this uses u^0=1, including at u=0. Keep -c*u and
-(c*u) aligned by neg_mul.

2. Apply GammaIntegral_convergent at the positive real parameter a=(n:R)+1. Its integrand is
exp(-v)*v^(a-1), with a real exponent. Since a-1=(n:R), RealPowerNatCast changes this to
exp(-v)*v^n for every real v; commutativity changes it to g(v)=v^n*exp(-v). Thus g is
IntegrableOn on Ioi 0 with respect to Lebesgue measure. This step proves actual absolute
integrability, independently of any integral evaluation.

3. Use PositiveDilationIntegrability with f=g, threshold b=0 and positive dilation c. The right-
hand domain is Ioi(c*0)=Ioi 0, so step 2 gives integrability of u↦g(c*u). By mul_pow and field
algebra, g(c*u)=c^n*m(u). Positivity of c gives c^n!=0, also for n=0. Apply IntegrableConstMul
for the restricted measure volume.restrict(Ioi 0) and scalar (c^n)^(-1). Its resulting integrand
is identically m(u), proving IntegrableOn m (Ioi 0). No tail-limit argument or extra continuity
hypothesis is needed.

4. Apply GammaLaplaceIntegral with a=(n:R)+1 and r=c; step 1 verifies a>0 and the original
assumption verifies c>0. On the left, a-1=(n:R) and RealPowerNatCast reduce the integrand to
m(u), using -(c*u)=-c*u. On the right, rewrite a as ((n+1):R), reduce (1/c)^a to the natural
power (1/c)^(n+1), and rewrite Gamma((n:R)+1) as (n!:R). The natural-power rule for quotients
and commutativity give (1/c)^(n+1)*(n!:R)=(n!:R)/c^(n+1). This is the desired Lebesgue integral
over Ioi 0.

5. The identity (-u)^n=(-1)^n*u^n holds for every real u by mul_pow. Therefore k(u)=(-1)^n*m(u)
on all of R. Apply IntegrableConstMul to the integrable m from step 3, with scalar (-1)^n and
measure volume.restrict(Ioi 0). This proves integrability of k, including odd n. For real-valued
functions this is absolute integrability; the sign causes no extra measurability or domination
obligation.

6. On Ioi 0 the pointwise identity |k(u)|=m(u) was proved in step 1. Ioi 0 is measurable. Apply
the existing set-integral congruence leaf with f(u)=|k(u)| and g(u)=m(u), then use the value in
step 4. The result is integral_{u>0}|k(u)| du=(n!:R)/c^(n+1). The absolute integral of m has the
same value because m is nonnegative there. Step 5 already ensures the signed kernel is
integrable; this is not an inference from a total integral value.

7. Lebesgue measure on R has the existing NullSingletonClass instance, since each singleton has
volume zero. Apply PositiveHalfLineRestriction at endpoint zero to get volume.restrict(Ioi
0)=volume.restrict(Ici 0). By the definition of IntegrableOn as Integrable for the restricted
measure, rewriting this equality transfers steps 3 and 5 to Ici 0. A set integral is also the
integral for the restricted measure, so the same rewrite transfers the integral of m and the
absolute integral of k (and of m) from steps 4 and 6 to Ici 0. Nonnegativity on Ici 0 was
already proved pointwise in step 1. The phrase both half-lines in the assigned statement means
these open and closed positive half-lines.

8. For n=0, Nat.factorial 0=1 and c^(0+1)=c, giving 1/c on both domains. Both kernels are then
exp(-c*u), including the value 1 at u=0. For n>0 their value at zero is 0, and the measure
rewrite in step 7 covers both endpoint possibilities. Assemble the nonnegativity, open and
closed absolute integrability, moment identities and signed absolute-mass identities. The
argument uses c>0 exactly where required and makes no claim at c=0 or on a negative half-line.
No hypothesis or bound is changed.
-/
theorem exponentialKernelMoments (n : ℕ) (c : ℝ) (hc : 0 < c) :
    let m : ℝ → ℝ := fun u ↦ u ^ n * Real.exp (-c * u)
    let k : ℝ → ℝ := fun u ↦ (-u) ^ n * Real.exp (-c * u)
    (∀ u ∈ Ici (0 : ℝ), 0 ≤ m u) ∧
      IntegrableOn m (Ioi 0) ∧
      IntegrableOn m (Ici 0) ∧
      (∫ u in Ioi (0 : ℝ), m u) = (Nat.factorial n : ℝ) / c ^ (n + 1) ∧
      (∫ u in Ici (0 : ℝ), m u) = (Nat.factorial n : ℝ) / c ^ (n + 1) ∧
      IntegrableOn k (Ioi 0) ∧
      IntegrableOn k (Ici 0) ∧
      (∫ u in Ioi (0 : ℝ), |k u|) = (Nat.factorial n : ℝ) / c ^ (n + 1) ∧
      (∫ u in Ici (0 : ℝ), |k u|) = (Nat.factorial n : ℝ) / c ^ (n + 1) := by
  dsimp only
  have ha : 0 < (n : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
  have hbase : IntegrableOn (fun u : ℝ ↦ u ^ n * Real.exp (-u)) (Ioi 0) := by
    simpa only [add_sub_cancel_right, Real.rpow_natCast, mul_comm] using
      Real.GammaIntegral_convergent ha
  have hscaled :
      IntegrableOn (fun u : ℝ ↦ (c * u) ^ n * Real.exp (-(c * u))) (Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ u ^ n * Real.exp (-u)) 0 hc).mpr
    simpa only [mul_zero] using hbase
  have hm : IntegrableOn (fun u : ℝ ↦ u ^ n * Real.exp (-c * u)) (Ioi 0) := by
    change Integrable _ (volume.restrict (Ioi (0 : ℝ)))
    simpa only [mul_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hc.ne'), one_mul,
      neg_mul] using hscaled.const_mul ((c ^ n)⁻¹)
  have hmass : (∫ u in Ioi (0 : ℝ), u ^ n * Real.exp (-c * u)) =
      (Nat.factorial n : ℝ) / c ^ (n + 1) := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hc
    rw [Real.Gamma_nat_eq_factorial] at h
    have hpow : (1 / c) ^ ((n : ℝ) + 1) = (1 / c) ^ (n + 1) := by
      rw [← Nat.cast_add_one, Real.rpow_natCast]
    rw [hpow] at h
    calc
      _ = (1 / c) ^ (n + 1) * (Nat.factorial n : ℝ) := by
        simpa only [add_sub_cancel_right, Real.rpow_natCast, neg_mul] using h
      _ = _ := by rw [one_div, inv_pow, div_eq_mul_inv, mul_comm]
  have hk : IntegrableOn (fun u : ℝ ↦ (-u) ^ n * Real.exp (-c * u)) (Ioi 0) := by
    have hsign : (fun u : ℝ ↦ (-u) ^ n * Real.exp (-c * u)) =
        fun u ↦ (-1 : ℝ) ^ n * (u ^ n * Real.exp (-c * u)) := by
      funext u
      rw [neg_pow, mul_assoc]
    rw [hsign]
    exact hm.const_mul ((-1 : ℝ) ^ n)
  have habs : (∫ u in Ioi (0 : ℝ), |(-u) ^ n * Real.exp (-c * u)|) =
      (Nat.factorial n : ℝ) / c ^ (n + 1) := by
    calc
      _ = ∫ u in Ioi (0 : ℝ), u ^ n * Real.exp (-c * u) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro u hu
        have hu' : 0 < u := hu
        simp only [abs_mul, abs_pow, abs_neg, abs_of_pos hu',
          abs_of_pos (Real.exp_pos _)]
      _ = _ := hmass
  have hmeasure : volume.restrict (Ioi (0 : ℝ)) = volume.restrict (Ici (0 : ℝ)) :=
    restrict_Ioi_eq_restrict_Ici
  refine ⟨?_, hm, ?_, hmass, ?_, hk, ?_, habs, ?_⟩
  · intro u hu
    exact mul_nonneg (pow_nonneg (show 0 ≤ u from hu) n) (Real.exp_pos _).le
  · change Integrable _ (volume.restrict (Ici (0 : ℝ)))
    rw [← hmeasure]
    exact hm
  · rw [← hmeasure]
    exact hmass
  · change Integrable _ (volume.restrict (Ici (0 : ℝ)))
    rw [← hmeasure]
    exact hk
  · rw [← hmeasure]
    exact habs

end Hilbert16
