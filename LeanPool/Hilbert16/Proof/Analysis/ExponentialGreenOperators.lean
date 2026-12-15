/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import LeanPool.Hilbert16.Proof.Analysis.TwoSidedTaylorBound
public import LeanPool.Hilbert16.Proof.Analysis.ExponentialKernelMoments
public import LeanPool.Hilbert16.Proof.Analysis.HalfLineKernelOperators
public import LeanPool.Hilbert16.Proof.Analysis.ExponentialKernelAssignmentRegularity

/-!
# Exponential Green operators on the nonnegative half-line

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
`lem:dulac`, lines 265–267; `coord/PROOF_ROUTE.md`, Section 2, item 4.
DAG node: `G09A2B2_ExponentialGreenOperators`.

The manuscript invokes smooth invariant manifolds. This is the Green-operator
ingredient of the selected Lyapunov–Perron expansion of that omitted argument.
The domain is the whole nonnegative half-line and the norm is the supremum norm.
The rate dependence is smooth in operator norm, without assuming that input paths
are uniformly continuous. The two integral-construction children remain separate
proof obligations; this module states their intended operator-family consequence.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Topology ContDiff

namespace Hilbert16

/-- Retarded and advanced exponential integrals uniquely determine smooth operator
families on the positive rate domain, with explicit kernels for all derivatives.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
`lem:dulac`, lines 265–267; the nine-step agent expansion in
`G09A2B2_ExponentialGreenOperators`. This is an ingredient of the invariant-manifold
construction, not a theorem quoted verbatim from the manuscript.

The existing type `X` supplies continuous bounded output paths. The explicit clamp
extends input paths to real integration variables and is the identity on all the
integration domains below. The raw scalar kernels `Kminus` and `Kplus` contain no
postponed data. `IntervalIntegrable` and `IntegrableOn` assert absolute integrability,
including every derivative order, so the formulas do not rely on default values
of a nonintegrable Bochner integral.

`A` and `B` are total real-parameter families; only their restrictions to `Ioi 0`
are specified or compared. Any values at nonpositive rates are irrelevant to their
ordinary derivatives at positive rates. `iteratedDeriv` is applied to the entire
operator-valued family, before evaluating on a path or a time. Thus its norm bound
is genuinely an operator-norm bound. The zeroth-order formulas and bounds are
included explicitly for the weighted Perron operator. The advanced kernel is
positive at order zero; the Perron formula inserts its own minus sign.

Proof:

1. For n∈N and c>0 set k_n(c,u)=(-u)^n*exp(-c*u) and M_n(c)=(n!:R)/c^(n+1). G09A2B2A gives
integrability of k_n on Ioi 0, the norm identity |k_n(c,u)|=u^n*exp(-c*u) for u>=0 and integral
|k_n|=M_n(c). These are finite nonnegative constants, with M_0(c)=1/c. This also treats n=0 and
u=0 without a logarithm or division by u.

2. Apply G09A2B2B to k_n(c,.) and denote its retarded and advanced operators by T_n(c) and
U_n(c). Their input and output space is exactly X=BoundedContinuousFunction(H,R). They obey
||T_n(c)||,||U_n(c)||<=M_n(c). In original variables their kernels are (-(t-s))^n*exp(-c*(t-s))
on 0..t and (-(s-t))^n*exp(-c*(s-t)) on Ioi t. The child supplies absolute integrability,
boundedness and continuity of these actual output paths. Define A_c=T_0(c), B_c=U_0(c). For
formal calculus extend every T_n,U_n by the zero operator when c<=0, then make all regularity
claims only on the open set Ioi 0.

3. At fixed u>=0 and n, elementary constant multiplication and the exponential chain rule give
d/dc k_n(c,u)=k_(n+1)(c,u) and the second derivative k_(n+2)(c,u). These scalar functions are
smooth. Fix c0>0 and put d=c0/2>0. If |v|<=d, then c0+v>=d. Hence the first and second
derivatives of v↦k_n(c0+v,u) are bounded in absolute value by u^(n+1)*exp(-d*u) and
u^(n+2)*exp(-d*u), respectively. At u=0 these formulas still hold, including the zeroth kernel
value 1.

4. For |h|<=d, apply the convex derivative bound on [-d,d] to v↦k_n(c0+v,u), between 0 and h. It
gives |k_n(c0+h,u)-k_n(c0,u)|<=|h|*u^(n+1)*exp(-d*u). Apply C07_TwoSidedTaylorBound to the same
scalar function with J=R, s=d and prescribed second-derivative bound u^(n+2)*exp(-d*u)>=0. Its
remainder conclusion gives |k_n(c0+h,u)-k_n(c0,u)-h*k_(n+1)(c0,u)|<=h²*u^(n+2)*exp(-d*u). The
already proved two-sided theorem uses coefficient 1, not 1/2, which is sufficient. Both
inequalities include negative h and h=0.

5. For either F=T or F=U, linearity in the integrable kernel identifies F_n(c0+h)-F_n(c0) and
F_n(c0+h)-F_n(c0)-h*F_(n+1)(c0) with the operators for exactly the two kernel differences in
step 4. Apply the domination conclusion of G09A2B2B and the moments at rate d. Uniformly over
every t>=0 and every input f, the resulting operator inequalities are
||F_n(c0+h)-F_n(c0)||<=|h|*M_(n+1)(d) and ||F_n(c0+h)-F_n(c0)-h*F_(n+1)(c0)||<=h²*M_(n+2)(d).
The estimates already use the full continuous-linear-map norm; they do not rely on upgrading
pointwise convergence.

6. The first estimate proves continuity of each F_n at every c0>0. Dividing the second estimate
by |h| for h!=0 gives a remainder quotient at most |h|*M_(n+2)(d), tending to zero. The
remainder is zero at h=0. This is precisely the Frechet derivative definition, with derivative
L_n(c0):h↦h*F_(n+1)(c0). The map L_n(c0) is bounded linear because
||h*F_(n+1)(c0)||=|h|*||F_(n+1)(c0)||. The next candidate is continuous by the first estimate
with n+1, so c↦L_n(c) is operator-norm continuous as well.

7. Use simultaneous induction on r to show that every F_n is C^r on Ioi 0. For r=0 use step 6.
For the successor, step 6 gives differentiability and fderiv F_n(c)=J(F_(n+1)(c)), where J maps
an operator L to the continuous linear map h↦h*L. J is a bounded linear map: ||J(L)||=||L|| by
evaluating at h=1 and the scalar norm identity. A bounded linear map is smooth, with constant
first derivative and all higher derivatives zero, so the induction hypothesis for F_(n+1) makes
fderiv F_n C^r. Apply the existing generic finite-successor leaf, then M_G09D_ContDiffAllOrders.
Every order is proved on the same Ioi 0, with no shrinking intersection. The induction works for
both T and U.

8. On the positive open domain, step 6 says deriv F_n=F_(n+1). By induction on n, the actual nth
scalar derivative of F_0 equals F_n: equality of the previous candidates on an open neighborhood
of each positive c gives equality of their next derivatives there. At n=0 this is the
definition. Evaluation and the bounds from step 2 now give exactly the displayed derivative
kernels and n!/c^(n+1) estimates for A and B. Thus the nonsharp intermediate Taylor coefficient
has not changed any claimed bound. If using iterated Frechet derivatives instead, their
evaluation is F_n(c) times the product of the n scalar increments, proved by the same induction.

9. Any other two positive-parameter families with the stated zeroth-order formulas agree with A
and B for each c, input f and output time t, hence by function and continuous-linear-map
extensionality agree as families. Both zeroth-order kernels are positive. The negative sign of
the unstable Perron component is introduced in the parent WeightedPerronOperator, not here. The
formulas include t=0 and require no uniform continuity of the input.
-/
theorem exponentialGreenOperators :
    let H := Ici (0 : ℝ)
    let X := BoundedContinuousFunction H ℝ
    let clamp : ℝ → H := fun s ↦ ⟨max 0 s, le_max_left 0 s⟩
    let Kminus : ℕ → ℝ → X → H → ℝ → ℝ := fun n c f t s ↦
      (-((t : ℝ) - s)) ^ n * Real.exp (-c * ((t : ℝ) - s)) * f (clamp s)
    let Kplus : ℕ → ℝ → X → H → ℝ → ℝ := fun n c f t s ↦
      (-(s - (t : ℝ))) ^ n * Real.exp (-c * (s - (t : ℝ))) * f (clamp s)
    ∃ A B : ℝ → X →L[ℝ] X,
      (∀ n c, 0 < c → ∀ f t,
        IntervalIntegrable (Kminus n c f t) volume 0 (t : ℝ) ∧
        IntegrableOn (Kplus n c f t) (Ioi (t : ℝ))) ∧
      (∀ c, 0 < c → ∀ f t,
        A c f t = ∫ s in (0 : ℝ)..(t : ℝ), Kminus 0 c f t s ∧
        B c f t = ∫ s in Ioi (t : ℝ), Kplus 0 c f t s) ∧
      ContDiffOn ℝ ∞ A (Ioi 0) ∧
      ContDiffOn ℝ ∞ B (Ioi 0) ∧
      (∀ n c, 0 < c → ∀ f t,
        iteratedDeriv n A c f t = ∫ s in (0 : ℝ)..(t : ℝ), Kminus n c f t s ∧
        iteratedDeriv n B c f t = ∫ s in Ioi (t : ℝ), Kplus n c f t s) ∧
      (∀ n c, 0 < c →
        ‖iteratedDeriv n A c‖ ≤ (Nat.factorial n : ℝ) / c ^ (n + 1) ∧
        ‖iteratedDeriv n B c‖ ≤ (Nat.factorial n : ℝ) / c ^ (n + 1)) ∧
      (∀ c, 0 < c → ‖A c‖ ≤ 1 / c ∧ ‖B c‖ ≤ 1 / c) ∧
      (∀ A' B' : ℝ → X →L[ℝ] X,
        (∀ c, 0 < c → ∀ f t,
          A' c f t = ∫ s in (0 : ℝ)..(t : ℝ), Kminus 0 c f t s ∧
          B' c f t = ∫ s in Ioi (t : ℝ), Kplus 0 c f t s) →
        ∀ c, 0 < c → A' c = A c ∧ B' c = B c) := by
  classical
  dsimp only
  let q : ℕ → ℝ → ℝ → ℝ := fun n c u ↦ (-u) ^ n * Real.exp (-c * u)
  let M : ℕ → ℝ → ℝ := fun n c ↦ (Nat.factorial n : ℝ) / c ^ (n + 1)
  have hqint (n : ℕ) {c : ℝ} (hc : 0 < c) : IntegrableOn (q n c) (Ioi 0) := by
    obtain ⟨_, _, _, _, _, hk, _, _, _⟩ := exponentialKernelMoments n c hc
    exact hk
  have hqmass (n : ℕ) {c : ℝ} (hc : 0 < c) :
      (∫ u in Ioi (0 : ℝ), |q n c u|) = M n c := by
    obtain ⟨_, _, _, _, _, _, _, hk, _⟩ := exponentialKernelMoments n c hc
    exact hk
  obtain ⟨R, S, hint, hval, hnorm, hlin, hdom, _, _⟩ := halfLineKernelOperators
  dsimp only at hint hval hnorm hlin hdom
  obtain ⟨hRC, hRD⟩ := exponentialKernelAssignmentRegularity R
    (fun k l hk hl a b ↦ (hlin k l hk hl a b).1)
    (fun k p hk hp hn hb ↦ (hdom k p hk hp hn hb).1)
  obtain ⟨hSC, hSD⟩ := exponentialKernelAssignmentRegularity S
    (fun k l hk hl a b ↦ (hlin k l hk hl a b).2)
    (fun k p hk hp hn hb ↦ (hdom k p hk hp hn hb).2)
  have hN (n : ℕ) {c : ℝ} (hc : 0 < c) :
      ‖R (q n c)‖ ≤ M n c ∧ ‖S (q n c)‖ ≤ M n c := by
    simpa only [hqmass n hc] using hnorm (q n c) (hqint n hc)
  refine ⟨(fun c ↦ R (q 0 c)), (fun c ↦ S (q 0 c)), ?_, ?_, hRC, hSC, ?_, ?_, ?_, ?_⟩
  · intro n c hc f t
    exact (hint (q n c) (hqint n hc) f t).2.2
  · intro c hc f t
    exact (hval (q 0 c) (hqint 0 hc) f t).2.2
  · intro n c hc f t
    rw [hRD n c hc, hSD n c hc]
    exact (hval (q n c) (hqint n hc) f t).2.2
  · intro n c hc
    rw [hRD n c hc, hSD n c hc]
    exact hN n hc
  · intro c hc
    simpa only [M, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one] using hN 0 hc
  · intro A' B' hAB c hc
    constructor
    · ext f t
      exact (hAB c hc f t).1.trans ((hval (q 0 c) (hqint 0 hc) f t).2.2.1).symm
    · ext f t
      exact (hAB c hc f t).2.trans ((hval (q 0 c) (hqint 0 hc) f t).2.2.2).symm

end Hilbert16
