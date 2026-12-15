/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import LeanPool.Hilbert16.Proof.Analysis.TwoSidedTaylorBound

/-!
# Smooth exponential initial paths on the nonnegative half-line

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
`lem:dulac`, lines 265–267; `coord/PROOF_ROUTE.md`, Section 2, item 4.
DAG node: `G09A2B3_ExponentialInitialPath`.

This is the initial-path ingredient of the selected Lyapunov–Perron expansion of
the manuscript's invariant-manifold invocation. Smoothness and derivative bounds
refer to the supremum norm on the entire nonnegative half-line.
-/

@[expose] public section

noncomputable section

open Set
open scoped Topology ContDiff

namespace Hilbert16

/-- The exponential initial paths form a smooth bounded-path family at positive
rates, with explicit derivatives of every order and smooth amplitude dependence.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
`lem:dulac`, lines 265–267, expanded by the nine-step agent proof of
`G09A2B3_ExponentialInitialPath`. This is an analytic ingredient of the chosen
invariant-manifold construction, not a theorem quoted verbatim from the manuscript.

`H` and `X` are the existing nonnegative half-line subtype and bounded continuous
function space. The family `E` is total on real rates to allow ordinary calculus;
its formulas, smoothness and uniqueness are asserted only on the open set `Ioi 0`.
No value or regularity at nonpositive rates is required. The statement therefore
does not incorrectly assert uniqueness of arbitrary extensions outside that set.

`iteratedDeriv n E` differentiates the bounded-path-valued family before evaluating
at time `t`. Its norm is the Banach supremum norm, not a pointwise derivative norm.
The order-zero formula uses natural powers, including `0 ^ 0 = 1`. The amplitude
is any real number, and its derivative is a `HasDerivAt` witness in the same space.
All data in the pointwise formulas are explicit; no new path definition is given
an unspecified body. The existential construction is the theorem's conclusion.

Proof:

1. Put U=(0,infinity), H={t:R | 0<=t} and X=BoundedContinuousFunction(H,R), with their existing
Mathlib structures. For n in N and c>0 set q(n,c,t)=(-t)^n*exp(-c*t) and M(n,c)=(n!:R)/c^n. The
path in t is continuous by continuity of powers, multiplication and exp on the half-line subtype.
For t>=0, |q(n,c,t)|=t^n*exp(-c*t). Apply ExponentialTermBound to x=c*t>=0, multiply by the
positive factors n!, exp(-c*t), and (c^n)^(-1), and use (c*t)^n=c^n*t^n and exp(c*t)*exp(-c*t)=1.
This proves |q(n,c,t)|<=M(n,c), including n=0 and t=0. Construct F_n(c) from the actual function
q(n,c,.) using BoundedContinuousFunction.ofNormedAddCommGroup with this continuity proof and
bound. BoundedPathNorm gives ||F_n(c)||<=M(n,c), since M(n,c)>=0. To use ordinary calculus on an
open subset of R, extend F_n by the zero path at c<=0. This extension is concrete and is not
asserted to be continuous there.

2. Set E=F_0 restricted to U. Step 1 gives ||E(c)||<=M(0,c)=1. The half-line contains 0 and
E(c)(0)=exp(0)=1. Apply the forward direction of BoundedPathNorm with the nonnegative constant
||E(c)|| and the reflexive norm bound, then evaluate at zero: 1=|E(c)(0)|<=||E(c)||. Antisymmetry
yields ||E(c)||=1. No supremum need be attained for any higher derivative.

3. Fix n and a time t>=0. The real function u |-> q(n,u,t) is smooth on all R: compose scalar exp
with u |-> -u*t and multiply by the constant (-t)^n. Its first derivative is
(-t)^n*(-t)*exp(-u*t)=q(n+1,u,t), and differentiating once more gives q(n+2,u,t). These identities
follow from the exp derivative, chain rule and constant product rule; natural-power recursion
handles t=0 without division by t. The same identities hold for the shifted scalar function
f(h)=q(n,c+h,t). All claims here concern real scalar functions with t fixed, so no boundedness is
claimed for negative u as a path in t.

4. Fix c>0, n and put d=c/2>0. For every h in [-d,d], c+h>=d. Step 1 and monotonicity of positive
natural powers give |q(n+2,c+h,t)|<=M(n+2,c+h)<=M(n+2,d), uniformly for t>=0. Apply the already
proved TwoSidedTaylorBound to the smooth scalar function f(h)=q(n,c+h,t), with J=R, s=d and
A=M(n+2,d). Its second derivative is exactly the displayed q(n+2,c+h,t) by step 3, so every
hypothesis is verified, including closed endpoints. For |h|<=d it yields
|q(n,c+h,t)-q(n,c,t)-h*q(n+1,c,t)|<=M(n+2,d)*h^2. The coefficient 1, rather than the optional
sharper 1/2, is sufficient. A depends on n,c but not on t or h; this is the uniformity needed on
the noncompact time domain.

5. For |h|<=d, c+h>0, so the actual bounded paths from step 1 have the pointwise values used in
step 4. Their pointwise addition and scalar multiplication give ||F_n(c+h)-F_n(c)-h smul
F_(n+1)(c)||<=M(n+2,d)*h^2 by BoundedPathNorm. Multiply by |h|^(-1). For h!=0 the result is
bounded by M(n+2,d)*|h|, and at h=0 the normalized remainder is zero. This upper bound tends to
zero with h, while the expression is nonnegative. Squeezing on the neighborhood |h|<d and
translating y=c+h proves the full-neighborhood limit in DerivativeRemainderCriterion. Hence
HasDerivAt F_n (F_(n+1)(c)) c for every c in U and every n. DerivativeContinuousAt now proves each
F_n continuous at every positive c, hence ContinuousOn on U. No pointwise-to-uniform
differentiation principle is assumed.

6. Prove by induction on k that for every n, F_n is C^k on U. At k=0 this is step 5 continuity
(contDiffOn_zero). For the successor, step 5 supplies differentiability on U and identifies fderiv
R F_n(c) as the operator h |-> h smul F_(n+1)(c). Indeed HasDerivAt is HasFDerivAt with this
scalar-to-vector operator. By the induction hypothesis F_(n+1) is C^k on U. Apply
ContDiffSmulRight to the constant functional id:R->L[R]R and to F_(n+1); it gives C^k regularity
of c |-> id.smulRight(F_(n+1)(c)), exactly that derivative operator. Equality is needed only on U,
so ContDiffOn congruence applies. ContDiffFiniteSuccessor on the open U concludes C^(k+1) for F_n.
The analytic-order clause of the source theorem is vacuous for the finite natural order k. The
domain U is fixed for all k and n, although the local radius and bounds used to prove
differentiability depend on c and n.

7. Apply ContDiffAllOrders to step 6 to obtain C-infinity regularity of every F_n on U, in
particular E=F_0. Step 5 gives deriv F_n(c)=F_(n+1)(c) on U. Induction on n, using locality of
derivatives on the open U, identifies the nth iterated scalar derivative of F_0 at c>0 with
F_n(c). Thus its value at every t>=0 is (-t)^n*exp(-c*t), and step 1 gives its stated norm bound
n!/c^n. The zeroth order is the function itself and has norm exactly one by step 2. Ordinary
C-infinity is intended, not an additional analytic-order claim.

8. On U times R, the coordinate maps (c,a) |-> a and (c,a) |-> E(c) are smooth by the smooth
coordinate projections and step 7. Pair them and compose with SmoothScalarMultiplication to obtain
joint C-infinity of (c,a) |-> a smul E(c). At fixed c, the increment at a is exactly h smul E(c),
so the derivative remainder is identically zero; DerivativeRemainderCriterion yields HasDerivAt (a
|-> a smul E(c)) E(c) a for every real a. The norm identity in a real normed vector space gives
||a smul E(c)||=|a|*||E(c)||=|a|, including zero and negative a.

9. Two X-valued maps on U having the displayed scalar values agree pointwise in c and then in t by
BoundedContinuousFunction extensionality. This proves uniqueness of E on the positive-rate domain.
The auxiliary extension at c<=0 is only a calculus representation, and uniqueness of arbitrary
extensions outside U is neither used nor asserted. All original conclusions are now proved; no
assertion at rate zero has been added.
-/
theorem exponentialInitialPath :
    let H := Ici (0 : ℝ)
    let X := BoundedContinuousFunction H ℝ
    ∃ E : ℝ → X,
      (∀ c, 0 < c → ∀ t : H, E c t = Real.exp (-c * (t : ℝ))) ∧
      ContDiffOn ℝ ∞ E (Ioi 0) ∧
      (∀ n c, 0 < c → ∀ t : H,
        iteratedDeriv n E c t = (-(t : ℝ)) ^ n * Real.exp (-c * (t : ℝ))) ∧
      (∀ n c, 0 < c → ‖iteratedDeriv n E c‖ ≤ (Nat.factorial n : ℝ) / c ^ n) ∧
      (∀ c, 0 < c → ‖E c‖ = 1) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ z.2 • E z.1) (Ioi 0 ×ˢ univ) ∧
      (∀ c, 0 < c → ∀ a, HasDerivAt (fun b : ℝ ↦ b • E c) (E c) a) ∧
      (∀ c, 0 < c → ∀ a : ℝ, ‖a • E c‖ = |a|) ∧
      (∀ E' : ℝ → X,
        (∀ c, 0 < c → ∀ t : H, E' c t = Real.exp (-c * (t : ℝ))) →
        ∀ c, 0 < c → E' c = E c) := by
  classical
  let H := Ici (0 : ℝ)
  let X := BoundedContinuousFunction H ℝ
  let q : ℕ → ℝ → ℝ → ℝ := fun n c t ↦ (-t) ^ n * Real.exp (-c * t)
  let M : ℕ → ℝ → ℝ := fun n c ↦ (Nat.factorial n : ℝ) / c ^ n
  have hM (n : ℕ) {c : ℝ} (hc : 0 < c) : 0 ≤ M n c := by
    exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg hc.le _)
  -- The exponential series bounds every polynomially weighted path uniformly in time.
  have hqbound (n : ℕ) {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
      ‖q n c t‖ ≤ M n c := by
    have h := Real.pow_div_factorial_le_exp (c * t) (mul_nonneg hc.le ht) n
    have hf : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
    have h' : c ^ n * t ^ n ≤ Real.exp (c * t) * (Nat.factorial n : ℝ) := by
      simpa only [mul_pow] using (div_le_iff₀ hf).mp h
    have he := mul_le_mul_of_nonneg_right h' (Real.exp_pos (-(c * t))).le
    rw [mul_assoc (Real.exp (c * t)), mul_comm (Nat.factorial n : ℝ),
      ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at he
    rw [show ‖q n c t‖ = t ^ n * Real.exp (-c * t) by
      simp [q, norm_mul, Real.norm_eq_abs, abs_of_nonneg ht,
        abs_of_pos (Real.exp_pos _)]]
    apply (le_div_iff₀ (pow_pos hc n)).mpr
    simpa only [neg_mul, mul_neg, mul_assoc, mul_comm, mul_left_comm] using he
  let F : ℕ → ℝ → X := fun n c ↦ if hc : 0 < c then
    BoundedContinuousFunction.ofNormedAddCommGroup (fun t : H ↦ q n c t)
      (by fun_prop) (M n c) (fun t ↦ hqbound n hc t.property)
    else 0
  have hF (n : ℕ) {c : ℝ} (hc : 0 < c) (t : H) : F n c t = q n c t := by
    dsimp only [F]
    rw [dite_eq_left hc]
    rfl
  have hFnorm (n : ℕ) {c : ℝ} (hc : 0 < c) : ‖F n c‖ ≤ M n c := by
    apply (BoundedContinuousFunction.norm_le (hM n hc)).mpr
    intro t
    rw [hF n hc]
    exact hqbound n hc t.property
  have hqD (n : ℕ) (c t : ℝ) :
      HasDerivAt (fun u ↦ q n u t) (q (n + 1) c t) c := by
    convert ((((hasDerivAt_id c).neg.mul_const t).exp).const_mul ((-t) ^ n)) using 1 <;>
      simp [q, pow_succ]
    ring
  -- A positive half-radius keeps one second-derivative bound valid for both signs.
  have hrem (n : ℕ) {c : ℝ} (hc : 0 < c) (h : ℝ) (hh : |h| ≤ c / 2) (t : H) :
      |q n (c + h) t - q n c t - h * q (n + 1) c t| ≤ M (n + 2) (c / 2) * h ^ 2 := by
    let f : ℝ → ℝ := fun u ↦ q n (c + u) t
    have hd (k : ℕ) (u : ℝ) :
        HasDerivAt (fun v ↦ q k (c + v) t) (q (k + 1) (c + u) t) u := by
      simpa only [Function.comp_def, mul_one] using
        (hqD k (c + u) t).comp u ((hasDerivAt_id u).const_add c)
    have hder : deriv f = fun u ↦ q (n + 1) (c + u) t := by
      funext u
      exact (hd n u).deriv
    have hder2 (u : ℝ) : deriv (deriv f) u = q (n + 2) (c + u) t := by
      rw [hder]
      exact (hd (n + 1) u).deriv
    have hTaylor := two_sided_taylor_bound f univ (c / 2) (M (n + 2) (c / 2))
      isOpen_univ (by positivity) (hM _ (by positivity))
      (by dsimp [f, q]; fun_prop) (subset_univ _) (by
        intro u hu
        rw [hder2, ← Real.norm_eq_abs]
        have hcu : c / 2 ≤ c + u := by linarith [hu.1]
        have hpos : 0 < c + u := lt_of_lt_of_le (by positivity) hcu
        exact (hqbound _ hpos t.property).trans
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos (by positivity) _)
            (pow_le_pow_left₀ (by positivity) hcu _))) h hh
    simpa only [hder, f, add_zero] using hTaylor.2
  -- Lift the scalar remainder to the supremum norm before passing to the limit.
  have hFD (n : ℕ) {c : ℝ} (hc : 0 < c) : HasDerivAt (F n) (F (n + 1) c) c := by
    apply hasDerivAt_iff_tendsto.mpr
    apply squeeze_zero'
      (Filter.Eventually.of_forall (fun _ ↦ mul_nonneg (by positivity) (norm_nonneg _)))
      (g := fun y : ℝ ↦ M (n + 2) (c / 2) * ‖y - c‖)
    · filter_upwards [Metric.ball_mem_nhds c (show 0 < c / 2 by positivity)] with y hy
      have hy' : |y - c| ≤ c / 2 := le_of_lt (by simpa [Real.dist_eq] using hy)
      have hypos : 0 < y := by have := (abs_le.mp hy').1; linarith
      have hb : ‖F n y - F n c - (y - c) • F (n + 1) c‖ ≤
          M (n + 2) (c / 2) * (y - c) ^ 2 := by
        apply (BoundedContinuousFunction.norm_le
          (mul_nonneg (hM _ (by positivity)) (sq_nonneg _))).mpr
        intro t
        change ‖F n y t - F n c t - (y - c) * F (n + 1) c t‖ ≤ _
        simpa only [hF n hypos, hF n hc, hF (n + 1) hc, Real.norm_eq_abs,
          add_sub_cancel] using hrem n hc (y - c) hy' t
      calc
        ‖y - c‖⁻¹ * ‖F n y - F n c - (y - c) • F (n + 1) c‖ ≤
            ‖y - c‖⁻¹ * (M (n + 2) (c / 2) * (y - c) ^ 2) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
        _ = M (n + 2) (c / 2) * ‖y - c‖ := by
          rw [Real.norm_eq_abs, ← sq_abs (y - c)]
          by_cases hz : |y - c| = 0
          · simp [hz]
          · field_simp
    · have hlim : Continuous (fun y : ℝ ↦ M (n + 2) (c / 2) * ‖y - c‖) := by
        fun_prop
      simpa using hlim.tendsto c
  -- Bootstrap all jets simultaneously, on the same open positive-rate domain.
  have hC (k : ℕ) : ∀ n, ContDiffOn ℝ k (F n) (Ioi 0) := by
    induction k with
    | zero =>
      intro n
      exact contDiffOn_zero.mpr (fun c hc ↦ (hFD n hc).continuousAt.continuousWithinAt)
    | succ k ih =>
      intro n
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_Ioi]
      refine ⟨fun c hc ↦ (hFD n hc).differentiableAt.differentiableWithinAt, ?_, ?_⟩
      · simp
      · exact ((contDiffOn_const (c := ContinuousLinearMap.id ℝ ℝ)).smulRight
          (ih (n + 1))).congr (fun c hc ↦ (hFD n hc).hasFDerivAt.fderiv)
  have hCinf : ContDiffOn ℝ ∞ (F 0) (Ioi 0) := contDiffOn_infty.mpr (fun k ↦ hC k 0)
  have hiter (n : ℕ) : ∀ c, 0 < c → iteratedDeriv n (F 0) c = F n c := by
    induction n with
    | zero => intro c hc; rfl
    | succ n ih =>
      intro c hc
      rw [iteratedDeriv_succ]
      have heq : iteratedDeriv n (F 0) =ᶠ[𝓝 c] F n := by
        filter_upwards [isOpen_Ioi.mem_nhds hc] with y hy using ih y hy
      exact heq.deriv_eq.trans (hFD n hc).deriv
  have hnorm {c : ℝ} (hc : 0 < c) : ‖F 0 c‖ = 1 := by
    apply le_antisymm
    · simpa [M] using hFnorm 0 hc
    · have hz := (F 0 c).norm_coe_le_norm (⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩ : H)
      simpa [hF 0 hc, q] using hz
  refine ⟨F 0, ?_, hCinf, ?_, ?_, fun c hc ↦ hnorm hc, ?_, ?_, ?_, ?_⟩
  · intro c hc t
    simpa [q] using hF 0 hc t
  · intro n c hc t
    rw [hiter n c hc, hF n hc]
  · intro n c hc
    rw [hiter n c hc]
    exact hFnorm n hc
  · exact contDiffOn_snd.smul (hCinf.comp contDiffOn_fst (fun z hz ↦ hz.1))
  · intro c hc a
    simpa using (hasDerivAt_id a).smul_const (F 0 c)
  · intro c hc a
    rw [norm_smul, hnorm hc, mul_one, Real.norm_eq_abs]
  · intro E' hE' c hc
    ext t
    rw [hE' c hc t, hF 0 hc]
    simp [q]

end Hilbert16
