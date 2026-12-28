/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.ProjIcc
public import LeanPool.Hilbert16.Proof.Analysis.ContinuousEndpointUniqueness
public import LeanPool.Hilbert16.Proof.Analysis.SmoothMixedVariations

/-!
# Logarithmic variation of a saddle passage with moving initial time

Source: `coord/PROOF_ROUTE.md`, Section 2, item 4, expanding the corrected forward passage
argument in `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 265–267.
DAG node: `G09C_MovingInitialLogVariation`.

The supplied positive family starts at `X s s = 1`. Observation time stays fixed in the
initial-time partial derivative. The theorem retains the resulting diagonal boundary term
and uses only proper interval integrals at positive times. It is a calculus lemma for a
supplied smooth family; existence and uniform estimates are separate obligations.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace Hilbert16

private theorem linear_scalar_ode_solution
    (Z B : ℝ → ℝ) (s b y : ℝ) (hsb : s ≤ b) (hy : y ∈ Icc s b)
    (hZ : ContinuousOn Z (Icc s b)) (hB : ContinuousOn B (Icc s b))
    (hODE : ∀ r ∈ Icc s b, HasDerivAt Z (B r * Z r) r) :
    Z y = Z s * Real.exp (∫ r in s..y, B r) := by
  let C : ℝ → ℝ := IccExtend hsb (fun t : Icc s b ↦ B t)
  have hC : Continuous C := hB.domRestrict.Icc_extend'
  have hCe (r : ℝ) (hr : r ∈ Icc s b) : C r = B r :=
    IccExtend_of_mem hsb _ hr
  let H : ℝ → ℝ := fun r ↦ ∫ t in s..r, C t
  have hH (r : ℝ) : HasDerivAt H (C r) r :=
    intervalIntegral.integral_hasDerivAt_right (hC.intervalIntegrable s r)
      hC.aestronglyMeasurable.stronglyMeasurableAtFilter hC.continuousAt
  have hHcont : Continuous H := continuous_iff_continuousAt.mpr
    (fun r ↦ (hH r).continuousAt)
  let Q : ℝ → ℝ := fun r ↦ Z r * Real.exp (-H r)
  have hQc : ContinuousOn Q (Icc s y) :=
    (hZ.mono (fun _ (hr : _ ∈ Icc s y) ↦ ⟨hr.1, hr.2.trans hy.2⟩)).mul
      (hHcont.neg.rexp.continuousOn)
  have hQd : ∀ r ∈ Ioo s y, HasDerivAt Q 0 r := by
    intro r hr
    have hr1 : r ∈ Icc s b := ⟨hr.1.le, hr.2.le.trans hy.2⟩
    have h := (hODE r hr1).mul ((hH r).neg.exp)
    convert h using 1
    rw [hCe r hr1]
    ring
  have hconst := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1 hQc hQd
    (intervalIntegrable_const)
  have hH0 : H s = 0 := by simp [H]
  have hQe : Q y = Z s := by
    simp only [intervalIntegral.integral_zero, Q, hH0, neg_zero, Real.exp_zero,
      mul_one] at hconst
    exact sub_eq_zero.mp hconst.symm
  have hHe : H y = ∫ r in s..y, B r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hy.1] at hr
    exact hCe r ⟨hr.1, hr.2.trans hy.2⟩
  have hh := congrArg (fun z : ℝ ↦ z * Real.exp (H y)) hQe
  dsimp only [Q] at hh
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one,
    hHe] at hh
  exact hh

private theorem movingLogDiagonalAndOde
    (nu : ℝ) (Ω : Set (ℝ × ℝ)) (hΩ : IsOpen Ω)
    (E : ℝ → ℝ → ℝ)
    (hE : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ E z.1 z.2) Ω)
    (J : Set ℝ) (hJ : IsOpen J) (hJsub : J ⊆ Ioo (0 : ℝ) 1)
    (U : Set (ℝ × ℝ)) (hU : IsOpen U)
    (hpassage : {z : ℝ × ℝ | z.1 ∈ J ∧ z.2 ∈ Icc z.1 1} ⊆ U)
    (X : ℝ → ℝ → ℝ)
    (hX : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ X z.1 z.2) U)
    (hdata : ∀ z ∈ U,
      0 < z.2 ∧ 0 < X z.1 z.2 ∧ (X z.1 z.2, z.2) ∈ Ω ∧
        HasDerivAt (X z.1) (X z.1 z.2 * (-nu + E (X z.1 z.2) z.2) / z.2) z.2)
    (hdiag : ∀ s ∈ J, X s s = 1)
    (hL : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ Real.log (X z.1 z.2)) U)
    (hLy : ∀ s y : ℝ, (s,y) ∈ U →
      HasDerivAt (fun t ↦ Real.log (X s t)) ((-nu + E (X s y) y) / y) y) :
    let L : ℝ → ℝ → ℝ := fun s y ↦ Real.log (X s y)
    let Z : ℝ → ℝ → ℝ := fun s y ↦ s * deriv (fun r ↦ L r y) s
    let B : ℝ → ℝ → ℝ := fun s y ↦ X s y * deriv (fun x ↦ E x y) (X s y) / y
    (∀ s ∈ J, Z s s = nu - E 1 s) ∧
      ∀ s y : ℝ, (s,y) ∈ U → HasDerivAt (Z s) (B s y * Z s y) y := by
  let L : ℝ → ℝ → ℝ := fun s y ↦ Real.log (X s y)
  let Z : ℝ → ℝ → ℝ := fun s y ↦ s * deriv (fun r ↦ L r y) s
  let B : ℝ → ℝ → ℝ := fun s y ↦ X s y * deriv (fun x ↦ E x y) (X s y) / y
  have hZdiag (s : ℝ) (hs : s ∈ J) : Z s s = nu - E 1 s := by
    have hss : (s,s) ∈ U := hpassage ⟨hs, le_rfl, (hJsub hs).2.le⟩
    let T := fderiv ℝ (fun z : ℝ × ℝ ↦ L z.1 z.2) (s,s)
    have hT : HasFDerivAt (fun z : ℝ × ℝ ↦ L z.1 z.2) T (s,s) :=
      ((hL.contDiffAt (hU.mem_nhds hss)).differentiableAt (by simp)).hasFDerivAt
    have hd := hT.comp_hasDerivAt (f := fun r : ℝ ↦ (r,r)) s
      ((hasDerivAt_id s).prodMk (hasDerivAt_id s))
    have heq : (fun r ↦ L r r) =ᶠ[nhds s] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [hJ.mem_nhds hs] with r hr
      simp [L, hdiag r hr]
    have hd0 : T (1,1) = 0 :=
      (hd.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_const s 0)
    have h1 : T (1,0) = deriv (fun r ↦ L r s) s :=
      (hT.comp_hasDerivAt (f := fun r : ℝ ↦ (r,s)) s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s s))).deriv.symm
    have h2 : T (0,1) = (-nu + E 1 s) / s := by
      have hy := (hT.comp_hasDerivAt (f := fun r : ℝ ↦ (s,r)) s
        ((hasDerivAt_const s s).prodMk (hasDerivAt_id s))).unique (hLy s s hss)
      simpa only [hdiag s hs] using hy
    have ht := T.map_add (1,0) (0,1)
    have ht' : deriv (fun r ↦ L r s) s + (-nu + E 1 s) / s = 0 := by
      simpa only [Prod.mk_add_mk, add_zero, zero_add, hd0, h1, h2] using ht.symm
    dsimp [Z]
    have hs0 := (hJsub hs).1.ne'
    field_simp [hs0] at ht'
    linarith
  have hZode (s y : ℝ) (hsy : (s,y) ∈ U) : HasDerivAt (Z s) (B s y * Z s y) y := by
    obtain ⟨V, W, hV, hW, hsV, hyW, hVW⟩ := isOpen_prod_iff.mp hU s y hsy
    have hxs0 := ((hX.contDiffAt (hU.mem_nhds hsy)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
    have hxs : HasDerivAt (fun r ↦ X r y) (deriv (fun r ↦ X r y) s) s :=
      hxs0.deriv ▸ hxs0
    have hex0 := ((hE.contDiffAt (hΩ.mem_nhds (hdata (s,y) hsy).2.2.1)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt (X s y)
        ((hasDerivAt_id (X s y)).prodMk (hasDerivAt_const (X s y) y))
    have hex : HasDerivAt (fun x ↦ E x y) (deriv (fun x ↦ E x y) (X s y)) (X s y) :=
      hex0.deriv ▸ hex0
    let g : ℝ → ℝ → ℝ := fun s y ↦ (-nu + E (X s y) y) / y
    have hg : HasDerivAt (fun r ↦ g r y)
        (deriv (fun x ↦ E x y) (X s y) * deriv (fun r ↦ X r y) s / y) s :=
      ((hex.comp s hxs).const_add (-nu)).div_const y
    have hm := smoothTimeParameterDerivative V W hV hW L g (hL.mono hVW)
      (fun r hr t ht ↦ hLy r t (hVW ⟨hr,ht⟩)) s hsV y hyW _ hg.hasFDerivAt
    have hm1 := hm.clm_apply (hasDerivAt_const y (1 : ℝ))
    have hm' : HasDerivAt (fun t ↦ deriv (fun r ↦ L r t) s)
        (deriv (fun x ↦ E x y) (X s y) * deriv (fun r ↦ X r y) s / y) y := by
      simpa using hm1
    have hxL : deriv (fun r ↦ X r y) s = X s y * deriv (fun r ↦ L r y) s := by
      have hh := (hxs.log (hdata (s,y) hsy).2.1.ne').deriv
      change deriv (fun r ↦ L r y) s = deriv (fun r ↦ X r y) s / X s y at hh
      rw [hh]
      field_simp [(hdata (s,y) hsy).2.1.ne']
    convert hm'.const_mul s using 1
    dsimp [B,Z]
    rw [hxL]
    ring
  exact ⟨hZdiag, hZode⟩

/-- Exact logarithmic and variational identities for a positive moving-initial passage.

Source: `coord/PROOF_ROUTE.md`, Section 2, item 4; manuscript §2.4, lines 265–267,
with the authorized correction to the forward Dulac direction.
DAG node: `G09C_MovingInitialLogVariation`.

The coordinates of `Ω` are `(x,y)` and those of `U` are `(s,y)`. The open initial set `J`
is contained in `(0,1)`; take `J = Ioo 0 1` for the global version or a smaller open interval
for a local family. Connectedness of `J` is unnecessary because the argument is local in `s`.
The supplied domain `U` contains every full closed passage over `J`, so the ordinary
initial-time derivative is meaningful even on the diagonal `y = s`. No global smoothness
of the total extensions of `E` or `X` is assumed.

`Z s y` differentiates `log (X r y)` in `r` at `r = s`, holding `y` fixed.
`B` and `I` use the actual error function and actual family. These are local lets, not
new abstract objects. The derivative conclusion for `I` asserts `HasDerivAt` as well as
identities using `deriv`, so a default derivative of a nondifferentiable function cannot
satisfy the intended interface. The last clause gives uniqueness against continuous
competing trajectories with the same initial condition and the ODE on the interval interior.
It implies agreement of overlapping local families; smoothness transfers their derivatives.
No sign of `nu` or `Z`, estimate uniform as `s` tends to zero, or value at `s = 0` is required.

Proof, following the eight steps of the DAG:

1. Localize on the positive smooth domain and take the logarithm. Fix a reference s0 in (0,1).
Its closed passage {s0} times [s0,1] is compact and lies in the open domain where X is positive
and solves the ODE. A finite rectangle cover gives an open initial interval J about s0 and a
positive-time neighborhood of all nearby passages, including both sides of their diagonals and
their exits at y=1. In a local formulation start with this J and domain. Positivity and
smoothness make L=log X jointly smooth there (the usual smooth composition rule for log away
from zero). Apply the logarithm derivative to the y slice and cancel the nonzero X:
L_y=(-nu+E(X,y))/y. Applying the same logarithm derivative to the s slice gives L_s=X_s/X, hence
X_s=X*Z/s whenever s>0. All these are identities of germs on an open domain, not merely
one-sided derivatives on the triangle.

2. Recover the logarithmic exit by a primitive. For fixed s in J, the function
H_s(y)=L(s,y)+nu*log y has derivative E(X(s,y),y)/y on the positive passage: the terms -nu/y and
nu/y cancel. The derivative is continuous on [s,1] and hence interval integrable. Apply the
interior-derivative fundamental theorem of calculus to H_s on [s,1]. Since L(s,s)=log 1=0 and
log 1=0, the result is I(s)=L(s,1)-nu*log s. This proves the requested exit identity without
splitting integrals of 1/y. Exponentiation, exp(log X)=X for X>0, exp(a+b)=exp(a)*exp(b), and
the positive-base real-power formula give X(s,1)=s^nu*exp I(s). The same exit identity on all of
J already shows I is smooth there.

3. Differentiate the diagonal with its moving observation point. The diagonal curve r mapped to
(r,r) has derivative (1,1). Apply the curve chain rule to L composed with this curve. Since
L(r,r)=0 on J, 0=L_s(s,s)+L_y(s,s). Substituting X(s,s)=1 into step 1 gives
L_y(s,s)=(-nu+E(1,s))/s. Multiply by s to obtain Z(s,s)=nu-E(1,s). The derivative here is the
derivative of the diagonal composite; it is not the fixed-y partial derivative used to define Z.
This distinction accounts for the entire boundary term.

4. Commute the mixed derivatives to obtain the scalar variational equation. Around each point
choose an open product rectangle contained in the smooth domain. Apply
G09D_SmoothMixedVariations with parameter s, time y, f(s,y)=L(s,y), and
g(s,y)=(-nu+E(X(s,y),y))/y. Its hypotheses hold by step 1; at fixed y the derivative of g in s
is E_x(X(s,y),y)*X_s(s,y)/y, since nu and y are constant. Evaluating the resulting derivative of
D_s L on the scalar direction 1 yields partial_y L_s=E_x*X_s/y. Now s is constant in y
differentiation, so partial_y Z=s*E_x*X_s/y=(X*E_x/y)*Z=B*Z by step 1. Smoothness makes B, Z,
and B*Z continuous throughout every closed passage. The open rectangle argument also supplies
the ordinary derivative at y=s and y=1.

5. Justify the primitive of the coefficient with no unstated measurability premise. Fix s and
restrict the continuous function r mapped to B(s,r) to [s,1]. Extend it to all real r by
Bhat(r)=B(s,min(1,max(s,r))), equivalently by the continuous closed-interval projection. This is
globally continuous, agrees with B on [s,1], and is interval integrable on every finite
interval. Its global continuity also supplies strong measurability at every neighborhood filter.
Consequently the primitive H(y)=integral_s^y Bhat(r) dr has ordinary derivative Bhat(y)
everywhere by the exact FTC-1 leaf, and in particular is continuous. For y in [s,1],
H(y)=integral_s^y B(s,r) dr, H(s)=0, and Hprime(y)=B(s,y). Clamping is only a device for
applying the library theorem; it changes none of the passage integrals.

6. Solve the scalar equation by an integrating factor without dividing by Z. Set
Q(y)=Z(s,y)*exp(-H(y)) on [s,1], with H from step 5. The product and exponential chain rules
together with step 4 give Qprime=(B*Z)*exp(-H)-Z*B*exp(-H)=0. Q is continuous on every closed
subinterval [s,y]. Apply FTC-2 there with the zero integrand to get Q(y)-Q(s)=0; the case y=s
follows directly. Since H(s)=0, Q(s)=Z(s,s)=nu-E(1,s). Multiplying by exp H(y), whose product
with exp(-H(y)) is 1, proves Z(s,y)=(nu-E(1,s))*exp(integral_s^y B(s,r) dr). This argument
remains valid when the initial factor is zero or negative; no logarithm or reciprocal of Z is
taken.

7. Integrate the variational equation and differentiate the smooth exit identity. The continuous
integrand B(s,y)*Z(s,y) is interval integrable on [s,1]. Integrating step 4 gives integral_s^1
BZ dy=Z(s,1)-Z(s,s). Independently, step 2 identifies the originally defined I with the smooth
function L(s,1)-nu*log s on the open interval J, so its ordinary derivative exists and
s*Iprime(s)=s*L_s(s,1)-nu=Z(s,1)-nu. Combine the two equations and step 3 to obtain
s*Iprime(s)=-E(1,s)+integral_s^1 BZ dy. Substituting B=X*E_x/y and rearranging scalar products
gives exactly the displayed moving-limit formula. Thus neither differentiating an unproved
improper integral nor assuming differentiation under the moving integral is needed. The negative
sign and the factor s follow directly from the diagonal computation.

8. Check consistency of local families by uniqueness. All preceding steps are local in s and
require a family only around a compact reference passage. For two such families with the same E
and nu, fix any common initial s. Lift each scalar solution to the plane curve y mapped to
(y,X(s,y)). On the open positive-time state domain where E is smooth these are solutions of the
same smooth autonomous field V(y,x)=(1,x*(-nu+E(x,y))/y), starting at (s,1). Apply
G09D_ContinuousEndpointUniqueness on [s,1], or any common shorter interval, to identify the
curves. Doing so for every initial s in the overlap identifies their smooth germs at the
interior points s<y<1; their derivatives extend continuously to y=s and y=1, so Z agrees there
as well. Their integrals I and all displayed identities therefore agree on the overlap. No
extension to s=0, passage existence, or uniform estimate has been claimed.

For the final uniqueness clause, the comparison curve need not be positive: its graph in
`Ω` and positive observation time suffice for the smooth autonomous lift used in step 8.
For smooth `I`, use the exit identity on the open set `J` from step 2. For its `HasDerivAt`
conclusion, use step 7 and divide by `s`, which is positive by `hJsub`.

Edge checks: if `E = 0`, then `X s y = (s/y)^nu`, `Z = nu`, and `I = 0`.
For `E = a` constant, `Z = nu-a` and `I = -a*log s`, permitting both zero and negative `Z`.
For `E x y = a*y`, `Z s y = nu-a*s` and `I s = a*(1-s)`, confirming the term `-E 1 s`.
At `y = s` the coefficient integral is zero. The empty initial set gives vacuous pointwise
conclusions. All asserted integrals are proper because `0 < s < 1`.
-/
theorem movingInitialLogVariation
    (nu : ℝ) (Ω : Set (ℝ × ℝ)) (hΩ : IsOpen Ω)
    (E : ℝ → ℝ → ℝ)
    (hE : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ E z.1 z.2) Ω)
    (J : Set ℝ) (hJ : IsOpen J) (hJsub : J ⊆ Ioo (0 : ℝ) 1)
    (U : Set (ℝ × ℝ)) (hU : IsOpen U)
    (hpassage : {z : ℝ × ℝ | z.1 ∈ J ∧ z.2 ∈ Icc z.1 1} ⊆ U)
    (X : ℝ → ℝ → ℝ)
    (hX : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ X z.1 z.2) U)
    (hdata : ∀ z ∈ U,
      0 < z.2 ∧ 0 < X z.1 z.2 ∧ (X z.1 z.2, z.2) ∈ Ω ∧
        HasDerivAt (X z.1) (X z.1 z.2 * (-nu + E (X z.1 z.2) z.2) / z.2) z.2)
    (hdiag : ∀ s ∈ J, X s s = 1) :
    let Z : ℝ → ℝ → ℝ := fun s y ↦ s * deriv (fun r ↦ Real.log (X r y)) s
    let B : ℝ → ℝ → ℝ :=
      fun s y ↦ X s y * deriv (fun x ↦ E x y) (X s y) / y
    let I : ℝ → ℝ := fun s ↦ ∫ y in s..1, E (X s y) y / y
    ContDiffOn ℝ ∞ I J ∧
      ∀ s ∈ J,
        Z s s = nu - E 1 s ∧
        (∀ y ∈ Icc s 1,
          HasDerivAt (Z s) (B s y * Z s y) y ∧
            Z s y = (nu - E 1 s) * Real.exp (∫ r in s..y, B s r)) ∧
        Real.log (X s 1) = nu * Real.log s + I s ∧
        X s 1 = s ^ nu * Real.exp (I s) ∧
        HasDerivAt I ((Z s 1 - nu) / s) s ∧
        s * deriv I s = -E 1 s +
          ∫ y in s..1, X s y * deriv (fun x ↦ E x y) (X s y) * Z s y / y ∧
        s * deriv I s = Z s 1 - nu ∧
        (∀ z : ℝ → ℝ, ContinuousOn z (Icc s 1) → z s = 1 →
          (∀ y ∈ Icc s 1, (z y, y) ∈ Ω) →
          (∀ y ∈ Ioo s 1, HasDerivAt z (z y * (-nu + E (z y) y) / y) y) →
          EqOn z (X s) (Icc s 1)) := by
  let L : ℝ → ℝ → ℝ := fun s y ↦ Real.log (X s y)
  let Z : ℝ → ℝ → ℝ := fun s y ↦ s * deriv (fun r ↦ L r y) s
  let B : ℝ → ℝ → ℝ := fun s y ↦ X s y * deriv (fun x ↦ E x y) (X s y) / y
  let I : ℝ → ℝ := fun s ↦ ∫ y in s..1, E (X s y) y / y
  change ContDiffOn ℝ ∞ I J ∧ _
  have hL : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ L z.1 z.2) U :=
    hX.log (fun z hz ↦ (hdata z hz).2.1.ne')
  have hLs (s y : ℝ) (hsy : (s,y) ∈ U) :
      HasDerivAt (fun r ↦ L r y) (deriv (fun r ↦ L r y) s) s := by
    have h := ((hL.contDiffAt (hU.mem_nhds hsy)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
    exact h.deriv ▸ h
  have hLy (s y : ℝ) (hsy : (s,y) ∈ U) :
      HasDerivAt (L s) ((-nu + E (X s y) y) / y) y := by
    have h := (hdata (s,y) hsy).2.2.2.log (hdata (s,y) hsy).2.1.ne'
    convert h using 1
    field_simp [(hdata (s,y) hsy).2.1.ne']
  have hvariation : (∀ s ∈ J, Z s s = nu - E 1 s) ∧
      (∀ s y : ℝ, (s,y) ∈ U → HasDerivAt (Z s) (B s y * Z s y) y) :=
    movingLogDiagonalAndOde nu Ω hΩ E hE J hJ hJsub U hU hpassage X hX hdata hdiag hL hLy
  obtain ⟨hZdiag, hZode⟩ := hvariation
  have hcx (s : ℝ) (hs : s ∈ J) : ContinuousOn (X s) (Icc s 1) :=
    hX.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy ↦ hpassage ⟨hs,hy⟩)
  have hcl (s : ℝ) (hs : s ∈ J) : ContinuousOn (L s) (Icc s 1) :=
    hL.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy ↦ hpassage ⟨hs,hy⟩)
  have hcf (s : ℝ) (hs : s ∈ J) :
      ContinuousOn (fun y ↦ E (X s y) y / y) (Icc s 1) :=
    (hE.continuousOn.comp ((hcx s hs).prodMk continuousOn_id)
      (fun y (hy : y ∈ Icc s 1) ↦ (hdata (s, y) (hpassage ⟨hs, hy⟩)).2.2.1)).div continuousOn_id
      (fun _ (hy : _ ∈ Icc s 1) ↦ (lt_of_lt_of_le (hJsub hs).1 hy.1).ne')
  have hlog (s : ℝ) (hs : s ∈ J) : L s 1 = nu * Real.log s + I s := by
    have hc : ContinuousOn (fun y ↦ L s y + nu * Real.log y) (Icc s 1) :=
      (hcl s hs).add ((continuousOn_id.log
        (fun _ (hy : _ ∈ Icc s 1) ↦ (lt_of_lt_of_le (hJsub hs).1 hy.1).ne')).const_mul nu)
    have hh : ∀ y ∈ Ioo s 1, HasDerivAt (fun y ↦ L s y + nu * Real.log y)
        (E (X s y) y / y) y := by
      intro y hy
      convert (hLy s y (hpassage ⟨hs,hy.1.le,hy.2.le⟩)).add
        ((Real.hasDerivAt_log (lt_trans (hJsub hs).1 hy.1).ne').const_mul nu) using 1
      ring
    have hh' := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hJsub hs).2.le hc hh
      ((hcf s hs).intervalIntegrable_of_Icc (hJsub hs).2.le)
    change I s = _ at hh'
    have hls : L s s = 0 := by simp [L, hdiag s hs]
    simp only [Real.log_one, mul_zero, add_zero, hls, zero_add] at hh'
    linarith
  have hIeq (s : ℝ) (hs : s ∈ J) : I s = L s 1 - nu * Real.log s := by
    linarith [hlog s hs]
  have hIsmooth : ContDiffOn ℝ ∞ I J := by
    have hlex : ContDiffOn ℝ ∞ (fun s ↦ L s 1) J :=
      hL.comp (contDiffOn_id.prodMk contDiffOn_const)
        (fun s hs ↦ hpassage ⟨hs,(hJsub hs).2.le,le_rfl⟩)
    exact (hlex.sub (contDiffOn_const.mul (contDiffOn_id.log (fun _ hs ↦ (hJsub hs).1.ne')))).congr
      hIeq
  refine ⟨hIsmooth, ?_⟩
  intro s hs
  have hs0 := (hJsub hs).1.ne'
  have hsp (y : ℝ) (hy : y ∈ Icc s 1) : (s,y) ∈ U := hpassage ⟨hs,hy⟩
  have hcz : ContinuousOn (Z s) (Icc s 1) :=
    fun y hy ↦ (hZode s y (hsp y hy)).continuousAt.continuousWithinAt
  have hcb : ContinuousOn (B s) (Icc s 1) := by
    have hcF := (hE.fderiv_of_isOpen hΩ (m := 0) (by simp)).continuousOn
    have hmap : MapsTo (fun y ↦ (X s y,y)) (Icc s 1) Ω :=
      fun y hy ↦ (hdata (s,y) (hsp y hy)).2.2.1
    have hcE := (hcF.clm_apply (continuousOn_const (c := (1,0)))).comp
      ((hcx s hs).prodMk continuousOn_id) hmap
    have hce : ContinuousOn (fun y ↦ deriv (fun x ↦ E x y) (X s y)) (Icc s 1) := by
      apply hcE.congr
      intro y hy
      exact (((hE.contDiffAt (hΩ.mem_nhds (hmap hy))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt (X s y)
          ((hasDerivAt_id (X s y)).prodMk (hasDerivAt_const (X s y) y))).deriv
    exact ((hcx s hs).mul hce).div continuousOn_id
      (fun y hy ↦ (hdata (s,y) (hsp y hy)).1.ne')
  have hexp (y : ℝ) (hy : y ∈ Icc s 1) :
      Z s y = (nu - E 1 s) * Real.exp (∫ r in s..y, B s r) := by
    rw [linear_scalar_ode_solution (Z s) (B s) s 1 y (hJsub hs).2.le hy hcz hcb
      (fun r hr ↦ hZode s r (hsp r hr)), hZdiag s hs]
  have hIder : HasDerivAt I ((Z s 1 - nu) / s) s := by
    have h := (hLs s 1 (hsp 1 ⟨(hJsub hs).2.le,le_rfl⟩)).sub
      ((Real.hasDerivAt_log hs0).const_mul nu)
    have heq : I =ᶠ[nhds s] (fun r ↦ L r 1 - nu * Real.log r) := by
      filter_upwards [hJ.mem_nhds hs] with r hr using hIeq r hr
    convert h.congr_of_eventuallyEq heq using 1
    dsimp [Z]
    field_simp [hs0]
  have hId : s * deriv I s = Z s 1 - nu := by rw [hIder.deriv]; field_simp
  have hBZ : (∫ y in s..1, B s y * Z s y) = Z s 1 - Z s s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hJsub hs).2.le hcz
      (fun y hy ↦ hZode s y (hsp y ⟨hy.1.le,hy.2.le⟩))
      ((hcb.mul hcz).intervalIntegrable_of_Icc (hJsub hs).2.le)
  have hmove : s * deriv I s = -E 1 s +
      ∫ y in s..1, X s y * deriv (fun x ↦ E x y) (X s y) * Z s y / y := by
    have heq : (∫ y in s..1, B s y * Z s y) =
        ∫ y in s..1, X s y * deriv (fun x ↦ E x y) (X s y) * Z s y / y := by
      apply intervalIntegral.integral_congr
      intro y _
      dsimp [B]
      ring
    rw [← heq, hBZ, hZdiag s hs, hId]
    ring
  refine ⟨hZdiag s hs, fun y hy ↦ ⟨hZode s y (hsp y hy), hexp y hy⟩,
    hlog s hs, ?_, hIder, hmove, hId, ?_⟩
  · have hdpos := (hdata (s,1) (hsp 1 ⟨(hJsub hs).2.le,le_rfl⟩)).2.1
    rw [Real.rpow_def_of_pos (hJsub hs).1, ← Real.exp_add, mul_comm (Real.log s) nu,
      ← hlog s hs]
    exact (Real.exp_log hdpos).symm
  · intro z hzc hzs hzΩ hzode
    let O : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ (q.2,q.1) ∈ Ω}
    let F : (ℝ × ℝ) → (ℝ × ℝ) := fun q ↦ (1, q.2 * (-nu + E q.2 q.1) / q.1)
    have hO : IsOpen O :=
      (isOpen_Ioi.preimage continuous_fst).inter
        (hΩ.preimage (continuous_snd.prodMk continuous_fst))
    have heO : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ E q.2 q.1) O :=
      hE.comp (contDiffOn_snd.prodMk contDiffOn_fst) (fun _ hq ↦ hq.2)
    have hF : ContDiffOn ℝ 1 F O := by
      apply ContDiffOn.of_le (n := ∞) _ (by simp)
      exact contDiffOn_const.prodMk
        ((contDiffOn_snd.mul (contDiffOn_const.add heO)).div contDiffOn_fst
          (fun _ hq ↦ hq.1.ne'))
    have hZc : ContinuousOn (fun t ↦ (t,z t)) (Icc s 1) := continuousOn_id.prodMk hzc
    have hXc : ContinuousOn (fun t ↦ (t,X s t)) (Icc s 1) :=
      continuousOn_id.prodMk (hcx s hs)
    have hzm : MapsTo (fun t ↦ (t,z t)) (Icc s 1) O :=
      fun t ht ↦ ⟨lt_of_lt_of_le (hJsub hs).1 ht.1, hzΩ t ht⟩
    have hxm : MapsTo (fun t ↦ (t,X s t)) (Icc s 1) O :=
      fun t ht ↦ ⟨lt_of_lt_of_le (hJsub hs).1 ht.1, (hdata (s,t) (hsp t ht)).2.2.1⟩
    have hzo : ∀ t ∈ interior (Icc s 1), HasDerivAt (fun t ↦ (t,z t)) (F (t,z t)) t := by
      intro t ht
      rw [interior_Icc] at ht
      exact (hasDerivAt_id t).prodMk (hzode t ht)
    have hxo : ∀ t ∈ interior (Icc s 1),
        HasDerivAt (fun t ↦ (t,X s t)) (F (t,X s t)) t := by
      intro t ht
      have ht' : t ∈ Icc s 1 := interior_subset ht
      exact (hasDerivAt_id t).prodMk (hdata (s,t) (hsp t ht')).2.2.2
    have heq := continuousEndpointUniqueness O F hO hF (Icc s 1) (ordConnected_Icc)
      s ⟨le_rfl,(hJsub hs).2.le⟩ (fun t ↦ (t,z t)) (fun t ↦ (t,X s t))
      hZc hXc hzm hxm hzo hxo (by rw [hzs, hdiag s hs])
    intro t ht
    exact congrArg Prod.snd (heq ht)

end Hilbert16
