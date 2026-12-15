/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Smooth dependence of uniformly contracting fixed points

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4,
proof of `lem:dulac`, lines 265–267; `coord/PROOF_ROUTE.md`, Section 2, item 4.
DAG node: `G09A2C_SmoothContractionFixedPoint`.

This is an agent expansion of the parameter-dependent stable/unstable manifold step.
The manuscript invokes invariant manifolds but does not prove this fixed-point lemma.
The parent `G09A2_ParametricInvariantGraphs` applies it to the Banach-valued
Lyapunov–Perron operator. All analytic inputs below are existing Mathlib results.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace Hilbert16

/-- A smooth family of global uniform contractions has a single smooth fixed-point selector,
with a norm bound, invertible state residual derivative and the implicit derivative formula.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4,
proof of `lem:dulac`, lines 265–267; `coord/PROOF_ROUTE.md`, Section 2, item 4.
The following seven-step proof is the agent expansion recorded in
`G09A2C_SmoothContractionFixedPoint`; it is to be formalized in stage 3.

Both spaces may be infinite-dimensional or zero. The open parameter set may be empty.
The Lipschitz bound holds on the whole complete state space, and `q=0` is allowed.
No regularity of a fixed-point selector is assumed. The existential `f` is one total function;
its values outside `P` are unrestricted and no assertion concerns boundary points outside `P`.
Every total extension of its restriction to `P` has the same local properties on `P`.
The one conclusion `ContDiffOn ℝ ∞ f P` supplies all finite derivative orders on the same set.

`Dx` and `Dp` are only local names for Mathlib's actual Fréchet derivatives of the two slices.
The `IsInvertible` clause ensures that `ContinuousLinearMap.inverse` in the final formula
is the true two-sided inverse. Composition places that inverse on the left of `Dp`.
No custom smoothness, contraction, derivative or fixed-point type is introduced.

Proof:

1. Choose the actual contraction fixed point on the entire open parameter set. Regard q as K:ℝ≥0
   using 0≤q. For p∈P, the given norm-difference bound is LipschitzWith K for Phi_p:x↦Phi(p,x);
   together with q<1 this is ContractingWith K Phi_p. E is complete and nonempty because it
   contains zero. Use the existing fixedPoint Phi_p h_p and the existence leaf to obtain
   Phi(p,f(p))=f(p). Define the total function f by this choice for p∈P and by zero for p∉P.
   This uses only classical choice of supplied contraction data, not a postponed existence
   hypothesis. If z is any other fixed point, apply the residual estimate with test point z and
   fixed point f(p): ||z-f(p)||≤||z-Phi(p,z)||/(1-q)=0. Thus z=f(p), proving uniqueness
   independently of the choice of h_p. Empty P is allowed: f=0 has all required conclusions
   vacuously. Inputs: M_G09D_ContractionFixedPointExists, M_G09D_ContractionResidualEstimate.

2. Derive the quantitative norm bound. For every p∈P, apply the residual estimate to Phi_p, test
   point 0 and fixed point f(p). Since dist(0,f(p))=||f(p)|| and dist(0,Phi(p,0))=||Phi(p,0)||,
   obtain ||f(p)||≤||Phi(p,0)||/(1-q). The denominator is positive. In particular Phi(p,0)=0
   implies f(p)=0. No estimate on Phi outside P is used. Inputs:
   M_G09D_ContractionResidualEstimate.

3. Identify the state derivative and bound it strictly below one. Fix p∈P and x∈E. The product
   P×E is open, so the joint ContDiffOn hypothesis gives ContDiffAt ℝ ∞ Phi at u=(p,x), hence a
   joint Fréchet derivative L=D Phi(u). Write A=L∘inr: E→L[ℝ]E and H=L∘inl: Q→L[ℝ]E. The affine
   slice y↦(p,y) has derivative inr; the chain rule identifies the derivative of Phi_p at x with
   A. Apply the derivative-norm leaf to that derivative and the same global Lipschitz constant
   K. This gives ||A||≤q<1. Similarly H is the parameter derivative of p′↦Phi(p′,x) at p. These
   identifications do not require any differentiability or continuity of f. Inputs:
   M_G09A2C_DerivativeNormOfLipschitz.

4. Obtain the exact invertibility predicate for the residual. Define the total residual
   R(p,x)=x-Phi(p,x). It is C∞ on P×E by the projection and subtraction rules. At every u=(p,x)
   with p∈P, its derivative satisfies D R(u)∘inr=Id-A=:B and D R(u)∘inl=-H. Apply the Neumann
   leaf to A from step 3 to obtain a unit b of End(E) whose value is B. Let S be the value of b
   inverse. The unit identities say B∘S=Id and S∘B=Id. Because both are already continuous
   linear maps, these identities explicitly bundle B as a continuous linear equivalence with
   inverse S: the equivalence laws are exactly the two identities and continuity is inherited
   from the maps. Consequently B.IsInvertible by its definition (or
   ContinuousLinearMap.IsInvertible.of_inverse). The Mathlib inverse B.inverse equals S by
   uniqueness of the two-sided inverse. This is a conversion of existing data, not another
   analytic theorem or a finite-dimensional determinant argument. The Neumann source supplies
   S=sum_n A^n; no sum calculation is needed beyond that leaf. Inputs:
   M_G09A2C_OneSubOperatorUnit.

5. Construct one local smooth branch at each fixed point. Fix p∈P and now let u=(p,f(p)). Step 1
   gives R(u)=0. Steps 3–4 supply c:ContDiffAt ℝ ∞ R u and hB:(D R(u)∘inr).IsInvertible; the
   completeness hypotheses for the Banach implicit-function theorem hold for Q and E. Form its
   native psi=c.implicitFunction (∞≠0) hB. The smooth-implicit-function leaf gives ContDiffAt ℝ
   ∞ psi p. The root-equation leaf gives R(p′,psi(p′))=R(u)=0 for all p′ sufficiently close to
   p. Intersect this neighborhood with P, which is a neighborhood of p because P is open. On it,
   psi(p′) is an actual fixed point of Phi_p′. This uses the general Banach-space declarations
   recorded in the reused leaves; their specialization notes for earlier scalar applications do
   not restrict those declarations. Inputs: M_G13_SmoothImplicitFunction,
   M_G11B_ImplicitRootEquation.

6. Identify local branches with the same selector and obtain global-on-P smoothness. On the
   neighborhood supplied by step 5, both psi(p′) and f(p′) are fixed points of the same global
   contraction. The zero-residual uniqueness argument in step 1 gives psi(p′)=f(p′). Thus f and
   psi have the same germ at p; this argument does not assume continuity of f. Smoothness is
   unchanged by eventual equality (ContDiffAt.congr_of_eventuallyEq), so f is C∞ at p. As p was
   arbitrary in the open set P, IsOpen.contDiffOn_iff yields ContDiffOn ℝ ∞ f P. The selector
   was defined once in step 1. All finite orders follow from this same ∞-smoothness statement on
   all of P; local neighborhoods at different base points cause no need for a countable
   intersection or successive shrinking of P. Any other total extension with the same values on
   P has the same germ at every p∈P and therefore the same conclusions. Inputs:
   M_G09D_ContractionResidualEstimate.

7. Read off and simplify the derivative formula. At u=(p,f(p)) reuse the very same c, hB and psi
   from step 5. The implicit-derivative leaf gives the strict derivative (-B.inverse)∘(D
   R(u)∘inl). Step 4 identifies the second factor with -H, so evaluation on any parameter
   tangent h gives (-B.inverse)(-H h)=B.inverse(H h) by linearity. Thus the derivative is
   B.inverse∘H. Eventual equality from step 6 transfers this derivative from psi to the total
   selector f at p (HasStrictFDerivAt.congr_of_eventuallyEq, then its ordinary derivative).
   Since B=Id-D_xPhi(p,f(p)) and H=D_pPhi(p,f(p)), this is exactly Df(p)=(Id-
   D_xPhi(p,f(p)))^(-1)∘D_pPhi(p,f(p)), with positive sign and the stated composition order.
   Invertibility of B has already been established in step 4. Inputs:
   M_G09A2C_ImplicitFunctionDerivative.
-/
theorem smoothContractionFixedPoint
    {Q E : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : Set Q) (hP : IsOpen P) (Phi : Q × E → E)
    (hPhi : ContDiffOn ℝ ∞ Phi (P ×ˢ (Set.univ : Set E)))
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcontract : ∀ p ∈ P, ∀ x y : E, ‖Phi (p, x) - Phi (p, y)‖ ≤ q * ‖x - y‖) :
    ∃ f : Q → E,
      let Dx : Q → E →L[ℝ] E := fun p ↦ fderiv ℝ (fun x ↦ Phi (p, x)) (f p)
      let Dp : Q → Q →L[ℝ] E := fun p ↦ fderiv ℝ (fun a ↦ Phi (a, f p)) p
      ContDiffOn ℝ ∞ f P ∧
      (∀ p ∈ P, Phi (p, f p) = f p) ∧
      (∀ p ∈ P, ∀ x : E, Phi (p, x) = x → x = f p) ∧
      (∀ p ∈ P, ‖f p‖ ≤ ‖Phi (p, 0)‖ / (1 - q)) ∧
      (∀ p ∈ P, (ContinuousLinearMap.id ℝ E - Dx p).IsInvertible) ∧
      (∀ p ∈ P,
        fderiv ℝ f p = (ContinuousLinearMap.id ℝ E - Dx p).inverse ∘L Dp p) := by
  classical
  let K : NNReal := ⟨q, hq0⟩
  have hc (p : Q) (hp : p ∈ P) : ContractingWith K (fun x ↦ Phi (p, x)) := by
    refine ⟨hq1, lipschitzWith_iff_norm_sub_le.mpr ?_⟩
    exact hcontract p hp
  let f : Q → E := fun p ↦
    if hp : p ∈ P then (hc p hp).fixedPoint (fun x ↦ Phi (p, x)) else 0
  have hfix (p : Q) (hp : p ∈ P) : Phi (p, f p) = f p := by
    simpa only [f, dite_eq_left hp] using (hc p hp).fixedPoint_isFixedPt.eq
  have huniq (p : Q) (hp : p ∈ P) (x : E) (hx : Phi (p, x) = x) : x = f p := by
    have hdist := (hc p hp).dist_le_of_fixedPoint x (hfix p hp)
    rw [hx, dist_self, zero_div] at hdist
    exact dist_le_zero.mp hdist
  have hbound (p : Q) (hp : p ∈ P) : ‖f p‖ ≤ ‖Phi (p, 0)‖ / (1 - q) := by
    have hk : (K : ℝ) = q := rfl
    have hb := (hc p hp).dist_le_of_fixedPoint 0 (hfix p hp)
    rw [hk] at hb
    simpa only [dist_zero_left] using hb
  have hlocal (p : Q) (hp : p ∈ P) :
      ContDiffAt ℝ ∞ f p ∧
      (ContinuousLinearMap.id ℝ E - fderiv ℝ (fun x ↦ Phi (p, x)) (f p)).IsInvertible ∧
      fderiv ℝ f p =
        (ContinuousLinearMap.id ℝ E - fderiv ℝ (fun x ↦ Phi (p, x)) (f p)).inverse ∘L
          fderiv ℝ (fun a ↦ Phi (a, f p)) p := by
    have hphi : ContDiffAt ℝ ∞ Phi (p, f p) :=
      hPhi.contDiffAt ((hP.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)
    have hdphi : HasFDerivAt Phi (fderiv ℝ Phi (p, f p)) (p, f p) :=
      (hphi.differentiableAt (by simp)).hasFDerivAt
    have hx := hdphi.comp (f p) (hasFDerivAt_prodMk_right (𝕜 := ℝ) p (f p))
    have ha := hdphi.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p (f p))
    have hnorm : ‖fderiv ℝ (fun x ↦ Phi (p, x)) (f p)‖ < 1 :=
      lt_of_le_of_lt
        (hx.differentiableAt.hasFDerivAt.le_of_lipschitz (hc p hp).toLipschitzWith) hq1
    have hinv :
        (ContinuousLinearMap.id ℝ E - fderiv ℝ (fun x ↦ Phi (p, x)) (f p)).IsInvertible := by
      obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hnorm
      change (u : E →L[ℝ] E) =
        ContinuousLinearMap.id ℝ E - fderiv ℝ (fun x ↦ Phi (p, x)) (f p) at hu
      refine ContinuousLinearMap.IsInvertible.of_inverse (g := ↑u⁻¹) ?_ ?_
      · rw [← hu]
        exact u.val_inv
      · rw [← hu]
        exact u.inv_val
    let R : Q × E → E := fun z ↦ z.2 - Phi z
    have hR : ContDiffAt ℝ ∞ R (p, f p) := contDiffAt_snd.sub hphi
    have hdR : HasFDerivAt R (fderiv ℝ R (p, f p)) (p, f p) :=
      (hR.differentiableAt (by simp)).hasFDerivAt
    have hright : fderiv ℝ R (p, f p) ∘L ContinuousLinearMap.inr ℝ Q E =
        ContinuousLinearMap.id ℝ E - fderiv ℝ (fun x ↦ Phi (p, x)) (f p) := by
      exact (hdR.comp (f p) (hasFDerivAt_prodMk_right (𝕜 := ℝ) p (f p))).unique
        ((hasFDerivAt_id (f p)).sub hx.differentiableAt.hasFDerivAt)
    have hleft : fderiv ℝ R (p, f p) ∘L ContinuousLinearMap.inl ℝ Q E =
        -fderiv ℝ (fun a ↦ Phi (a, f p)) p := by
      have hs : HasFDerivAt (fun a : Q ↦ R (a, f p))
          (fderiv ℝ R (p, f p) ∘L ContinuousLinearMap.inl ℝ Q E) p := by
        simpa only [Function.comp_def] using
          hdR.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p (f p))
      have ht : HasFDerivAt (fun a : Q ↦ R (a, f p))
          (-fderiv ℝ (fun a ↦ Phi (a, f p)) p) p := by
        convert! (hasFDerivAt_const (f p) p).sub ha.differentiableAt.hasFDerivAt using 1
        simp only [zero_sub, Function.comp_def]
      exact hs.unique ht
    have hpartial :
        (fderiv ℝ R (p, f p) ∘L ContinuousLinearMap.inr ℝ Q E).IsInvertible := by
      rw [hright]
      exact hinv
    have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    let psi : Q → E := hR.implicitFunction hn hpartial
    have heq : Filter.EventuallyEq (nhds p) psi f := by
      filter_upwards [hR.eventually_apply_implicitFunction hn hpartial, hP.mem_nhds hp]
        with a ha hPa
      apply huniq a hPa
      have hz : R (p, f p) = 0 := by simp only [R, hfix p hp, sub_self]
      have he : psi a - Phi (a, psi a) = 0 := ha.trans hz
      exact (sub_eq_zero.mp he).symm
    refine ⟨(hR.contDiffAt_implicitFunction hn hpartial).congr_of_eventuallyEq heq.symm,
      hinv, ?_⟩
    have hd := (hR.hasStrictFDerivAt_implicitFunction hn hpartial).congr_of_eventuallyEq heq
    rw [hright, hleft] at hd
    simpa only [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, neg_neg] using
      hd.hasFDerivAt.fderiv
  refine ⟨f, ?_, hfix, huniq, hbound, ?_, ?_⟩
  · exact hP.contDiffOn_iff.mpr (fun p hp ↦ (hlocal p hp).1)
  · exact fun p hp ↦ (hlocal p hp).2.1
  · exact fun p hp ↦ (hlocal p hp).2.2

end Hilbert16
