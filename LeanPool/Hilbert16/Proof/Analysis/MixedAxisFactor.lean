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
public import LeanPool.Hilbert16.Proof.Analysis.SmoothAxisDivision
public import LeanPool.Hilbert16.Proof.Analysis.SmoothFixedIntervalIntegral
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Mixed axis factorization and its weighted derivative bound

Source: `coord/PROOF_ROUTE.md`, Section 2, item 4, expanding the corrected forward-passage
argument in `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
Lemma 2.3, lines 265–267. DAG node: `G09B_MixedAxisFactor`.

An error vanishing on both coordinate axes has a smooth factor after removing U*V.
The factor is specified by an ordered double integral of the ordinary mixed partial.
Compactness bounds it and its U derivative, giving the weighted estimate used by the
forward Dulac variation equation. All smoothness assertions are on signed open domains;
the final estimate is also given on the nonnegative quadrant used by the parent.

The main theorem is a stage 2 statement. The smooth axis-division theorem is imported;
the existing `G09B_SmoothFixedIntervalIntegral` remains an unstated proof dependency.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace Hilbert16.MixedAxisFactor

/-- The explicit mixed factor, with inner V integration followed by outer U integration.
Source: G09B_MixedAxisFactor, statement and proof steps 3–4. The U partial is taken first,
then the V partial, and only then are the scaled coordinates substituted. Thus this
formula introduces no extra chain factors. It defines the factor also on both axes. -/
def factor {Q : Type*} (E : Q → (ℝ × ℝ) → ℝ) (p : Q) (z : ℝ × ℝ) : ℝ :=
  ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1,
    deriv (fun v ↦ deriv (fun u ↦ E p (u, v)) (a * z.1)) (b * z.2)

/-- A smooth error vanishing on both axes has the explicit mixed factor and uniform bounds.

Source: `coord/PROOF_ROUTE.md`, Section 2, item 4; agent-written details of the
authorized corrected forward-passage route corresponding to
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of Lemma 2.3,
lines 265–267. DAG node: `G09B_MixedAxisFactor`.

The same factor works on the full original open product. For each smaller closed square
and compact parameter set the two constants B₀,B₁ bound the factor and its ordinary U
partial. Their combination `2*B₀+r*B₁` is the coefficient of both weighted estimates.
The derivative throughout is with respect to the displayed U coordinate.

Proof:
1. Put Ω=W×(-R,R)² and A(p,U,V)=∂U E(p,U,V). On Ω, the ordinary Frechet derivative
   of E is smooth by ContDiffOn.fderiv_of_isOpen at infinite order. Evaluate it at
   the fixed direction (0,1,0) with ContDiffOn.clm_apply. The curve chain rule along
   u↦(p,u,V) identifies this smooth evaluation with A. Applying the same argument
   in the V direction to A makes B=∂V A jointly smooth, in the specified order.
2. For p∈W and |U|<R, the function u↦E(p,u,0) agrees with the constant zero function
   on an ambient neighborhood of U. Filter.EventuallyEq.deriv_eq and the derivative
   of a constant give A(p,U,0)=0, including at U=0.
3. Apply the basic part of SmoothAxisDivision.smooth_axis_division to Z_A=(0,A).
   Its first component has the required axis cancellation identically, and step 2
   gives the second cancellation. Its explicit second factor K is jointly smooth
   on Ω, satisfies A=V*K there, and equals ∫₀¹ B(p,U,b*V) db by its definition.
   No spectral clause of the axis-division theorem is used.
4. Define H(p,U,V)=∫₀¹ K(p,a*U,V) da. The integrand is jointly smooth on the open
   set O={(q,a):q=(p,U,V)∈Ω and (p,a*U,V)∈Ω}, containing Ω×[0,1] because
   |a*U|≤|U|<R. Apply G09B_SmoothFixedIntervalIntegral to this integrand with
   external variable q and real codomain. This gives smooth H on exactly Ω.
   Expanding the definition of K identifies H with factor E in the stated integration
   order, including on the axes. The mixed partials are taken before evaluation at
   scaled coordinates. No interchange of the two integrals or partials is required.
5. Apply the basic part of smooth_axis_division to Z_E=(E,0). Its explicit first
   factor a_E satisfies E=U*a_E and a_E=∫₀¹ A(p,a*U,V) da. At every integration
   point, step 3 gives A(p,a*U,V)=V*K(p,a*U,V). Interval-integral congruence and
   intervalIntegral.integral_const_mul therefore give a_E=V*H. Thus E=U*V*H on Ω,
   including zero and negative coordinates, for the displayed explicit factor.
6. The derivative-evaluation argument from step 1 applied to H shows that H_U is
   smooth and hence continuous on Ω. For compact P⊆W and 0<r<R, the product
   C=P×[-r,r]² is compact inside Ω. Apply IsCompact.exists_bound_of_continuousOn
   separately to H and H_U on C, rewrite real norms as absolute values, and maximize
   each bound with zero to obtain B₀,B₁≥0. If P is empty choose both bounds zero.
7. With p,V fixed, the identity E(p,s,V)=(V*s)*H(p,s,V) holds near each |U|<R.
   The linear factor has derivative V; the product rule gives
   ∂U E=V*H+U*V*H_U, using neighborhood equality to transfer the derivative to E.
   Multiplication by U gives the exact weighted identity in the conclusion.
8. On C, these identities and the triangle inequality give
   |E|+|U*∂U E|≤|U*V|*(2*B₀+|U|*B₁)≤(2*B₀+r*B₁)*|U*V|.
   The coefficient is nonnegative. On [0,r]², |U*V|=U*V, giving the last clause.
   On either axis both expressions on the left vanish by the exact identities.

The examples E=U*V, E=U²*V and E=U*V² give factors 1, U and V respectively,
including on the axes. Empty parameter domains and zero-dimensional parameter spaces
are allowed. No positivity of E or analyticity is assumed, and no bound at ±R is asserted.
-/
theorem mixed_axis_factor
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (P W : Set Q) (hP : IsCompact P) (hW : IsOpen W) (hPW : P ⊆ W)
    (R : ℝ) (hR : 0 < R) (E : Q → (ℝ × ℝ) → ℝ)
    (hE : ContDiffOn ℝ ∞ (fun q : Q × (ℝ × ℝ) ↦ E q.1 q.2)
      (W ×ˢ (Ioo (-R) R ×ˢ Ioo (-R) R)))
    (haxes : ∀ p ∈ W, ∀ x ∈ Ioo (-R) R, E p (x, 0) = 0 ∧ E p (0, x) = 0) :
    ContDiffOn ℝ ∞ (fun q : Q × (ℝ × ℝ) ↦ factor E q.1 q.2)
      (W ×ˢ (Ioo (-R) R ×ˢ Ioo (-R) R)) ∧
    (∀ p ∈ W, ∀ z ∈ Ioo (-R) R ×ˢ Ioo (-R) R,
      E p z = z.1 * z.2 * factor E p z) ∧
    (∀ p ∈ W, ∀ z ∈ Ioo (-R) R ×ˢ Ioo (-R) R,
      z.1 * deriv (fun U ↦ E p (U, z.2)) z.1 =
        z.1 * z.2 * (factor E p z +
          z.1 * deriv (fun U ↦ factor E p (U, z.2)) z.1)) ∧
    (∀ r : ℝ, 0 < r → r < R → ∃ B₀ B₁ : ℝ,
      0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 ≤ 2 * B₀ + r * B₁ ∧
      (∀ p ∈ P, ∀ z ∈ Icc (-r) r ×ˢ Icc (-r) r,
        |factor E p z| ≤ B₀ ∧
          |deriv (fun U ↦ factor E p (U, z.2)) z.1| ≤ B₁) ∧
      (∀ p ∈ P, ∀ z ∈ Icc (-r) r ×ˢ Icc (-r) r,
        |E p z| + |z.1 * deriv (fun U ↦ E p (U, z.2)) z.1| ≤
          (2 * B₀ + r * B₁) * |z.1 * z.2|) ∧
      (∀ p ∈ P, ∀ z ∈ Icc 0 r ×ˢ Icc 0 r,
        |E p z| + |z.1 * deriv (fun U ↦ E p (U, z.2)) z.1| ≤
          (2 * B₀ + r * B₁) * z.1 * z.2)) := by
  let Ω := W ×ˢ (Ioo (-R) R ×ˢ Ioo (-R) R)
  have hΩ : IsOpen Ω := hW.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hpartial (F : Q → (ℝ × ℝ) → ℝ)
      (hF : ContDiffOn ℝ ∞ (fun q : Q × (ℝ × ℝ) ↦ F q.1 q.2) Ω) :
      ContDiffOn ℝ ∞ (fun q : Q × (ℝ × ℝ) ↦
        deriv (fun u ↦ F q.1 (u, q.2.2)) q.2.1) Ω := by
    have hd := (hF.fderiv_of_isOpen hΩ (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := ((0, (1, 0)) : Q × (ℝ × ℝ))))
    apply hd.congr
    intro q hq
    have h := (hF.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)
    exact (h.hasFDerivAt.comp_hasDerivAt q.2.1
      ((hasDerivAt_const q.2.1 q.1).prodMk
        ((hasDerivAt_id q.2.1).prodMk (hasDerivAt_const q.2.1 q.2.2)))).deriv
  let A : Q → (ℝ × ℝ) → ℝ := fun p z ↦ deriv (fun u ↦ E p (u, z.2)) z.1
  have hA : ContDiffOn ℝ ∞ (fun q : Q × (ℝ × ℝ) ↦ A q.1 q.2) Ω := hpartial E hE
  have hAz : ∀ p ∈ W, ∀ x ∈ Ioo (-R) R, A p (x, 0) = 0 := by
    intro p hp x hx
    have heq : (fun u ↦ E p (u, 0)) =ᶠ[nhds x] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
      exact (haxes p hp u hu).1
    exact heq.deriv_eq.trans (deriv_const x 0)
  let Z : Q → (ℝ × ℝ) → ℝ × ℝ := fun p z ↦ (0, A p z)
  have hz := SmoothAxisDivision.smooth_axis_division W hW R hR Z
    (contDiffOn_const.prodMk hA) (by
      intro p hp x hx
      exact ⟨rfl, hAz p hp x hx⟩)
  let K := SmoothAxisDivision.secondFactor Z
  have hK : ContDiffOn ℝ ∞ (fun q : Q × (ℝ × ℝ) ↦ K q.1 q.2) Ω := hz.2.1
  have hAK (p : Q) (hp : p ∈ W) (z : ℝ × ℝ)
      (hz' : z ∈ Ioo (-R) R ×ˢ Ioo (-R) R) : A p z = z.2 * K p z :=
    congrArg Prod.snd (hz.2.2.1 p hp z hz')
  have hscale (x : ℝ) (hx : x ∈ Ioo (-R) R) (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
      a * x ∈ Ioo (-R) R := by
    have hx' : |x| < R := abs_lt.mpr hx
    have ha' : |a| ≤ 1 := by rw [abs_of_nonneg ha.1]; exact ha.2
    apply abs_lt.mp
    calc
      |a * x| = |a| * |x| := abs_mul _ _
      _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right ha' (abs_nonneg _)
      _ < R := by simpa using hx'
  let S : (Q × (ℝ × ℝ)) × ℝ → Q × (ℝ × ℝ) :=
    fun q ↦ (q.1.1, (q.2 * q.1.2.1, q.1.2.2))
  have hS : ContDiff ℝ ∞ S :=
    contDiff_fst.fst.prodMk ((contDiff_snd.mul contDiff_fst.snd.fst).prodMk
      contDiff_fst.snd.snd)
  have hSO : IsOpen (S ⁻¹' Ω) := hΩ.preimage hS.continuous
  have hScyl : Ω ×ˢ Icc (0 : ℝ) 1 ⊆ S ⁻¹' Ω := by
    intro q hq
    exact ⟨hq.1.1, hscale _ hq.1.2.1 _ hq.2, hq.1.2.2⟩
  have hH : ContDiffOn ℝ ∞ (fun q : Q × (ℝ × ℝ) ↦ factor E q.1 q.2) Ω := by
    exact (SmoothFixedIntervalIntegral.smooth_fixed_interval_integral Ω (S ⁻¹' Ω)
      hΩ hSO hScyl (fun q ↦ K (S q).1 (S q).2)).2.1
      (hK.comp hS.contDiffOn (fun _ hq ↦ hq))
  have he := SmoothAxisDivision.smooth_axis_division W hW R hR
    (fun p z ↦ (E p z, 0)) (hE.prodMk contDiffOn_const) (by
      intro p hp x hx
      exact ⟨(haxes p hp x hx).2, rfl⟩)
  have hfactor : ∀ p ∈ W, ∀ z ∈ Ioo (-R) R ×ˢ Ioo (-R) R,
      E p z = z.1 * z.2 * factor E p z := by
    intro p hp z hz'
    have h := congrArg Prod.fst (he.2.2.1 p hp z hz')
    change E p z = z.1 * (∫ a in (0 : ℝ)..1, A p (a * z.1, z.2)) at h
    rw [h, mul_assoc]
    congr 1
    calc
      (∫ a in (0 : ℝ)..1, A p (a * z.1, z.2)) =
          ∫ a in (0 : ℝ)..1, z.2 * K p (a * z.1, z.2) := by
        apply intervalIntegral.integral_congr
        intro a ha
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ha
        exact hAK p hp _ ⟨hscale _ hz'.1 _ ha, hz'.2⟩
      _ = z.2 * factor E p z := intervalIntegral.integral_const_mul _ _
  have hHU := hpartial (factor E) hH
  have hweighted : ∀ p ∈ W, ∀ z ∈ Ioo (-R) R ×ˢ Ioo (-R) R,
      z.1 * deriv (fun U ↦ E p (U, z.2)) z.1 =
        z.1 * z.2 * (factor E p z +
          z.1 * deriv (fun U ↦ factor E p (U, z.2)) z.1) := by
    intro p hp z hz'
    have hsmooth :=
      (hH.contDiffAt (x := (p, z)) (hΩ.mem_nhds ⟨hp, hz'⟩)).differentiableAt (by simp)
    have hd := hsmooth.hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_const z.1 p).prodMk
        ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)))
    have hd' : HasDerivAt (fun u ↦ factor E p (u, z.2))
        (deriv (fun u ↦ factor E p (u, z.2)) z.1) z.1 := hd.differentiableAt.hasDerivAt
    have hprod : HasDerivAt (fun u ↦ (z.2 * u) * factor E p (u, z.2))
        (z.2 * factor E p z + z.2 * z.1 * deriv (fun u ↦ factor E p (u, z.2)) z.1)
        z.1 := (hasDerivAt_const_mul z.2).mul hd'
    have heq : (fun U ↦ E p (U, z.2)) =ᶠ[nhds z.1]
        (fun U ↦ (z.2 * U) * factor E p (U, z.2)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hz'.1] with u hu
      simpa only [mul_comm z.2 u] using hfactor p hp (u, z.2) ⟨hu, hz'.2⟩
    rw [heq.deriv_eq, hprod.deriv]
    ring
  refine ⟨hH, hfactor, hweighted, ?_⟩
  intro r hr hrR
  let C := P ×ˢ (Icc (-r) r ×ˢ Icc (-r) r)
  have hC : IsCompact C := hP.prod (isCompact_Icc.prod isCompact_Icc)
  have hbox : Icc (-r) r ×ˢ Icc (-r) r ⊆ Ioo (-R) R ×ˢ Ioo (-R) R := by
    intro z hz'
    exact ⟨⟨by linarith [hz'.1.1], by linarith [hz'.1.2]⟩,
      ⟨by linarith [hz'.2.1], by linarith [hz'.2.2]⟩⟩
  have hCΩ : C ⊆ Ω := fun q hq ↦ ⟨hPW hq.1, hbox hq.2⟩
  obtain ⟨b₀, hb₀⟩ := hC.exists_bound_of_continuousOn (hH.continuousOn.mono hCΩ)
  obtain ⟨b₁, hb₁⟩ := hC.exists_bound_of_continuousOn (hHU.continuousOn.mono hCΩ)
  let B₀ := max b₀ 0
  let B₁ := max b₁ 0
  have hB₀ : 0 ≤ B₀ := le_max_right _ _
  have hB₁ : 0 ≤ B₁ := le_max_right _ _
  have hb : ∀ p ∈ P, ∀ z ∈ Icc (-r) r ×ˢ Icc (-r) r,
      |factor E p z| ≤ B₀ ∧ |deriv (fun U ↦ factor E p (U, z.2)) z.1| ≤ B₁ := by
    intro p hp z hz'
    have hb0 : |factor E p z| ≤ b₀ := by
      simpa only [Real.norm_eq_abs] using hb₀ (p, z) ⟨hp, hz'⟩
    have hb1 : |deriv (fun U ↦ factor E p (U, z.2)) z.1| ≤ b₁ := by
      simpa only [Real.norm_eq_abs] using hb₁ (p, z) ⟨hp, hz'⟩
    exact ⟨hb0.trans (le_max_left _ _), hb1.trans (le_max_left _ _)⟩
  have hbound : ∀ p ∈ P, ∀ z ∈ Icc (-r) r ×ˢ Icc (-r) r,
      |E p z| + |z.1 * deriv (fun U ↦ E p (U, z.2)) z.1| ≤
        (2 * B₀ + r * B₁) * |z.1 * z.2| := by
    intro p hp z hz'
    obtain ⟨hb0, hb1⟩ := hb p hp z hz'
    have hz1 : |z.1| ≤ r := abs_le.mpr hz'.1
    have ht : |factor E p z + z.1 * deriv (fun U ↦ factor E p (U, z.2)) z.1| ≤
        B₀ + r * B₁ := by
      calc
        _ ≤ |factor E p z| + |z.1 * deriv (fun U ↦ factor E p (U, z.2)) z.1| :=
          abs_add_le _ _
        _ = |factor E p z| + |z.1| * |deriv (fun U ↦ factor E p (U, z.2)) z.1| := by
          rw [abs_mul]
        _ ≤ B₀ + r * B₁ := add_le_add hb0 (mul_le_mul hz1 hb1 (abs_nonneg _) hr.le)
    rw [hfactor p (hPW hp) z (hbox hz'), hweighted p (hPW hp) z (hbox hz')]
    calc
      _ = |z.1 * z.2| * |factor E p z| + |z.1 * z.2| *
          |factor E p z + z.1 * deriv (fun U ↦ factor E p (U, z.2)) z.1| := by
        rw [abs_mul (z.1 * z.2), abs_mul (z.1 * z.2)]
      _ ≤ |z.1 * z.2| * B₀ + |z.1 * z.2| * (B₀ + r * B₁) :=
        add_le_add (mul_le_mul_of_nonneg_left hb0 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
      _ = (2 * B₀ + r * B₁) * |z.1 * z.2| := by ring
  refine ⟨B₀, B₁, hB₀, hB₁, by positivity, hb, hbound, ?_⟩
  intro p hp z hz'
  have hzC : z ∈ Icc (-r) r ×ˢ Icc (-r) r :=
    ⟨⟨by linarith [hz'.1.1], hz'.1.2⟩, ⟨by linarith [hz'.2.1], hz'.2.2⟩⟩
  simpa only [abs_of_nonneg (mul_nonneg hz'.1.1 hz'.2.1), mul_assoc] using
    hbound p hp z hzC

end Hilbert16.MixedAxisFactor
