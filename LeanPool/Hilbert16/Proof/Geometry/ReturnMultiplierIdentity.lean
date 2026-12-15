/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.PolynomialJacobian
public import LeanPool.Hilbert16.Proof.Analysis.SmoothMixedVariations
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import LeanPool.Hilbert16.Target
public import LeanPool.Hilbert16.Proof.Analysis.SmoothODEDependence
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Complex.Exponential

/-!
# The planar return multiplier and the divergence integral

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4,
the final sentence of `thm:host` at line 280; `coord/PROOF_ROUTE.md`,
Section 2, item 5. DAG node: `G14B_ReturnMultiplierIdentity`.

This module states the multiplier identity using the existing polynomial
field and divergence from `Hilbert16.Target`. Both endpoints use the same
transverse section parametrization, and the integral uses physical time.
-/

@[expose] public section

open scoped ContDiff

namespace Hilbert16

/-- At a fixed point of a smooth transverse return family, the return
derivative is the positive exponential of the physical-time divergence
integral. A derivative different from one makes that exact integral nonzero.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4,
last sentence of `thm:host`, line 280; `coord/PROOF_ROUTE.md`, Section 2,
item 5; the frozen divergence definition in `lean/Hilbert16/Target.lean`.
The source omits this analytic bridge. The eight steps below are the
explicit agent expansion recorded in `G14B_ReturnMultiplierIdentity`.

The total functions are constrained on the displayed domains. The open
set `Ω` contains each closed flight interval and makes `η` a smooth family
of actual solutions there, including neighborhoods of the endpoints.
The same `ι` parametrizes the starting and ending section. No first-hit
or least-period hypothesis is imposed, so repeated circuits are allowed.

Proof:

1. Put `f = fieldValue X`, `T = τ a`, `q = ι a`, `x t = η t a`,
   `v = f q`, and `e = deriv ι a`. The endpoint identities and `P a = a`
   give `x 0 = x T = q`; `T > 0`. The open flight domain gives a smooth
   solution on a neighborhood of `[0,T]`. `G14D_PolynomialJacobian`
   supplies smoothness of `f`, its derivative entries
   `Aᵢⱼ(t) = eval (x t) (pderiv j (X i))`, and their continuous trace,
   exactly `divergence X (x t)`. Transversality gives `det(v,e) ≠ 0`.

2. Apply `G09D_SmoothODEDependence` to this reference segment at initial
   time zero, with an auxiliary real parameter and the autonomous field
   `F(p,t,z) = f z` on the whole space. Fix that parameter and initial
   time to obtain a jointly smooth `φ(t,z)` on an open time interval `J`
   containing `[0,T]` and a state neighborhood `Uq` of `q`. It solves the
   actual ODE, has `φ(0,z) = z`, and agrees with `x` at `z = q` on the
   reference interval. Its state derivative `Jx(t) = D_z φ(t,q)` satisfies
   `Jx(0) = Id` and `Jx' = Df(φ(t,q)) ∘ Jx` on `J`. On `[0,T]` this
   coefficient is `Df(x(t))`. No global existence of the field is used.

3. Since `Ω` is open around `[0,T] × {a}`, apply
   `C08_CompactProductNeighborhood` after exchanging the two coordinates.
   Intersect its open time neighborhood with `J`, and use
   `M_G11_CompactOpenMargin` to find `L = (-δ,T+δ)` inside that intersection.
   Shrink an open interval `Ua` around `a` within `V` so that
   `ι(Ua) ⊆ Uq` and `τ(Ua) ⊆ L`, using continuity. For each `u ∈ Ua`,
   the functions `η(·,u)` and `φ(·,ι u)` solve the same ODE on `L` and
   have the same initial value. G09D uniqueness identifies them on `L`.
   Thus `φ(τ u,ι u) = ι(P u)` holds on an open neighborhood of `a`.

4. Apply `G14B2_VariationalVelocityTransport` to `f`, `φ(·,q)` and `Jx`.
   It compares `f(φ(t,q))` with `Jx(t)v` as solutions of the same linear
   variational equation. They agree initially and hence on `[0,T]`.
   Since `φ(T,q) = q`, this yields `Jx(T)v = v`.

5. Evaluate `Jx` on the two standard coordinate vectors to get a matrix
   `M`, with `M(0) = 1`. Coordinate evaluation of the operator derivative
   gives `M' = A M`, where on the open interval the coefficients are
   `eval (φ(t,q)) (pderiv j (X i))`. Apply `G14B1_PlanarLiouville`:
   the two-by-two product rule gives `(det M)' = trace(A) * det M`,
   and the integrating factor gives `det M(T) = exp(∫₀ᵀ trace(A(t)) dt)`.
   G14D and agreement with the reference path identify the integrand
   with `divergence X (η t a)`. It is continuous on the compact interval,
   so the integral is an ordinary interval integral of a continuous function.

6. Differentiate the endpoint identity from step 3 at `a`. The state
   derivative contributes `Jx(T)e`, the moving end time contributes
   `τ'(a) • v`, and the section on the right contributes `P'(a) • e`,
   since `P a = a`. Hence `Jx(T)e + τ'(a) • v = P'(a) • e`.

7. Taking `det(v,·)` cancels the end-time term because `det(v,v) = 0`.
   By step 4 and the explicit two-by-two determinant identity,
   `det(v,Jx(T)e) = det(Jx(T)v,Jx(T)e) = det M(T) * det(v,e)`.
   The right side of step 6 gives `P'(a) * det(v,e)`. Cancel the nonzero
   transverse determinant to obtain `P'(a) = det M(T)`. Invertibility
   of `M` is not assumed for this cancellation or its determinant equation.

8. Combine steps 5 and 7. `Real.exp_pos` gives positivity of the return
   multiplier. If the displayed divergence integral were zero,
   `Real.exp_zero` would make the multiplier one. This proves the last
   implication. Neither a first-return property nor a minimal period
   was needed, and no section-coordinate factor survives because both
   endpoints use the same `ι` at the same fixed coordinate `a`.
-/
theorem returnMultiplierIdentity
    (X : Hilbert16Target.PolynomialVectorField)
    (I V : Set ℝ) (hI_open : IsOpen I) (_hI_interval : Set.OrdConnected I)
    (hV_open : IsOpen V) (_hV_interval : Set.OrdConnected V) (hVI : V ⊆ I)
    (ι : ℝ → Hilbert16Target.Plane)
    (hι_smooth : ContDiffOn ℝ ∞ ι I)
    (_hι_embedding : Topology.IsEmbedding (fun u : I ↦ ι u))
    (htransverse : ∀ u ∈ I,
      Hilbert16Target.fieldValue X (ι u) 0 * deriv ι u 1 -
        Hilbert16Target.fieldValue X (ι u) 1 * deriv ι u 0 ≠ 0)
    (P τ : ℝ → ℝ) (hP_smooth : ContDiffOn ℝ ∞ P V)
    (hτ_smooth : ContDiffOn ℝ ∞ τ V) (_hP_mem : ∀ u ∈ V, P u ∈ I)
    (hτ_pos : ∀ u ∈ V, 0 < τ u)
    (η : ℝ → ℝ → Hilbert16Target.Plane)
    (Ω : Set (ℝ × ℝ)) (hΩ_open : IsOpen Ω)
    (hstrip : ∀ u ∈ V, ∀ t ∈ Set.Icc 0 (τ u), (t, u) ∈ Ω)
    (hη_smooth : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ η z.1 z.2) Ω)
    (hη_ode : ∀ z ∈ Ω,
      HasDerivAt (fun t ↦ η t z.2) (Hilbert16Target.fieldValue X (η z.1 z.2)) z.1)
    (hstart : ∀ u ∈ V, η 0 u = ι u)
    (hend : ∀ u ∈ V, η (τ u) u = ι (P u))
    (a : ℝ) (ha : a ∈ V) (hfix : P a = a) :
    deriv P a = Real.exp (∫ t in (0 : ℝ)..τ a, Hilbert16Target.divergence X (η t a)) ∧
    0 < deriv P a ∧
    (deriv P a ≠ 1 →
      (∫ t in (0 : ℝ)..τ a, Hilbert16Target.divergence X (η t a)) ≠ 0) := by
  -- Apply the variational/determinant argument directly to the supplied family.
  -- The updated DAG records this local simplification of the original proof plan.
  let f := Hilbert16Target.fieldValue X
  let T := τ a
  let S : Set ℝ := {t | (t, a) ∈ Ω}
  let F : ℝ × ℝ → Hilbert16Target.Plane := fun z ↦ η z.1 z.2
  let v : ℝ → Hilbert16Target.Plane := fun t ↦ f (η t a)
  let w : ℝ → Hilbert16Target.Plane := fun t ↦ deriv (η t) a
  let b : ℝ → ℝ := fun t ↦ Hilbert16Target.divergence X (η t a)
  let d : ℝ → ℝ := fun t ↦ v t 0 * w t 1 - v t 1 * w t 0
  have hT : 0 < T := hτ_pos a ha
  have hS : IsOpen S := hΩ_open.preimage (continuous_id.prodMk continuous_const)
  have hIS : Set.Icc 0 T ⊆ S := fun t ht ↦ hstrip a ha t ht
  have hTS : T ∈ S := hIS ⟨hT.le, le_rfl⟩
  obtain ⟨hf, hJac, hdiv, _⟩ := polynomialJacobian X
  have hF (t : ℝ) (ht : t ∈ S) : HasFDerivAt F (fderiv ℝ F (t, a)) (t, a) :=
    (hη_smooth.contDiffAt (hΩ_open.mem_nhds ht)).differentiableAt (by simp) |>.hasFDerivAt
  have hx (t : ℝ) (ht : t ∈ S) : HasDerivAt (fun t ↦ η t a) (v t) t :=
    hη_ode (t, a) ht
  have hu (t : ℝ) (ht : t ∈ S) : HasDerivAt (η t) (w t) a := by
    exact ((hF t ht).comp a (hasFDerivAt_prodMk_right t a)).differentiableAt.hasDerivAt
  have hv (t : ℝ) (ht : t ∈ S) :
      HasDerivAt v ((fderiv ℝ f (η t a)) (v t)) t :=
    (hf.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t (hx t ht)
  have hw (t : ℝ) (ht : t ∈ S) :
      HasDerivAt w ((fderiv ℝ f (η t a)) (w t)) t := by
    obtain ⟨J, U, hJ, htJ, hU, haU, hJU⟩ := mem_nhds_prod_iff'.mp (hΩ_open.mem_nhds ht)
    have hsm : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ η z.2 z.1) (Set.prod U J) :=
      hη_smooth.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun z hz ↦ hJU ⟨hz.2, hz.1⟩)
    have htime : ∀ p ∈ U, ∀ s ∈ J, HasDerivAt (fun r ↦ η r p) (f (η s p)) s :=
      fun p hp s hs ↦ hη_ode (s, p) (hJU ⟨hs, hp⟩)
    have hg : HasFDerivAt (fun p ↦ f (η t p))
        ((fderiv ℝ f (η t a)).comp (fderiv ℝ (η t) a)) a :=
      (hf.differentiable (by simp)).differentiableAt.hasFDerivAt.comp a
        (hu t ht).differentiableAt.hasFDerivAt
    have hm := smoothTimeParameterDerivative U J hU hJ
      (fun p s ↦ η s p) (fun p s ↦ f (η s p)) hsm htime a haU t htJ _ hg
    have he := hm.clm_apply (hasDerivAt_const t (1 : ℝ))
    simpa only [w, fderiv_apply_one_eq_deriv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.map_zero, add_zero] using he
  have hd (t : ℝ) (ht : t ∈ S) : HasDerivAt d (b t * d t) t := by
    have hv0 := hasDerivAt_pi.mp (hv t ht) 0
    have hv1 := hasDerivAt_pi.mp (hv t ht) 1
    have hw0 := hasDerivAt_pi.mp (hw t ht) 0
    have hw1 := hasDerivAt_pi.mp (hw t ht) 1
    have h := (hv0.mul hw1).sub (hv1.mul hw0)
    convert h using 1
    simp only [f, (hJac (η t a)).2.2.1, b, d,
      Hilbert16Target.divergence, Fin.sum_univ_two]
    ring
  have hb : ContinuousOn b S := hdiv.comp_continuousOn
    (fun t ht ↦ (hx t ht).continuousAt.continuousWithinAt)
  let B : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, b s
  have hB (t : ℝ) (ht : t ∈ Set.Icc 0 T) : HasDerivAt B (b t) t := by
    have hbt : ContinuousOn b (Set.Icc 0 t) :=
      hb.mono (fun s hs ↦ hIS ⟨hs.1, hs.2.trans ht.2⟩)
    exact intervalIntegral.integral_hasDerivAt_right
      (hbt.intervalIntegrable_of_Icc ht.1)
      (hb.stronglyMeasurableAtFilter hS t (hIS ht))
      (hb.continuousAt (hS.mem_nhds (hIS ht)))
  let H : ℝ → ℝ := fun t ↦ d t * Real.exp (-B t)
  have hH (t : ℝ) (ht : t ∈ Set.Icc 0 T) : HasDerivAt H 0 t := by
    have hexp := (Real.hasDerivAt_exp (-B t)).comp t (hB t ht).neg
    convert (hd t (hIS ht)).mul hexp using 1
    · rfl
    · simp only [Function.comp_apply, Pi.neg_apply]
      ring
  have hH0 : H 0 = d 0 := by simp [H, B]
  have hHT : H T = d 0 := by
    have hc : ContinuousOn H (Set.Icc 0 T) :=
      fun t ht ↦ (hH t ht).continuousAt.continuousWithinAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope H (fun _ ↦ 0) hT hc
      (fun t ht ↦ hH t ⟨ht.1.le, ht.2.le⟩)
    have heq : H T - H 0 = 0 :=
      (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hT.ne')
    exact (sub_eq_zero.mp heq).trans hH0
  have hdet : d T = d 0 * Real.exp (B T) := by
    have he := congrArg (fun r : ℝ ↦ r * Real.exp (B T)) hHT
    simpa [H, mul_assoc, ← Real.exp_add] using he
  have hι : HasDerivAt ι (deriv ι a) a :=
    (hι_smooth.contDiffAt (hI_open.mem_nhds (hVI ha))).differentiableAt (by simp) |>.hasDerivAt
  have hP : HasDerivAt P (deriv P a) a :=
    (hP_smooth.contDiffAt (hV_open.mem_nhds ha)).differentiableAt (by simp) |>.hasDerivAt
  have hτ : HasDerivAt τ (deriv τ a) a :=
    (hτ_smooth.contDiffAt (hV_open.mem_nhds ha)).differentiableAt (by simp) |>.hasDerivAt
  have hw0 : w 0 = deriv ι a := by
    have he : (η 0) =ᶠ[nhds a] ι := by
      filter_upwards [hV_open.mem_nhds ha] with u hu
      exact hstart u hu
    exact (hι.congr_of_eventuallyEq he).deriv
  have hxT : η T a = ι a := by simpa [T, hfix] using hend a ha
  have hvT : v T = v 0 := by simp only [v, hxT, hstart a ha]
  have htime : fderiv ℝ F (T, a) (1, 0) = v T :=
    ((hF T hTS).comp_hasDerivAt (f := fun t : ℝ ↦ (t, a)) T
      ((hasDerivAt_id T).prodMk (hasDerivAt_const T a))).unique (hx T hTS)
  have hparam : fderiv ℝ F (T, a) (0, 1) = w T :=
    ((hF T hTS).comp_hasDerivAt (f := fun u : ℝ ↦ (T, u)) a
      ((hasDerivAt_const a T).prodMk (hasDerivAt_id a))).unique (hu T hTS)
  have hendder : deriv τ a • v T + w T = deriv P a • deriv ι a := by
    have hl := (hF T hTS).comp_hasDerivAt (f := fun u : ℝ ↦ (τ u, u)) a
      (hτ.prodMk (hasDerivAt_id a))
    have hιP : HasDerivAt ι (deriv ι a) (P a) := by simpa only [hfix] using hι
    have hr := hιP.scomp a hP
    have he : (fun u ↦ ι (P u)) =ᶠ[nhds a] (fun u ↦ η (τ u) u) := by
      filter_upwards [hV_open.mem_nhds ha] with u hu
      exact (hend u hu).symm
    have eq := hl.unique (hr.congr_of_eventuallyEq he.symm)
    have hvect : (deriv τ a, (1 : ℝ)) = deriv τ a • ((1, 0) : ℝ × ℝ) + (0, 1) := by
      ext <;> simp
    rw [hvect, map_add, map_smul, htime, hparam] at eq
    simpa only [smul_eq_mul] using eq
  have hd0 : d 0 ≠ 0 := by
    simpa only [d, v, f, hstart a ha, hw0] using htransverse a (hVI ha)
  have hdT : d T = deriv P a * d 0 := by
    have h0 := congrFun hendder 0
    have h1 := congrFun hendder 1
    rw [hvT, ← hw0] at h0 h1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1
    dsimp only [d]
    rw [hvT]
    linear_combination (v 0 0) * h1 - (v 0 1) * h0
  have hformula : deriv P a = Real.exp (B T) := by
    apply mul_right_cancel₀ hd0
    rw [← hdT, hdet, mul_comm]
  refine ⟨hformula, ?_, ?_⟩
  · rw [hformula]
    exact Real.exp_pos _
  · intro hne hz
    apply hne
    rw [hformula]
    change Real.exp (∫ t in (0 : ℝ)..τ a, Hilbert16Target.divergence X (η t a)) = 1
    rw [hz, Real.exp_zero]

end Hilbert16
