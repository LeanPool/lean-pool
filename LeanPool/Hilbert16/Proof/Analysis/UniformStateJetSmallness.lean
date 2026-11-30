/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.Compactness.Compact

/-!
# Uniform smallness near a compact family with zero state jet

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
`lem:dulac`, lines 265–267; `coord/PROOF_ROUTE.md`, Section 2, item 4.
DAG node: `G09A2A2_UniformStateJetSmallness`.

This is the elementary compactness estimate used to cut off the nonlinear remainder
in the source's parameter-dependent invariant-manifold construction. It also applies
to the affine remainder in `G09A1_SmoothSaddleEigenframe`. It uses ordinary state
derivatives on an open field domain and requires no finite-dimensionality or
completeness assumption on the parameter, state or value space.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace Hilbert16

/-- A jointly C¹ family with zero value and zero state derivative along a compact
parameter set has a uniformly small state derivative on a common neighborhood.
The resulting linear value bound holds on the original compact parameter set.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
`lem:dulac`, lines 265–267; `coord/PROOF_ROUTE.md`, Section 2, item 4.
DAG node: `G09A2A2_UniformStateJetSmallness`.

Proof (agent expansion of the source's omitted compact-uniform estimate):

1. Fix `ε > 0`. If `K` is empty, take `W = ∅` and `δ = 1`. All assertions
   involving parameters are vacuous. Otherwise use the following construction.

2. Put `F₀(p,w) = N(p,w)` and `A(q) = fderiv ℝ F₀ q`. At each `q ∈ Ω`,
   openness upgrades the C¹-on-Ω assumption to C¹ at `q`. The existing leaf
   `M_G11E_C1DifferentiableAt` gives ordinary differentiability and hence an
   actual derivative `A(q)`. Apply `M_G01Q_ContinuousFDerivOn` at order one to
   obtain continuity of `A` on `Ω` in the operator-norm topology.

3. Let `i : E →L[ℝ] Q × E` be the fixed state injection `h ↦ (0,h)`. For
   `q = (p,w) ∈ Ω`, the affine map `v ↦ (p,v)` has derivative `i` at `w`.
   Its increment is exactly `i(h)`. The Fréchet chain rule gives
   `HasFDerivAt (N p) (A(p,w).comp i) w`; uniqueness identifies this operator
   with `fderiv ℝ (N p) w`. The fiber map need only take a neighborhood of `w`
   into `Ω`, not all of `E`. Thus each derivative used below is an ordinary
   ambient derivative, not an off-domain default value of `fderiv`.

4. Restrict `A` to the subtype `Ω`. Apply the existing leaf
   `M_G09D_ContinuousOperatorComposition` to this continuous operator-valued
   map and the constant inner operator `i`. The composition is continuous on
   the subtype, hence continuous on `Ω`. By step 3 the state derivative
   `D(p,w) = fderiv ℝ (N p) w` is jointly continuous there. Its operator norm
   `b(p,w) = ‖D(p,w)‖` is therefore continuous on `Ω` as well.

5. The set `O = Ω ∩ b ⁻¹' Iio ε` is open: the strict sublevel is relatively
   open in `Ω`, and `Ω` itself is open. No continuity is asserted outside `Ω`.
   For `p ∈ K`, the domain hypothesis and vanishing state derivative give
   `(p,0) ∈ Ω` and `b(p,0) = 0 < ε`. Hence `K ×ˢ {0} ⊆ O`.

6. Apply `M_C05_CompactTube` to compact `K`, the compact state singleton `{0}`,
   and the open set `O`. Obtain open sets `W` and `S` with `K ⊆ W`, `0 ∈ S`
   and `W ×ˢ S ⊆ O`. Only these two compact sets are used; state balls need
   not be compact, and the spaces need not be finite-dimensional or complete.

7. Choose `r > 0` with `ball 0 r ⊆ S`, and set `δ = r/2 > 0`. Then
   `closedBall 0 δ ⊆ S`, including its boundary. Thus the required product
   lies in `Ω`, and its state derivative norm is strictly less than `ε`.
   The smaller radius preserves a strict bound on the closed state ball.

8. Fix `p ∈ K` and `‖w‖ ≤ δ`. The closed ball `B = closedBall 0 δ` is convex
   by the triangle inequality and contains both `0` and `w`. For every `z ∈ B`,
   the product inclusion and step 3 give ordinary differentiability of `N p`
   at `z`, while step 7 gives derivative norm at most `ε`. Apply
   `M_G09A2_ConvexDerivativeBound` with endpoints `0,w`. It yields
   `‖N(p,w) - N(p,0)‖ ≤ ε * ‖w - 0‖`. The zero-value hypothesis at `p ∈ K`
   gives the asserted bound. This last step uses `p ∈ K`, not merely `p ∈ W`.

Edge cases: empty compact sets, zero-dimensional spaces, and state points on the
closed-ball boundary are included. The zero remainder satisfies the conclusion.
For `N(p,w) = p` with real spaces and `K = {0}`, the derivative is zero everywhere,
but the value bound cannot extend to all parameters in any open `W` containing `K`.
With noncompact `K = ℝ`, the family `N(p,w) = p*w²` shows why a uniform state radius
cannot be inferred without compactness. The identity state map shows why the zero
state derivative is required. Strict positivity of `ε` is essential even for the
zero map, since the derivative bound is strict. No global-domain or higher-order
regularity assumption is introduced.
-/
theorem uniformStateJetSmallness
    {Q E F : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Set Q) (hK : IsCompact K)
    (Ω : Set (Q × E)) (hΩ : IsOpen Ω)
    (hzero_mem : ∀ p ∈ K, (p, (0 : E)) ∈ Ω)
    (N : Q → E → F)
    (hN : ContDiffOn ℝ 1 (fun q : Q × E ↦ N q.1 q.2) Ω)
    (hNzero : ∀ p ∈ K, N p 0 = 0)
    (hNderiv : ∀ p ∈ K, fderiv ℝ (N p) 0 = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (W : Set Q) (δ : ℝ),
      IsOpen W ∧ K ⊆ W ∧ 0 < δ ∧
      W ×ˢ Metric.closedBall (0 : E) δ ⊆ Ω ∧
      (∀ p ∈ W, ∀ w : E, ‖w‖ ≤ δ → ‖fderiv ℝ (N p) w‖ < ε) ∧
      (∀ p ∈ K, ∀ w : E, ‖w‖ ≤ δ → ‖N p w‖ ≤ ε * ‖w‖) := by
  let A := fderiv ℝ (fun q : Q × E ↦ N q.1 q.2)
  let i : E →L[ℝ] Q × E := ContinuousLinearMap.inr ℝ Q E
  have hd (p : Q) (w : E) (hw : (p, w) ∈ Ω) :
      HasFDerivAt (N p) ((A (p, w)).comp i) w :=
    (hN.contDiffAt (hΩ.mem_nhds hw)).differentiableAt_one.hasFDerivAt.comp w
      (hasFDerivAt_prodMk_right p w)
  have hA : ContinuousOn A Ω := hN.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hD : ContinuousOn (fun q : Q × E ↦ fderiv ℝ (N q.1) q.2) Ω :=
    (hA.clm_comp (continuousOn_const (c := i))).congr
      (fun q hq ↦ (hd q.1 q.2 hq).fderiv)
  let O := Ω ∩ (fun q : Q × E ↦ ‖fderiv ℝ (N q.1) q.2‖) ⁻¹' Iio ε
  have hO : IsOpen O := hD.norm.isOpen_inter_preimage hΩ isOpen_Iio
  have hKO : K ×ˢ ({0} : Set E) ⊆ O := by
    rintro ⟨p, w⟩ ⟨hp, hw⟩
    have hw0 : w = 0 := mem_singleton_iff.mp hw
    subst w
    refine ⟨hzero_mem p hp, ?_⟩
    change ‖fderiv ℝ (N p) 0‖ < ε
    simpa only [hNderiv p hp, norm_zero] using hε
  obtain ⟨W, S, hW, hS, hKW, h0S, hWS⟩ :=
    generalized_tube_lemma hK (isCompact_singleton (x := (0 : E))) hO hKO
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.mp hS 0 (h0S (mem_singleton 0))
  let δ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hball (w : E) (hw : ‖w‖ ≤ δ) : w ∈ S := by
    apply hrS
    rw [Metric.mem_ball, dist_zero_right]
    exact hw.trans_lt (half_lt_self hr)
  have htube : W ×ˢ Metric.closedBall (0 : E) δ ⊆ Ω := by
    rintro ⟨p, w⟩ ⟨hp, hw⟩
    exact (hWS ⟨hp, hball w (by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hw)⟩).1
  have hsmall (p : Q) (hp : p ∈ W) (w : E) (hw : ‖w‖ ≤ δ) :
      ‖fderiv ℝ (N p) w‖ < ε :=
    (hWS (show (p, w) ∈ W ×ˢ S from ⟨hp, hball w hw⟩)).2
  refine ⟨W, δ, hW, hKW, hδ, htube, hsmall, ?_⟩
  intro p hp w hw
  have hdiff : ∀ z ∈ Metric.closedBall (0 : E) δ, DifferentiableAt ℝ (N p) z :=
    fun z hz ↦ (hd p z (htube ⟨hKW hp, hz⟩)).differentiableAt
  have hbound : ∀ z ∈ Metric.closedBall (0 : E) δ, ‖fderiv ℝ (N p) z‖ ≤ ε := by
    intro z hz
    exact (hsmall p (hKW hp) z (by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz)).le
  have hmean := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (convex_closedBall (0 : E) δ)
    (Metric.mem_closedBall_self hδ.le)
    (show w ∈ Metric.closedBall (0 : E) δ by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hw)
  simpa only [hNzero p hp, sub_zero] using hmean

end Hilbert16
