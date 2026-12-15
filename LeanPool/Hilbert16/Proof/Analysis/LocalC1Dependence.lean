/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.LocalPicardBounds
public import LeanPool.Hilbert16.Proof.Analysis.LinearVolterraDependence
public import LeanPool.Hilbert16.Proof.Analysis.PicardStateDerivative
public import LeanPool.Hilbert16.Proof.Analysis.JointC1FromTimeState
public import LeanPool.Hilbert16.Proof.Analysis.ContinuousEndpointUniqueness
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Local C¹ dependence of a finite-dimensional autonomous ODE

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4,
lines 265–267 (variational equation) and 269–274 (regular transitions);
`coord/PROOF_ROUTE.md`, Section 2, item 4. DAG node: `G09D_LocalC1Dependence`.

This is the C¹ base of the source's local smooth-flow argument. The vector field is
only C¹ on an open state domain. The initial-state derivative is identified with a
continuous-coefficient Volterra solution, without applying a C¹ existence theorem to
the generally only continuous prolonged field `(X, DX * J)`.

The solution is a total function of time and initial state, with assertions restricted
to one open product. Its ordinary initial-state derivative is used directly, so no
second notion of a variational derivative or supplied flow structure is introduced.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace Hilbert16

/-- A C¹ autonomous vector field on a finite-dimensional open domain has a jointly
C¹ local solution map, its continuous initial-state derivative, and the first
variational equation on the same open product.

Source: §2.4, lines 265–267 and 269–274, of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`; `coord/PROOF_ROUTE.md`,
Section 2, item 4; the seven proof steps of `G09D_LocalC1Dependence`.

The standing assumptions are exactly finite dimensionality, an open domain, C¹
regularity of the field there, and a base point in that domain. No nonvanishing,
completeness of the flow, or invariance of the initial neighborhood is required.
The time interval contains both positive and negative times. No assertion concerns
the arbitrary extensions of `Φ` or its total `fderiv` outside the open product.

Here `J t x` is literally `fderiv ℝ (Φ t) x`; the slice `HasFDerivAt` clause certifies
its derivative meaning, and the full `HasFDerivAt` clause gives the linear map
`(τ,v) ↦ τ • X (Φ t x) + J t x v`. The uniqueness clause compares a continuous
trajectory solving the ODE on the interior of any order-connected interval containing
zero. It includes endpoints and singleton intervals and compares only on the common
time domain. In particular it applies to every solution on the entire local interval.

Proof (to be formalized in stage 3):

1. `G09D_LocalPicardBounds` supplies positive radii `r<a`, a time `h>0`, constants
   `M,L≥0`, and one jointly continuous Picard family on `[-h,h] × closedBall x₀ r`.
   All its trajectories stay in the compact convex ball `B=closedBall x₀ a ⊆ Ω`,
   satisfy the integral equation and the time ODE in the interior, and obey
   `‖Φ(t,x)-Φ(t,w)‖ ≤ C‖x-w‖`, where `q=hL<1/2` and `C=(1-q)⁻¹`.
   Set `U=ball x₀ r`. Retain these same trajectories and their range control.

2. Put `A(x,t)=DX(Φ(t,x))`. The ordinary derivative `DX` is continuous on the open
   domain, so `A` is jointly continuous and its norm is bounded by `L` on the product.
   `G09D_LinearVolterraDependence` gives one jointly continuous operator family `V`
   satisfying `V(x,t)=Id+∫₀ᵗ A(x,u)∘V(x,u) du`, `‖V(x,·)‖∞≤C`, and `∂t V=A V`.
   This construction requires no derivative of `DX` and precedes the identification
   of `V` as an initial-state derivative.

3. Given `ε>0`, apply `G09D_UniformFirstOrderRemainder` to `X` on `B` to obtain one
   `δ>0`. For `x,x+v∈U` and `C‖v‖<δ`, let `d_v(t)=Φ(t,x+v)-Φ(t,x)`.
   Its norm is at most `C‖v‖`. Both endpoints and their segment lie in `B`, so
   `R_v(t)=X(Φ(t,x+v))-X(Φ(t,x))-A(x,t)d_v(t)` has norm at most `ε C‖v‖`,
   uniformly in time and in every vector direction.

4. Subtract the two nonlinear integral equations and the linear one applied to `v`.
   For `e_v(t)=d_v(t)-V(x,t)v`, the initial terms cancel and
   `e_v(t)=∫₀ᵗ (A(x,u)e_v(u)+R_v(u)) du`. All integrands are continuous.
   `M_G09D_IntervalIntegralNorm`, including reversed intervals, gives
   `‖e_v‖∞ ≤ hL‖e_v‖∞ + hε C‖v‖`, hence `‖e_v‖∞ ≤ h C² ε‖v‖`.
   Since `ε` is arbitrary, this is an `o(‖v‖)` estimate uniform on `[-h,h]`.
   Thus `HasFDerivAt (Φ t) (V(x,t)) x` holds at every `x∈U` and every such `t`.
   Uniqueness of the derivative identifies `V(x,t)` with the displayed `J t x`.

5. At an interior point `(t,x)`, split a simultaneous increment into a time increment
   at `x+v`, followed by an initial-state increment at time `t`. After subtracting
   `τ X(Φ(t,x))+J(t,x)v`, the latter error is `o(‖v‖)` by step 4. The former is
   `∫ₜᵗ⁺τ (X(Φ(u,x+v))-X(Φ(t,x))) du`. Joint continuity bounds its norm by
   `|τ|` times a quantity tending to zero with `(τ,v)`. These errors are
   `o(max(|τ|,‖v‖))`, also when either increment vanishes. This gives exactly the
   full continuous linear derivative in the statement.

6. The full derivative is continuous in operator norm because `X∘Φ` and `J` are
   jointly continuous and the continuous-linear-map operations are continuous.
   Apply `M_G09D_LocalC1Criterion` pointwise on the open product to obtain joint C¹
   regularity. Step 2, after the identification from step 4, gives `J 0 x=Id` and
   the asserted time derivative of `J`. No smoothness of evaluation on a space of
   merely continuous paths is used.

7. Fix a comparison trajectory `y` on an order-connected interval `K` containing
   zero, and a time `t∈K∩(-h,h)`. The closed segment between zero and `t` lies
   in both time domains. If `t=0`, use the initial identities. Otherwise the union
   of the two trajectory images of this segment is compact and contained in `Ω`.
   `M_G05_C1LipschitzNeighborhood` and `M_G05_LocalLipschitzOnCompact` give one
   Lipschitz bound for `X` on this union, without any convexity assumption on `Ω`.
   On the interior segment the comparison ODE holds. At its initial endpoint zero,
   continuity of `y` and of `X` makes `deriv y` tend to `X(y 0)` from the relevant
   side. `M_G09D_RightDerivativeExtension` or `M_G09D_LeftDerivativeExtension`
   therefore supplies the needed endpoint one-sided derivative, even when zero is
   an endpoint of `K`. Apply `M_G14_ODEUniqueOnClosedInterval` for `t>0` and
   `M_G11A_ODEUniqueOnClosedIntervalLeft` for `t<0`. This gives equality through
   the final endpoint, where only continuity is needed. Since `t` was arbitrary,
   the trajectories agree on the entire common time domain.
-/
theorem localC1Dependence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set E) (X : E → E) (x₀ : E)
    (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ 1 X Ω) (hx₀ : x₀ ∈ Ω) :
    ∃ (h : ℝ) (U : Set E) (Φ : ℝ → E → E),
      let I : Set ℝ := Ioo (-h) h
      let J : ℝ → E → (E →L[ℝ] E) := fun t x ↦ fderiv ℝ (Φ t) x
      0 < h ∧ IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ω ∧
      ContDiffOn ℝ 1 (fun z : ℝ × E ↦ Φ z.1 z.2) (I ×ˢ U) ∧
      (∀ x ∈ U, Φ 0 x = x) ∧
      (∀ t ∈ I, ∀ x ∈ U, Φ t x ∈ Ω) ∧
      (∀ t ∈ I, ∀ x ∈ U, HasDerivAt (fun u ↦ Φ u x) (X (Φ t x)) t) ∧
      (∀ t ∈ I, ∀ x ∈ U, HasFDerivAt (Φ t) (J t x) x) ∧
      ContinuousOn (fun z : ℝ × E ↦ J z.1 z.2) (I ×ˢ U) ∧
      (∀ x ∈ U, J 0 x = ContinuousLinearMap.id ℝ E ∧
        ∀ t ∈ I, HasDerivAt (fun u ↦ J u x)
          ((fderiv ℝ X (Φ t x)).comp (J t x)) t) ∧
      (∀ t ∈ I, ∀ x ∈ U,
        HasFDerivAt (fun z : ℝ × E ↦ Φ z.1 z.2)
          ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (X (Φ t x)) +
            (J t x).comp (ContinuousLinearMap.snd ℝ ℝ E)) (t, x)) ∧
      (∀ x ∈ U, ∀ K : Set ℝ, OrdConnected K → (0 : ℝ) ∈ K →
        ∀ y : ℝ → E, ContinuousOn y K →
          (∀ t ∈ interior K, HasDerivAt y (X (y t)) t) →
          (∀ t ∈ K, y t ∈ Ω) → y 0 = x →
          ∀ t ∈ K ∩ I, y t = Φ t x) := by
  obtain ⟨a, r, h, M, L, Φ, ha, hr, hh, hM, hL, hra, hm, hsmall,
    hB, hBΩ, hBX, hDX, hLip, hΦ, hzero, hrange, heq, htime, hbound⟩ :=
    localPicardBounds Ω X x₀ hΩ hX hx₀
  let U : Set E := Metric.ball x₀ r
  have hU : IsOpen U := Metric.isOpen_ball
  have hsub : U ⊆ Metric.closedBall x₀ r := Metric.ball_subset_closedBall
  have hUΩ : U ⊆ Ω := fun x hx ↦
    hBΩ (Metric.closedBall_subset_closedBall hra.le (hsub hx))
  have hsmall' : h * L < 1 := lt_trans hsmall (by norm_num)
  have hΦU : ContinuousOn (fun z : ℝ × E ↦ Φ z.1 z.2) (Icc (-h) h ×ˢ U) :=
    hΦ.mono (Set.prod_mono Subset.rfl hsub)
  have hswap : ContinuousOn (fun z : E × ℝ ↦ Φ z.2 z.1) (U ×ˢ Icc (-h) h) :=
    hΦU.comp (continuous_snd.prodMk continuous_fst).continuousOn
      (fun _ hz ↦ ⟨hz.2, hz.1⟩)
  let A : E → ℝ → E →L[ℝ] E := fun x t ↦ fderiv ℝ X (Φ t x)
  have hA : ContinuousOn (fun z : E × ℝ ↦ A z.1 z.2) (U ×ˢ Icc (-h) h) :=
    (hX.continuousOn_fderiv_of_isOpen hΩ le_rfl).comp hswap
      (fun z hz ↦ hBΩ (hrange z.2 hz.2 z.1 (hsub hz.1)))
  obtain ⟨V, hV, hVzero, hVeq, hVbound, hVsup, hVtime, hVcomp, hVunique⟩ :=
    linearVolterraDependence U h L A hU hh hL hsmall' hA
      (fun x hx t ht ↦ hDX _ (hrange t ht x (hsub hx)))
  have hstate : ∀ t ∈ Icc (-h) h, ∀ x ∈ U, HasFDerivAt (Φ t) (V x t) x :=
    picardStateDerivative Ω (Metric.closedBall x₀ a) U X h L (1 - h * L)⁻¹ Φ V
      hΩ hX hB (convex_closedBall x₀ a) hBΩ hU hh hL hsmall'
      (inv_nonneg.mpr (sub_nonneg.mpr hsmall'.le)) hDX hΦU
      (fun t ht x hx ↦ hrange t ht x (hsub hx))
      (fun t ht x hx ↦ heq t ht x (hsub hx))
      (fun t ht x hx w hw ↦ hbound t ht x (hsub hx) w (hsub hw)) hV hVeq
  have hJ (t : ℝ) (ht : t ∈ Icc (-h) h) (x : E) (hx : x ∈ U) :
      fderiv ℝ (Φ t) x = V x t := (hstate t ht x hx).fderiv
  have hJcont : ContinuousOn (fun z : ℝ × E ↦ fderiv ℝ (Φ z.1) z.2)
      (Icc (-h) h ×ˢ U) := by
    have hc := hV.comp (continuous_snd.prodMk continuous_fst).continuousOn
      (show MapsTo (fun z : ℝ × E ↦ (z.2, z.1)) (Icc (-h) h ×ˢ U)
        (U ×ˢ Icc (-h) h) from fun _ hz ↦ ⟨hz.2, hz.1⟩)
    exact hc.congr (fun z hz ↦ hJ z.1 hz.1 z.2 hz.2)
  have hΦopen : ContinuousOn (fun z : ℝ × E ↦ Φ z.1 z.2) (Ioo (-h) h ×ˢ U) :=
    hΦU.mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hJopen := hJcont.mono (Set.prod_mono Ioo_subset_Icc_self (Subset.rfl : U ⊆ U))
  have hfield : ContinuousOn (fun z : ℝ × E ↦ X (Φ z.1 z.2))
      (Ioo (-h) h ×ˢ U) := hX.continuousOn.comp hΦopen
        (fun z hz ↦ hBΩ (hrange z.1 (Ioo_subset_Icc_self hz.1) z.2 (hsub hz.2)))
  have hstateJ : ∀ t ∈ Ioo (-h) h, ∀ x ∈ U,
      HasFDerivAt (Φ t) (fderiv ℝ (Φ t) x) x :=
    fun t ht x hx ↦ (hstate t (Ioo_subset_Icc_self ht) x hx).differentiableAt.hasFDerivAt
  obtain ⟨hC1, hfull⟩ := jointC1FromTimeState (Ioo (-h) h) U Φ
    (fun t x ↦ X (Φ t x)) (fun t x ↦ fderiv ℝ (Φ t) x)
    isOpen_Ioo hU hfield hJopen
    (fun t ht x hx ↦ htime t ht x (hsub hx)) hstateJ
  refine ⟨h, U, Φ, hh, hU, Metric.mem_ball_self hr, hUΩ, hC1,
    (fun x hx ↦ hzero x (hsub hx)),
    (fun t ht x hx ↦ hBΩ (hrange t (Ioo_subset_Icc_self ht) x (hsub hx))),
    (fun t ht x hx ↦ htime t ht x (hsub hx)), hstateJ, hJopen, ?_, hfull, ?_⟩
  · intro x hx
    have h0 : (0 : ℝ) ∈ Icc (-h) h := ⟨by linarith, hh.le⟩
    refine ⟨(hJ 0 h0 x hx).trans (hVzero x hx), ?_⟩
    intro t ht
    have hd := hVtime x hx t ht
    have heqV : Filter.EventuallyEq (nhds t)
        (fun u ↦ fderiv ℝ (Φ u) x) (V x) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      exact hJ u (Ioo_subset_Icc_self hu) x hx
    simpa only [A, hJ t (Ioo_subset_Icc_self ht) x hx] using
      hd.congr_of_eventuallyEq heqV
  · intro x hx K hK hKzero y hy hyode hyrange hyzero
    let S : Set ℝ := K ∩ Ioo (-h) h
    have hS : OrdConnected S := hK.inter ordConnected_Ioo
    have h0 : (0 : ℝ) ∈ S := ⟨hKzero, by constructor <;> linarith⟩
    have hpath : ContinuousOn (fun t ↦ Φ t x) (Ioo (-h) h) :=
      hΦopen.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ ht ↦ ⟨ht, hx⟩)
    have hunique := continuousEndpointUniqueness Ω X hΩ hX S hS 0 h0 y (fun t ↦ Φ t x)
      (hy.mono inter_subset_left) (hpath.mono inter_subset_right)
      (fun _ ht ↦ hyrange _ ht.1)
      (fun t ht ↦ hBΩ (hrange t (Ioo_subset_Icc_self ht.2) x (hsub hx)))
      (fun t ht ↦ hyode t (interior_mono inter_subset_left ht))
      (fun t ht ↦ htime t (interior_subset ht).2 x (hsub hx))
      (hyzero.trans (hzero x (hsub hx)).symm)
    exact hunique

end Hilbert16
