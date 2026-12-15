/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Analysis.SmoothODEDependence
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import LeanPool.Hilbert16.Proof.Analysis.RegularTubeConstruction
public import LeanPool.Hilbert16.Proof.Analysis.TubeInverseVector
public import LeanPool.Hilbert16.Proof.Analysis.TubeCoordinateAffine

/-!
# Embedded tubes along compact regular orbit segments

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–280;
`coord/PROOF_ROUTE.md`, Section 2, items 4–5. DAG node: `G11A_EmbeddedRegularTube`.

The source calls its composed passage a first return without giving the supporting
regular-tube argument. This generic theorem supplies that omitted ingredient. The plane
is `ℝ × ℝ` and the parameter space is any finite-dimensional real normed space. The
construction uses the original autonomous ODE and its physical time. Its inverse is an
actual Mathlib `OpenPartialHomeomorph`, with smoothness on the entire open source and target.
The parameter is retained in the augmented map, giving one jointly smooth family of tubes.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace Hilbert16

/-- A buffered injective regular orbit segment and a transverse section admit a common
smooth embedded tube for all nearby parameters, confined to any specified open neighborhood.

Source: §2.4, proof of `thm:host`, lines 269–280, and `coord/PROOF_ROUTE.md`, Section 2,
items 4–5. The eleven proof steps of `G11A_EmbeddedRegularTube` expand the omitted argument.

The reference solution is given on the open time set `J₀`, which contains the closed
buffered interval `[a-η,b+η]`. Its image there is in `U`, and the original open field
domain `Ω` contains `{0} × U`. The prescribed confinement set `O` need contain only
`γ '' [a,b]`. The output interval `I=(A,B)` is strictly inside the buffered interval and
contains `[a,b]`. The section radius is reduced from `r₀` to `δ`; write `J=(-δ,δ)`.

The augmented chart sends `(p,(t,r))` to `(p,Ψ p t r)` on exactly `V × (I × J)`.
Its inverse retains the parameter and returns physical time and transverse coordinate.
Both the augmented chart and its fixed-parameter slices are smooth with smooth inverses.
The section equality concerns the entire restricted section `σ '' J`, including negative
section coordinates. Every point of either nonzero-time half of the tube avoids it.

The orbit clause permits any real interval `L`, with continuity on `L` and the ODE on
its interior. The inverse coordinate derivative is `(1,0)` on the interior, and the
affine time/constant transverse identities hold also at any included endpoints. Empty
and singleton intervals are allowed. No field completeness or infinite-time assertion
is made. The map values outside their displayed domains are merely total extensions.

Proof:

1. Intersect `J₀`, `(a-η,b+η)`, and the preimage of `O` under `γ`. This is open near
   `[a,b]`: the ODE gives continuity on `J₀`. Apply M_G11_CompactOpenMargin to choose
   `κ>0` so `[a-κ,b+κ]` and a slightly larger closed interval lie in this intersection.
   The reference is still injective and regular there. Use the inner time interval
   `(a-κ/2,b+κ/2)` at the end. Thus confinement does not require `O` to contain the
   whole original buffered arc.

2. Lift `Ω` to `{(p,t,z) | (p,z) ∈ Ω}` and use the field `F(p,t,z)=X(p,z)`.
   G09D_SmoothODEDependence at initial time zero constructs the jointly smooth actual
   solution `Φ(p,s,ξ;t)` near the reference initial data on a common open time interval.
   Define `Ψ(p,t,r)=Φ(p,0,σ(r);t)`. The initial point lies in the solution domain since
   `σ(0)=γ(0)`. Shrink parameters and the section interval and use
   C08_CompactProductNeighborhood to retain all times in the buffered compact arc.
   The initial identity, the ODE and `Ψ(0,t,0)=γ(t)` follow from G09D and uniqueness.

3. Fix a reference time `t`. Write `F_t(ξ)=Φ(0,0,ξ;t)`. Apply G09D again along the
   reference arc, with initial time `t` and state `γ(t)`, and evaluate at time zero
   to obtain a smooth backward map `B_t`. Continuity lets the two state neighborhoods
   shrink so both compositions are defined. Solutions with the same value at time
   `t` agree on the common connected interval containing zero and `t`, by G09D.
   Therefore `B_t(F_t(ξ))=ξ` and `F_t(B_t(y))=y` locally. Their differentiated identities
   show that `D F_t` and `D B_t` are inverse continuous linear equivalences.

4. For small `h`, the path `u ↦ γ(u+h)` solves the same autonomous equation on the
   interval joining zero to `t`, using the buffer. Uniqueness gives
   `F_t(γ(h))=γ(t+h)`. Differentiating at zero proves
   `D F_t(γ(0))[X(0,γ(0))]=X(0,γ(t))`. The two columns of `D_(t,r) Ψ` at `(0,t,0)`
   are consequently `D F_t` applied to `X(0,γ(0))` and `σ'(0)`. They are independent
   by the given transverse determinant and step 3, so the spatial determinant is
   nonzero along the whole buffered compact arc.

5. Put `H(p,t,r)=(p,Ψ(p,t,r))`. Its derivative is block triangular:
   `(v,w) ↦ (v,Cv+Bw)`, with `B=D_(t,r) Ψ`. Its inverse where `B` is invertible is
   `(v,z) ↦ (v,B⁻¹(z-Cv))`. Apply M_G11_C1InverseChartSource at each `(0,t,0)` to
   obtain a local open inverse chart. Joint smoothness gives ambient continuity and
   continuity of the spatial determinant. Its nonzero locus is an open neighborhood
   of the entire central arc. Local invertibility alone is not yet tube injectivity.

6. On the compact set `C={(0,t,0) | t ∈ [a-κ,b+κ]}`, the map `H` is injective by
   reference injectivity. It is continuous at every point of `C`, and step 5 gives
   local injectivity there. Apply M_G11A_CompactInjectiveNeighborhood, exactly
   `Set.InjOn.exists_isOpen_superset`, to obtain one open neighborhood of `C` on which
   `H` is injective. The augmented map includes the parameters, so this single
   application controls all nearby parameters rather than separate parameter slices.

7. Intersect that neighborhood with the original solution domain, the nonzero
   determinant locus and `Ψ⁻¹(O)`. Each contains `C`. Reorder the coordinates as
   `((p,r),t)` and apply C08 to obtain a common open parameter neighborhood `V` and
   `0<δ<r₀` working for all buffered compact times. Restrict time to the inner interval
   `I=(A,B)` from step 1. All asserted domain, confinement and injectivity properties
   now hold on the open product `V × (I × J)`, where `J=(-δ,δ)`.

8. At every point of this product apply the C1 inverse-chart theorem again, and
   restrict the chart to the product. These local images are open and cover its image.
   Global injectivity makes their local inverses agree on overlaps, giving an actual
   continuous inverse and an open partial homeomorphism `e`. At every image point,
   M_G11A_SmoothInverseChart applies to its local chart, its derivative equivalence
   and the smooth forward map. The agreed inverse is therefore smooth at every point
   of the same open target. This proves full smooth inverse regularity without an
   intersection of infinitely many order-dependent neighborhoods.

9. The first component of `H` is `p`, so both inverse identities force the inverse
   to preserve `p`. Slice the open target at fixed `p` to get an open spatial tube.
   Restrict the forward and inverse maps to this slice to get the smooth spatial
   diffeomorphism and the displayed image and injectivity assertions. Differentiating
   the ODE identity yields `D H[0,1,0]=(0,X(p,Ψ))`. Differentiating `H⁻¹ ∘ H=id`
   shows that the inverse time/transverse differential sends `X(p,z)` to `(1,0)`.
   In particular the field is nonzero throughout the tube, since this image is nonzero.

10. For an actual orbit `ζ` inside a fixed tube, the chain rule gives derivative
    `(1,0)` for its inverse coordinates. The derivative of the pair consisting of
    time-coordinate minus elapsed time and transverse-coordinate is zero. Apply
    M_G11A_ConstOnOpenOfDerivZero on the interior of its interval. If the interval
    has two distinct points, its interior is nonempty and every included endpoint
    is in its closure, so continuity extends the equality to those endpoints. For
    an empty or singleton interval the equality is immediate. This proves the orbit
    clause on all of `L`, while the derivative clause only concerns its interior.

11. Time zero belongs to `I`, and `Ψ(p,0,r)=σ(r)` for all `r∈J`. The inverse identities
    therefore give `e.symm(p,σ(r))=(p,(0,r))`. Conversely every target point with zero
    time coordinate equals `Ψ(p,0,r)=σ(r)` for its transverse coordinate `r∈J`.
    Finally, `Ψ(p,t,r)=σ(s)=Ψ(p,0,s)` would force `(t,r)=(0,s)` by injectivity.
    Thus every nonzero-time tube point avoids the whole chosen section. This completes
    the tube assertion without any assumption of periodicity or first return.
-/
theorem embeddedRegularTube
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (U : Set (ℝ × ℝ)) (Ω : Set (Q × (ℝ × ℝ)))
    (X : Q → (ℝ × ℝ) → (ℝ × ℝ)) (hΩ : IsOpen Ω)
    (hX : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ X z.1 z.2) Ω)
    (hUΩ : ∀ z ∈ U, (0, z) ∈ Ω)
    (a b η : ℝ) (ha : a < 0) (hb : 0 < b) (hη : 0 < η)
    (J₀ : Set ℝ) (hJ₀ : IsOpen J₀) (hbuffer : Icc (a - η) (b + η) ⊆ J₀)
    (γ : ℝ → ℝ × ℝ)
    (hγode : ∀ t ∈ J₀, HasDerivAt γ (X 0 (γ t)) t)
    (hγU : MapsTo γ (Icc (a - η) (b + η)) U)
    (hγregular : ∀ t ∈ Icc (a - η) (b + η), X 0 (γ t) ≠ 0)
    (hγinj : InjOn γ (Icc (a - η) (b + η)))
    (r₀ : ℝ) (hr₀ : 0 < r₀) (σ : ℝ → ℝ × ℝ)
    (hσ : ContDiffOn ℝ ∞ σ (Ioo (-r₀) r₀))
    (hσembedding : Topology.IsEmbedding (fun r : Ioo (-r₀) r₀ ↦ σ r))
    (hσU : MapsTo σ (Ioo (-r₀) r₀) U) (hσbase : σ 0 = γ 0)
    (htransverse : (X 0 (σ 0)).1 * (deriv σ 0).2 -
      (X 0 (σ 0)).2 * (deriv σ 0).1 ≠ 0)
    (O : Set (ℝ × ℝ)) (hO : IsOpen O) (hγO : MapsTo γ (Icc a b) O) :
    ∃ (V : Set Q) (δ A B : ℝ) (Ψ : Q → ℝ → ℝ → ℝ × ℝ)
      (e : OpenPartialHomeomorph (Q × (ℝ × ℝ)) (Q × (ℝ × ℝ))),
      let I : Set ℝ := Ioo A B
      let J : Set ℝ := Ioo (-δ) δ
      IsOpen V ∧ (0 : Q) ∈ V ∧ 0 < δ ∧ δ < r₀ ∧
      a - η < A ∧ A < a ∧ b < B ∧ B < b + η ∧
      e.source = V ×ˢ (I ×ˢ J) ∧
      (∀ z ∈ e.source, e z = (z.1, Ψ z.1 z.2.1 z.2.2)) ∧
      (∀ z ∈ e.target, (e.symm z).1 = z.1) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ Ψ z.1 z.2.1 z.2.2) e.source ∧
      (∀ p ∈ V, ∀ r ∈ J, Ψ p 0 r = σ r) ∧
      (∀ t ∈ I, Ψ 0 t 0 = γ t) ∧
      (∀ p ∈ V, ∀ t ∈ I, ∀ r ∈ J,
        HasDerivAt (fun u ↦ Ψ p u r) (X p (Ψ p t r)) t ∧
        (p, Ψ p t r) ∈ Ω ∧ Ψ p t r ∈ O ∧ X p (Ψ p t r) ≠ 0) ∧
      (∀ p ∈ V,
        IsOpen {z : ℝ × ℝ | (p, z) ∈ e.target} ∧
        InjOn (fun tr : ℝ × ℝ ↦ Ψ p tr.1 tr.2) (I ×ˢ J) ∧
        (fun tr : ℝ × ℝ ↦ Ψ p tr.1 tr.2) '' (I ×ˢ J) =
          {z : ℝ × ℝ | (p, z) ∈ e.target} ∧
        ContDiffOn ℝ ∞ (fun tr : ℝ × ℝ ↦ Ψ p tr.1 tr.2) (I ×ˢ J) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ (e.symm (p, z)).2)
          {z : ℝ × ℝ | (p, z) ∈ e.target}) ∧
      (∀ p ∈ V, ∀ r ∈ J, e.symm (p, σ r) = (p, (0, r))) ∧
      (∀ p ∈ V, σ '' J =
        {z : ℝ × ℝ | (p, z) ∈ e.target ∧ (e.symm (p, z)).2.1 = 0}) ∧
      (∀ p ∈ V, ∀ t ∈ I, ∀ r ∈ J, t ≠ 0 → Ψ p t r ∉ σ '' J) ∧
      (∀ p ∈ V, ∀ (L : Set ℝ) (ζ : ℝ → ℝ × ℝ),
        OrdConnected L → ContinuousOn ζ L →
        (∀ t ∈ L, (p, ζ t) ∈ e.target) →
        (∀ t ∈ interior L, HasDerivAt ζ (X p (ζ t)) t) →
        (∀ t ∈ interior L,
          HasDerivAt (fun u ↦ (e.symm (p, ζ u)).2) (1, 0) t) ∧
        (∀ u ∈ L, ∀ v ∈ L, (e.symm (p, ζ v)).2 =
          ((e.symm (p, ζ u)).2.1 + (v - u), (e.symm (p, ζ u)).2.2))) := by
  obtain ⟨V, δ, A, B, Ψ, e, hV, h0, hδ, hδr, hAbuf, hA, hB, hBbuf,
    hsource, hforward, he, hi, hstart, href, hode⟩ :=
    regularTubeConstruction U Ω X hΩ hX hUΩ a b η ha hb hη J₀ hJ₀ hbuffer
      γ hγode hγU hγregular hγinj r₀ hr₀ σ hσ hσembedding hσU hσbase htransverse O hO hγO
  let I : Set ℝ := Ioo A B
  let J : Set ℝ := Ioo (-δ) δ
  have hmem (p : Q) (hp : p ∈ V) (tr : ℝ × ℝ) (htr : tr ∈ I ×ˢ J) :
      (p, tr) ∈ e.source := by rw [hsource]; exact ⟨hp, htr⟩
  have hback : ∀ z ∈ e.target, (e.symm z).1 = z.1 := by
    intro z hz
    have h := e.right_inv hz
    rw [hforward _ (e.map_target hz)] at h
    simpa only using congrArg (fun w : Q × (ℝ × ℝ) ↦ w.1) h
  have hcoords (p : Q) (z : ℝ × ℝ) (hz : (p, z) ∈ e.target) :
      (e.symm (p, z)).2 ∈ I ×ˢ J ∧
        Ψ p (e.symm (p, z)).2.1 (e.symm (p, z)).2.2 = z := by
    have hs := e.map_target hz
    have h := e.right_inv hz
    rw [hforward _ hs, hback _ hz] at h
    rw [hsource] at hs
    exact ⟨hs.2, congrArg Prod.snd h⟩
  have hΨ : ContDiffOn ℝ ∞
      (fun z : Q × (ℝ × ℝ) ↦ Ψ z.1 z.2.1 z.2.2) e.source :=
    he.snd.congr (fun z hz ↦ (congrArg Prod.snd (hforward z hz)).symm)
  have hv (p : Q) (hp : p ∈ V) (t : ℝ) (ht : t ∈ I) (r : ℝ) (hr : r ∈ J) :=
    tubeInverseVector V I J isOpen_Ioo X Ψ e hsource hforward hi
      (fun p hp t ht r hr ↦ (hode p hp t ht r hr).1) p hp t ht r hr
  have hI0 : (0 : ℝ) ∈ I := ⟨hA.trans ha, hb.trans hB⟩
  have hsection (p : Q) (hp : p ∈ V) (r : ℝ) (hr : r ∈ J) :
      e.symm (p, σ r) = (p, (0, r)) := by
    rw [← hstart p hp r hr, ← hforward _ (hmem p hp (0, r) ⟨hI0, hr⟩)]
    exact e.left_inv (hmem p hp (0, r) ⟨hI0, hr⟩)
  refine ⟨V, δ, A, B, Ψ, e, hV, h0, hδ, hδr, hAbuf, hA, hB, hBbuf,
    hsource, hforward, hback, he, hi, hΨ, hstart, href, ?_, ?_, hsection, ?_, ?_, ?_⟩
  · intro p hp t ht r hr
    refine ⟨(hode p hp t ht r hr).1, (hode p hp t ht r hr).2.1,
      (hode p hp t ht r hr).2.2, ?_⟩
    intro hzero
    have h := hv p hp t ht r hr
    rw [hzero] at h
    change (fderiv ℝ e.symm (p, Ψ p t r)) (0 : Q × (ℝ × ℝ)) = _ at h
    rw [map_zero] at h
    have hbad := congrArg (fun w : Q × (ℝ × ℝ) ↦ w.2.1) h
    norm_num at hbad
  · intro p hp
    refine ⟨e.open_target.preimage (continuous_const.prodMk continuous_id), ?_, ?_, ?_, ?_⟩
    · intro tr htr uv huv h
      have hh : e (p, tr) = e (p, uv) := by
        rw [hforward _ (hmem p hp tr htr), hforward _ (hmem p hp uv huv)]
        exact congrArg (fun z : ℝ × ℝ ↦ (p, z)) h
      exact congrArg Prod.snd (e.injOn (hmem p hp tr htr) (hmem p hp uv huv) hh)
    · ext z
      constructor
      · rintro ⟨tr, htr, rfl⟩
        change (p, Ψ p tr.1 tr.2) ∈ e.target
        rw [← hforward _ (hmem p hp tr htr)]
        exact e.map_source (hmem p hp tr htr)
      · intro hz
        exact ⟨(e.symm (p, z)).2, (hcoords p z hz).1, (hcoords p z hz).2⟩
    · exact hΨ.comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun tr htr ↦ hmem p hp tr htr)
    · exact hi.snd.comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz ↦ hz)
  · intro p hp
    ext z
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← hstart p hp r hr, ← hforward _ (hmem p hp (0, r) ⟨hI0, hr⟩)]
        exact e.map_source (hmem p hp (0, r) ⟨hI0, hr⟩)
      · rw [hsection p hp r hr]
    · rintro ⟨hz, ht⟩
      obtain ⟨htr, hz'⟩ := hcoords p z hz
      rw [ht, hstart p hp _ htr.2] at hz'
      exact ⟨_, htr.2, hz'⟩
  · intro p hp t ht r hr hne hhit
    obtain ⟨r', hr', hh⟩ := hhit
    have hinv : e.symm (p, Ψ p t r) = (p, (t, r)) := by
      rw [← hforward _ (hmem p hp (t, r) ⟨ht, hr⟩)]
      exact e.left_inv (hmem p hp (t, r) ⟨ht, hr⟩)
    rw [← hh, hsection p hp r' hr'] at hinv
    exact hne (congrArg (fun z : Q × (ℝ × ℝ) ↦ z.2.1) hinv).symm
  · intro p hp L ζ hL hc hm hd
    have hderiv : ∀ t ∈ interior L,
        HasDerivAt (fun u ↦ (e.symm (p, ζ u)).2) (1, 0) t := by
      intro t ht
      have htarget := hm t (interior_subset ht)
      obtain ⟨htr, hz⟩ := hcoords p (ζ t) htarget
      have hvec := hv p hp _ htr.1 _ htr.2
      rw [hz] at hvec
      have hidiff := (hi.contDiffAt (e.open_target.mem_nhds htarget)).differentiableAt
        (by simp)
      have hfull := hidiff.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t p).prodMk (hd t ht))
      rw [hvec] at hfull
      exact (ContinuousLinearMap.snd ℝ Q (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hfull
    refine ⟨hderiv, ?_⟩
    exact tubeCoordinateAffine L hL (fun t ↦ (e.symm (p, ζ t)).2)
      (hi.continuousOn.snd.comp (continuousOn_const.prodMk hc) hm) hderiv

end Hilbert16
