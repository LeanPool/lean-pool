/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.SmoothODEDependence
public import LeanPool.Hilbert16.Proof.Analysis.MovingSectionChart
public import LeanPool.Hilbert16.Proof.Analysis.TransverseSeparatrixSections
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Compactness.LocallyCompact
public import LeanPool.Hilbert16.Proof.Analysis.CompactRegularCorridor
public import LeanPool.Hilbert16.Proof.Analysis.ConfinedSectionFlow
public import LeanPool.Hilbert16.Proof.Analysis.SelectedSectionHit
public import LeanPool.Hilbert16.Proof.Analysis.SelectedHitDerivative
public import LeanPool.Hilbert16.Proof.Analysis.ScalarPassageChart

/-!
# Construction of a selected smooth local passage

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–274;
`coord/PROOF_ROUTE.md`, Section 2, items 4–5.
DAG node: `G09E_LocalPassageConstruction`.
This module constructs the selected passage and its smooth inverse on an open image.
The physical reversed paths and optional first-hit assertion are derived by LocalPassage.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace Hilbert16

/-- Construct the local passage on one common open strip, with an actual smooth inverse,
a compact regular corridor, a selected time window and nonzero scalar derivatives.

Source: §2.4, lines 269–274, and the first seven proof steps of G09E_LocalPassage.
This isolates the construction, rather than assuming an already supplied passage. It
permits self-overlap of the reference orbit and makes no first-hit assertion. The target
is the actual open image, not a parameter-independent rectangle. All data and hypotheses
are explicit below; no downstream passage or first-return theorem is used.

Proof:

1. The reference path is continuous on `[0,T₀]` by its derivative hypothesis, hence has
compact image K. The regular slice `{z | (p₀,z) ∈ Ω ∧ X p₀ z ≠ 0}` is open and contains
K. Apply `exists_compact_between` (M_G11_CompactBetween) to obtain compact C containing
K in its interior and lying in this slice. The compact-product neighborhood theorem
(C08_CompactProductNeighborhood) gives one open parameter neighborhood on which every
point of C remains in Ω and is regular for X.

2. Apply `smoothODEDependence` (G09D) to the time-independent field on the open domain
`{(p,t,z) | (p,z) ∈ Ω}`, with initial time zero. Its reference solution extends beyond
both endpoints. Choose h>0 small enough that the extended reference on `[-h,T₀+h]`
lies in the interior of C. Compact-product restriction gives one open neighborhood of
the initial data whose paths on that whole compact interval remain in C. Compose the
initial state with `i p x`. The resulting c is jointly smooth, starts at `i p x`, solves
the actual ODE, and agrees with γ at `(p₀,0)`. Later choose w,ε>0 with w+ε<h, so the
assertions hold on the common open strip J as well as its required closed subinterval.

3. Apply G09E_MovingSectionChart to `o` and the fixed vector `X p₀ (γ T₀)`. Endpoint
transversality gives a local smooth inverse with coordinates κ(p,z), ψ(p,z) satisfying
κ(p,o(p,y))=y and ψ(p,o(p,y))=0. Its zero set in the chart is precisely the outgoing
section patch, and D_z ψ at the endpoint applied to X equals one. Construct the
incoming chart in the same way. These are coordinates on the given sections.

4. Apply G09A5_TransverseSeparatrixSections with enlarged parameter `(p,x)`, curve c,
and defining function ψ. The time derivative at the reference hit is one, so there is
a jointly smooth root θ near T₀, unique in a fixed time window. Define the scalar
passage as κ(p,c(p,x,θ(p,x))). Shrink the window to width w<T₀ and the input neighborhood
so θ lies in `(T₀-w,T₀+w)` and the endpoint coordinate lies in a fixed interval `(-R,R)`
inside the original section. Equality with `o(p,y)` in this window and interval forces
ψ=0 and hence t=θ, then κ gives uniqueness of y. The flight time is positive.

5. Repeat the preceding forward construction for -X, reversed reference γ(T₀-t), and
interchanged sections; this uses only G09D, G09E_MovingSectionChart, and G09A5 again.
Denote its scalar passage by B. Reversing the forward solution gives a solution of -X
from its outgoing endpoint, reaching the incoming point at time θ. Shrink domains so
this time is inside the reverse uniqueness window. ODE uniqueness and the two selected
hit equations give B(p,P(p,x))=x and P(p,B(p,y))=y on respective neighborhoods. Reverse
flight time at P(p,x) equals θ(p,x). This does not assume global completeness or that
the reference orbit is injective.

6. Write the parameter-preserving maps as F(p,x)=(p,P(p,x)) and G(p,y)=(p,B(p,y)).
Choose a reverse neighborhood Wb where F∘G=id, then a product W=V×(-r,r) in the forward
domain with F(W) contained in Wb and G∘F=id on W. Shrink Wb first so G(Wb) lies in the
forward domain. Then F(W)=Wb∩G⁻¹(W) is open, and the restrictions define the asserted
open partial homeomorphism. Both directions are jointly smooth on these open sets.
All parameter and radius restrictions can be made simultaneously near `(p₀,0)`.

7. Differentiate B(p,P(p,x))=x in the scalar coordinate. The product of the two scalar
derivatives is one. Thus P_x is nonzero and the inverse derivative is its reciprocal.
Continuity of P_x permits a further product restriction on which its sign is constant;
choose s=1 or s=-1 accordingly. Smoothness is on the already constructed open domains,
not an intersection of infinitely many neighborhoods for separate finite orders.

The result consists precisely of these construction properties. The later reconstruction
of a backward trajectory uses t↦c(p,x,T-t), and no-earlier-hit requires a separate
avoidance premise; neither is assumed in this construction.
-/
theorem localPassageConstruction
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (U : Set Q) (p₀ : Q) (Ω : Set (Q × (ℝ × ℝ)))
    (X : Q → (ℝ × ℝ) → (ℝ × ℝ))
    (hU : IsOpen U) (hp₀ : p₀ ∈ U) (hΩ : IsOpen Ω)
    (hX : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ X z.1 z.2) Ω)
    (T₀ : ℝ) (γ : ℝ → ℝ × ℝ) (hT₀ : 0 < T₀)
    (hγode : ∀ t ∈ Icc 0 T₀, HasDerivAt γ (X p₀ (γ t)) t)
    (hγΩ : ∀ t ∈ Icc 0 T₀, (p₀, γ t) ∈ Ω)
    (hγregular : ∀ t ∈ Icc 0 T₀, X p₀ (γ t) ≠ 0)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (i o : Q → ℝ → ℝ × ℝ)
    (hi : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ i z.1 z.2) (U ×ˢ Ioo (-r₀) r₀))
    (ho : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ o z.1 z.2) (U ×ˢ Ioo (-r₀) r₀))
    (_hi_inj : ∀ p ∈ U, InjOn (i p) (Ioo (-r₀) r₀))
    (_ho_inj : ∀ p ∈ U, InjOn (o p) (Ioo (-r₀) r₀))
    (_hi_mem : ∀ p ∈ U, ∀ x ∈ Ioo (-r₀) r₀, (p, i p x) ∈ Ω)
    (_ho_mem : ∀ p ∈ U, ∀ y ∈ Ioo (-r₀) r₀, (p, o p y) ∈ Ω)
    (hi_base : i p₀ 0 = γ 0) (ho_base : o p₀ 0 = γ T₀)
    (hi_transverse :
      (deriv (i p₀) 0).1 * (X p₀ (γ 0)).2 -
        (deriv (i p₀) 0).2 * (X p₀ (γ 0)).1 ≠ 0)
    (ho_transverse :
      (deriv (o p₀) 0).1 * (X p₀ (γ T₀)).2 -
        (deriv (o p₀) 0).2 * (X p₀ (γ T₀)).1 ≠ 0) :
    ∃ (V : Set Q) (r R w ε : ℝ) (C : Set (ℝ × ℝ))
      (P : OpenPartialHomeomorph (Q × ℝ) (Q × ℝ))
      (θ : Q → ℝ → ℝ) (c : Q → ℝ → ℝ → ℝ × ℝ) (s : ℝ),
      let J : Set ℝ := Ioo (-ε) (T₀ + w + ε)
      IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧
      0 < r ∧ r < r₀ ∧ 0 < R ∧ R < r₀ ∧ 0 < w ∧ w < T₀ ∧ 0 < ε ∧
      IsCompact C ∧ (∀ t ∈ Icc 0 T₀, γ t ∈ interior C) ∧
      (∀ p ∈ V, ∀ z ∈ C, (p, z) ∈ Ω ∧ X p z ≠ 0) ∧
      P.source = V ×ˢ Ioo (-r) r ∧ P.target ⊆ V ×ˢ Ioo (-R) R ∧
      (∀ z ∈ P.source, (P z).1 = z.1) ∧
      (∀ z ∈ P.target, (P.symm z).1 = z.1) ∧
      ContDiffOn ℝ ∞ P P.source ∧ ContDiffOn ℝ ∞ P.symm P.target ∧
      P (p₀, 0) = (p₀, 0) ∧
      ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ θ z.1 z.2) P.source ∧ θ p₀ 0 = T₀ ∧
      (∀ z ∈ P.source, θ z.1 z.2 ∈ Ioo (T₀ - w) (T₀ + w)) ∧
      ContDiffOn ℝ ∞ (fun z : (Q × ℝ) × ℝ ↦ c z.1.1 z.1.2 z.2) (P.source ×ˢ J) ∧
      (∀ z ∈ P.source, c z.1 z.2 0 = i z.1 z.2) ∧
      (∀ z ∈ P.source, c z.1 z.2 (θ z.1 z.2) = o z.1 (P z).2) ∧
      (∀ z ∈ P.source, ∀ t ∈ J,
        HasDerivAt (c z.1 z.2) (X z.1 (c z.1 z.2 t)) t) ∧
      (∀ z ∈ P.source, ∀ t ∈ J, c z.1 z.2 t ∈ C) ∧
      (∀ t ∈ Icc 0 T₀, c p₀ 0 t = γ t) ∧
      (∀ z ∈ P.source, ∀ t ∈ Ioo (T₀ - w) (T₀ + w), ∀ y ∈ Ioo (-R) R,
        c z.1 z.2 t = o z.1 y → t = θ z.1 z.2 ∧ y = (P z).2) ∧
      (∀ z ∈ P.source, deriv (fun x ↦ (P (z.1, x)).2) z.2 ≠ 0) ∧
      (s = 1 ∨ s = -1) ∧
      (∀ z ∈ P.source, 0 < s * deriv (fun x ↦ (P (z.1, x)).2) z.2) ∧
      (∀ z ∈ P.target, deriv (fun y ↦ (P.symm (z.1, y)).2) z.2 =
        (deriv (fun x ↦ (P (z.1, x)).2) (P.symm z).2)⁻¹) := by
  have hγcont : ContinuousOn γ (Icc 0 T₀) :=
    fun t ht ↦ (hγode t ht).continuousAt.continuousWithinAt
  obtain ⟨V₀, C, hV₀, hpV₀, hV₀U, hC, hγC, hCreg⟩ :=
    compactRegularCorridor U p₀ Ω X hU hp₀ hΩ hX.continuousOn (γ '' Icc 0 T₀)
      (isCompact_Icc.image_of_continuousOn hγcont)
      (by rintro _ ⟨t, ht, rfl⟩; exact hγΩ t ht)
      (by rintro _ ⟨t, ht, rfl⟩; exact hγregular t ht)
  have hγC' (t) (ht : t ∈ Icc 0 T₀) : γ t ∈ interior C := hγC ⟨t, ht, rfl⟩
  obtain ⟨A, d, c, hA, hpA, hAV₀, hd, hc, hinit, hode, hcC, href⟩ :=
    confinedSectionFlow V₀ p₀ Ω X hV₀ hpV₀ hΩ hX T₀ γ hT₀ hγode hγΩ r₀ hr₀ i
      (hi.mono (prod_mono hV₀U Subset.rfl)) hi_base C hγC'
  have hAU : A ⊆ U ×ˢ Ioo (-r₀) r₀ := hAV₀.trans (prod_mono hV₀U Subset.rfl)
  have hTJ : T₀ ∈ Ioo (-d) (T₀ + d) := by constructor <;> linarith
  have h0J : (0 : ℝ) ∈ Ioo (-d) (T₀ + d) := by constructor <;> linarith
  have hend : c p₀ 0 T₀ = o p₀ 0 := (href T₀ ⟨hT₀.le, le_rfl⟩).trans ho_base.symm
  have hvelocity : HasDerivAt (c p₀ 0) (X p₀ (γ T₀)) T₀ := by
    simpa only [href T₀ ⟨hT₀.le, le_rfl⟩] using hode (p₀, 0) hpA T₀ hTJ
  obtain ⟨B, R, w, θ, u, hB, hpB, hBA, hR, hRr, hw, hwT, hwd, hθ, hu,
    hθ₀, hu₀, hθtime, hubound, hhit, huniq⟩ :=
    selectedSectionHit U p₀ hU hp₀ r₀ hr₀ o ho A T₀ d c hA hpA hT₀ hd hc hend
      (X p₀ (γ T₀)) hvelocity ho_transverse
  -- The flow differential proves nonvanishing directly, replacing the reverse-flight
  -- construction in the proof plan. The next helper constructs the actual smooth inverse.
  have hd₀ : deriv (u p₀) 0 ≠ 0 :=
    selectedHitDerivative p₀ Ω X hΩ hX A (Ioo (-d) (T₀ + d)) hA isOpen_Ioo hpA
      h0J ordConnected_Ioo c i o hc (fun x hx ↦ hinit (p₀, x) hx)
      (fun z hz t ht ↦ ⟨hode z hz t ht,
        (hCreg z.1 (hAV₀ hz).1 _ (interior_subset (hcC z hz t ht))).1⟩)
      (by simpa only [hi_base] using hi_transverse)
      B hB hpB θ u T₀ hTJ hθ hu hθ₀ hu₀
      (((ho.contDiffAt ((hU.prod isOpen_Ioo).mem_nhds
        ⟨hp₀, neg_lt_zero.mpr hr₀, hr₀⟩)).comp 0
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)) hhit
  obtain ⟨V, r, P, s, hV, hpV, hVU, hr, hrr, hPS, hPB, hPT, hPmap, hPpar,
    hP, hPinv, hP₀, hderiv, hs, hpos, hinv⟩ :=
    scalarPassageChart p₀ B U r₀ R hB hpB (hBA.trans hAU) hr₀ u hu hu₀ hd₀ hubound
  have hPA : P.source ⊆ A := hPB.trans hBA
  have hsmall : Ioo (-(d / 2)) (T₀ + w + d / 2) ⊆ Ioo (-d) (T₀ + d) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨V, r, R, w, d / 2, C, P, θ, c, s, hV, hpV, hVU, hr, hrr,
    hR, hRr, hw, hwT, half_pos hd, hC, hγC', ?_, hPS, hPT,
    (fun z _ ↦ by rw [hPmap]), hPpar, hP, hPinv, hP₀,
    hθ.mono hPB, hθ₀, (fun z hz ↦ hθtime z (hPB hz)),
    hc.mono (prod_mono hPA hsmall), (fun z hz ↦ hinit z (hPA hz)), ?_,
    (fun z hz t ht ↦ hode z (hPA hz) t (hsmall ht)),
    (fun z hz t ht ↦ interior_subset (hcC z (hPA hz) t (hsmall ht))),
    href, ?_, hderiv, hs, hpos, hinv⟩
  · intro p hp z hz
    have hpA' : (p, (0 : ℝ)) ∈ A :=
      hPA (hPS ▸ ⟨hp, neg_lt_zero.mpr hr, hr⟩)
    exact hCreg p (hAV₀ hpA').1 z hz
  · intro z hz
    simpa only [hPmap] using hhit z (hPB hz)
  · intro z hz t ht y hy heq
    simpa only [hPmap] using huniq z (hPB hz) t ht y hy heq

end Hilbert16
