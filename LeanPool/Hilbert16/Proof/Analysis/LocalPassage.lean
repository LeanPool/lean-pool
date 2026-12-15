/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.SmoothODEDependence
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import LeanPool.Hilbert16.Proof.Analysis.LocalPassageConstruction
public import LeanPool.Hilbert16.Proof.Analysis.CompactFirstHitStability
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Tactic.Linarith

/-!
# Smooth local passage between moving transverse sections

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–274;
`coord/PROOF_ROUTE.md`, Section 2, items 4–5. DAG node: `G09E_LocalPassage`.

This is the regular, finite-time part of the corner-plus-edge transition. The statement
uses raw field, orbit, and section data so that downstream regular-section transport
and source-section hitting constructions can both use it without an import cycle.
The plane is `ℝ × ℝ`; the parameter space is any finite-dimensional real normed space.
The result uses Mathlib's `OpenPartialHomeomorph`, with smoothness in both directions.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace Hilbert16

/-- A regular reference orbit between two moving transverse sections gives a smooth
local passage, a positive physical flight time, and an actual backward-flow inverse.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–274;
`coord/PROOF_ROUTE.md`, Section 2, items 4–5; the nine proof steps of
`dag/nodes/G09E_LocalPassage.json` supply the analytic details omitted by the source.

The product source of `P` is `V × (-r,r)`; its target is its actual open image inside
`V × (-R,R)`. The output `ε` supplies an open time extension of the whole fixed interval
`[0,T₀+w]`, including times after a nearby selected hit. All paths stay in one compact
regular corridor. The scalar derivative is nonzero, and the single sign `s` records a
possible reversal of one section coordinate. It need not be positive in the original
coordinates. The last clause is conditional on avoidance of the entire closed patch
`o p₀ '' [-a,a]` before the reference endpoint. Its smaller neighborhoods may depend on
`a`; it makes no assertion about section points outside that patch.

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

8. For z in the final target put x=(P.symm z).2 and T=θ(z.1,x), and define
back(t)=c(z.1,x,T-t). The inverse identity and endpoint equation give its two endpoints.
The chain rule gives back'=-X along `[0,T]`, including its endpoints because c is defined
on the open time extension. The same formula puts back in C. It is the reverse passage
already obtained in step 5, by ODE uniqueness.

9. Fix a shortened closed patch `[-a,a]` satisfying the last premise. Injectivity of
o(p₀,·) on the original interval shows that only y=0 in this patch can equal γ(T₀).
Use G09E_CompactFirstHitStability with data `(p,x)`, path c, moving target o(p,y), and
selected time θ. Step 4 gives uniqueness on a small endpoint chart. Compact separation
excludes the rest of `[-a,a]` near the endpoint, and excludes the whole patch on the
remaining early compact time segment. The child therefore rules out every earlier hit
to the entire closed patch, even outside the chart. Continuity of the selected endpoint
puts its coordinate inside `(-a,a)`. Extract an open parameter neighborhood U' and a
positive input radius d≤r from this neighborhood inside the final source. If avoidance
fails, for example for a full-period orbit starting on that patch, this conditional
clause supplies no first-hit assertion, while all selected-window conclusions remain.
-/
theorem localPassage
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
    (hi_inj : ∀ p ∈ U, InjOn (i p) (Ioo (-r₀) r₀))
    (ho_inj : ∀ p ∈ U, InjOn (o p) (Ioo (-r₀) r₀))
    (hi_mem : ∀ p ∈ U, ∀ x ∈ Ioo (-r₀) r₀, (p, i p x) ∈ Ω)
    (ho_mem : ∀ p ∈ U, ∀ y ∈ Ioo (-r₀) r₀, (p, o p y) ∈ Ω)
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
        (deriv (fun x ↦ (P (z.1, x)).2) (P.symm z).2)⁻¹) ∧
      (∀ z ∈ P.target,
        let x := (P.symm z).2
        let T := θ z.1 x
        ∃ back : ℝ → ℝ × ℝ,
          back 0 = o z.1 z.2 ∧ back T = i z.1 x ∧
          (∀ t ∈ Icc 0 T, back t = c z.1 x (T - t)) ∧
          (∀ t ∈ Icc 0 T, HasDerivAt back (-X z.1 (back t)) t) ∧
          (∀ t ∈ Icc 0 T, back t ∈ C)) ∧
      (∀ a : ℝ, 0 < a → a < r₀ →
        (∀ t ∈ Ico 0 T₀, ∀ y ∈ Icc (-a) a, γ t ≠ o p₀ y) →
        ∃ (U' : Set Q) (d : ℝ), IsOpen U' ∧ p₀ ∈ U' ∧ U' ⊆ V ∧
          0 < d ∧ d ≤ r ∧ ∀ p ∈ U', ∀ x ∈ Ioo (-d) d,
            (P (p, x)).2 ∈ Ioo (-a) a ∧
            ∀ t ∈ Ico 0 (θ p x), ∀ y ∈ Icc (-a) a, c p x t ≠ o p y) := by
  obtain ⟨V, r, R, w, ε, C, P, θ, c, s, hV, hpV, hVU, hr, hrr₀, hR, hRr₀,
    hw, hwT, hε, hC, hγC, hreg, hsource, htarget, hPf, hPi, hPs, hPis, hPbase,
    hθs, hθbase, hθmem, hcs, hcstart, hcend, hcode, hcmem, hcref, hhit, hderiv,
    hs, hpos, hinv⟩ := localPassageConstruction U p₀ Ω X hU hp₀ hΩ hX T₀ γ hT₀
      hγode hγΩ hγregular r₀ hr₀ i o hi ho hi_inj ho_inj hi_mem ho_mem
      hi_base ho_base hi_transverse ho_transverse
  refine ⟨V, r, R, w, ε, C, P, θ, c, s, hV, hpV, hVU, hr, hrr₀, hR, hRr₀,
    hw, hwT, hε, hC, hγC, hreg, hsource, htarget, hPf, hPi, hPs, hPis, hPbase,
    hθs, hθbase, hθmem, hcs, hcstart, hcend, hcode, hcmem, hcref, hhit, hderiv,
    hs, hpos, hinv, ?_, ?_⟩
  · intro z hz
    dsimp only
    have hzS : (z.1, (P.symm z).2) ∈ P.source := by
      have hm := P.map_target hz
      change ((P.symm z).1, (P.symm z).2) ∈ P.source at hm
      simpa only [hPi z hz] using hm
    have hPz : P (z.1, (P.symm z).2) = z := by
      have heq : (z.1, (P.symm z).2) = P.symm z :=
        Prod.ext (hPi z hz).symm rfl
      rw [heq, P.right_inv hz]
    let T := θ z.1 (P.symm z).2
    have hTb : T ∈ Ioo (T₀ - w) (T₀ + w) := hθmem _ hzS
    have hshift (t : ℝ) (ht : t ∈ Icc 0 T) :
        T - t ∈ Ioo (-ε) (T₀ + w + ε) := by
      constructor <;> linarith [ht.1, ht.2, hTb.2]
    refine ⟨fun t ↦ c z.1 (P.symm z).2 (T - t), ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [sub_zero, T, hPz] using hcend _ hzS
    · simpa only [T, sub_self] using hcstart _ hzS
    · intro t ht
      rfl
    · intro t ht
      exact HasDerivAt.comp_const_sub T t (hcode _ hzS _ (hshift t ht))
    · intro t ht
      exact hcmem _ hzS _ (hshift t ht)
  · intro a ha har₀ havoid
    have hbaseS : (p₀, (0 : ℝ)) ∈ P.source := by
      rw [hsource]
      exact ⟨hpV, by constructor <;> linarith⟩
    have hzero : (0 : ℝ) ∈ Ioo (-r₀) r₀ := by constructor <;> linarith
    have hsmall (y : ℝ) (hy : y ∈ Icc (-a) a) : y ∈ Ioo (-r₀) r₀ := by
      constructor <;> linarith [hy.1, hy.2]
    have hccont : ContinuousOn
        (fun z : (Q × ℝ) × ℝ ↦ c z.1.1 z.1.2 z.2)
        (P.source ×ˢ Icc 0 (T₀ + w)) := by
      apply hcs.continuousOn.mono
      intro z hz
      exact ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
    have hocont : ContinuousOn
        (fun z : (Q × ℝ) × ℝ ↦ o z.1.1 z.2)
        (P.source ×ˢ Icc (-a) a) := by
      apply ho.continuousOn.comp
        (continuous_fst.fst.prodMk continuous_snd).continuousOn
      intro z hz
      have hp : z.1.1 ∈ V := (hsource ▸ hz.1).1
      exact ⟨hVU hp, hsmall z.2 hz.2⟩
    have hend : c p₀ 0 T₀ = o p₀ 0 := by
      rw [hcref T₀ ⟨hT₀.le, le_rfl⟩, ho_base]
    obtain ⟨A, hA, hbaseA, hAsub, hAvoid⟩ := compactFirstHitStability
      P.source (p₀, 0) P.open_source hbaseS T₀ w a hT₀ hw hwT ha
      (fun z t ↦ c z.1 z.2 t) (fun z y ↦ o z.1 y) (fun z ↦ θ z.1 z.2)
      hccont hocont hθs.continuousOn hθbase hθmem hend
      (by
        intro t ht y hy
        rw [hcref t ⟨ht.1, ht.2.le⟩]
        exact havoid t ht y hy)
      (by
        intro y hy heq
        exact ho_inj p₀ hp₀ (hsmall y hy) hzero (heq.symm.trans hend))
      R hR
      (by
        intro z hz t ht y hy hyr heq
        exact (hhit z hz t ht y (abs_lt.mp hyr) heq).1)
    have hcoord : ContinuousAt (fun z : Q × ℝ ↦ (P z).2) (p₀, 0) :=
      hPs.continuousOn.snd.continuousAt (P.open_source.mem_nhds hbaseS)
    have hnear : {z : Q × ℝ | (P z).2 ∈ Ioo (-a) a} ∈ nhds (p₀, 0) :=
      hcoord.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by
        rw [hPbase]
        exact ⟨by simpa using ha, ha⟩))
    obtain ⟨Vp, K, hVp, hpVp, hK, h0K, hprod⟩ :=
      mem_nhds_prod_iff'.mp (Filter.inter_mem (hA.mem_nhds hbaseA) hnear)
    obtain ⟨δ, hδ, hδK⟩ := Metric.mem_nhds_iff.mp (hK.mem_nhds h0K)
    let d := min δ r / 2
    have hd : 0 < d := half_pos (lt_min hδ hr)
    have hdδ : d ≤ δ := (half_le_self (le_min hδ.le hr.le)).trans (min_le_left _ _)
    have hdr : d ≤ r := (half_le_self (le_min hδ.le hr.le)).trans (min_le_right _ _)
    refine ⟨Vp ∩ V, d, hVp.inter hV, ⟨hpVp, hpV⟩, inter_subset_right,
      hd, hdr, ?_⟩
    intro p hp x hx
    have hxK : x ∈ K := by
      apply hδK
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using
        (abs_lt.mpr hx).trans_le hdδ
    have hgood := hprod (show (p, x) ∈ Vp ×ˢ K from ⟨hp.1, hxK⟩)
    exact ⟨hgood.2, hAvoid (p, x) hgood.1⟩

end Hilbert16
