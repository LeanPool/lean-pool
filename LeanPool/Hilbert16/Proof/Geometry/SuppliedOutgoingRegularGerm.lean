/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import LeanPool.Hilbert16.Proof.Geometry.SuppliedCornerDulac
public import LeanPool.Hilbert16.Proof.Geometry.OutgoingFaceRegularGerm
public import LeanPool.Hilbert16.Proof.Analysis.FactorizedOutgoingTransport
public import LeanPool.Hilbert16.Analysis.IntegralCurveAppend

/-! # A regular passage to a supplied internal face

Source: manuscript §2.4, lines 253–280; corrected forward draft Lemma 2.3 (published as Lemma 7.1).
The physical support seam remains at the original face, outside the internal face.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps ForwardDulac
open Hilbert16Target (Plane)

private theorem exists_common_germ_domain {s : ℕ} {W V C : Set (Parameters s)} {a b : ℝ}
    {f : Parameters s → ℝ → ℝ} (hW : IsOpen W) (h0W : (0 : Parameters s) ∈ W)
    (hV : IsOpen V) (h0V : (0 : Parameters s) ∈ V) (hC : IsOpen C) (h0C : (0 : Parameters s) ∈ C)
    (ha : 0 < a) (hb : 0 < b)
    (hf : ContinuousAt (fun z : Parameters s × ℝ ↦ f z.1 z.2) (0, 0)) (hf0 : f 0 0 = 0) :
    ∃ (U : Set (Parameters s)) (r : ℝ), IsOpen U ∧ (0 : Parameters s) ∈ U ∧ 0 < r ∧
      ∀ p ∈ U, ∀ y ∈ Ioo (-r) r,
        p ∈ W ∧ p ∈ V ∧ p ∈ C ∧ y ∈ Ioo (-a) a ∧ f p y ∈ Ioo (-b) b := by
  have hsmall : {z : Parameters s × ℝ | z.1 ∈ W ∧ z.1 ∈ V ∧ z.1 ∈ C ∧
      z.2 ∈ Ioo (-a) a ∧ f z.1 z.2 ∈ Ioo (-b) b} ∈ nhds (0, 0) := by
    have h1 : {z : Parameters s × ℝ | z.1 ∈ W} ∈ nhds (0, 0) :=
      continuousAt_fst (hW.mem_nhds h0W)
    have h2 : {z : Parameters s × ℝ | z.1 ∈ V} ∈ nhds (0, 0) :=
      continuousAt_fst (hV.mem_nhds h0V)
    have h3 : {z : Parameters s × ℝ | z.1 ∈ C} ∈ nhds (0, 0) :=
      continuousAt_fst (hC.mem_nhds h0C)
    have h4 : {z : Parameters s × ℝ | z.2 ∈ Ioo (-a) a} ∈ nhds (0, 0) :=
      continuousAt_snd (Ioo_mem_nhds (neg_neg_of_pos ha) ha)
    have h5 : {z : Parameters s × ℝ | f z.1 z.2 ∈ Ioo (-b) b} ∈ nhds (0, 0) :=
      hf (by simpa only [hf0] using Ioo_mem_nhds (neg_neg_of_pos hb) hb)
    filter_upwards [h1, h2, h3, h4, h5] with z hz1 hz2 hz3 hz4 hz5
    exact ⟨hz1, hz2, hz3, hz4, hz5⟩
  rw [nhds_prod_eq] at hsmall
  obtain ⟨P, hP, I, hI, hPI⟩ := Filter.mem_prod_iff.mp hsmall
  obtain ⟨U, hUP, hU, h0U⟩ := mem_nhds_iff.mp hP
  obtain ⟨l, r₀, ⟨hl, hr₀⟩, hIoo⟩ := mem_nhds_iff_exists_Ioo_subset.mp hI
  refine ⟨U, min (-l) r₀, hU, h0U, lt_min (neg_pos.mpr hl) hr₀, fun p hp y hy ↦ ?_⟩
  apply hPI (a := (p, y))
  refine ⟨hUP hp, hIoo ⟨?_, hy.2.trans_le (min_le_right _ _)⟩⟩
  linarith [hy.1, min_le_left (-l) r₀]

/-- A smooth outgoing germ starts at the specified internal unstable face.
Its zero is the prescribed outgoing gap, its nominal derivative is positive,
and its original outgoing-support seam is strictly inside the regular flight.

Source: manuscript §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
DAG: G11_SuppliedOutgoingRegularGerm. Proof to be formalized:

1. Integrate v'=v*B on the positive unstable axis from C.v₀ to v k. Since
0<C.v₀<v k and B>=speed>0, the flight has finite strictly positive duration.
The chart conjugacy supplies the original-field orbit. Its endpoint equals the
nominal outgoing cut by hgeom. Use hostSaddleConnections from that cut to the
section; outgoingCut<sectionPosition gives a second positive finite duration.
The entire second arc lies in N.outgoing by N.outgoing_reference. Append the
axis and edge pieces with integralCurve_append.

2. Apply localPassage from the internal face to the outer face and then to the
physical section, keeping the supplied chart H and both face constants. Each
face is transverse because v*B is nonzero and H has smooth inverse; the physical
section is transverse by LocalData. Compose the scalar maps and append their
trajectories. Joint smooth dependence and compact-product restriction retain
the second closed path in the open outgoing support, keep the first in the
chart rectangle, and preserve both positive partial times. The exit seam is
measured from the internal face and remains before the final section hit.

3. Extend the internal zero backward along the positive unstable axis; equivalently
solve the stable-axis problem for the negative vector field. The factor bound
gives exponential convergence, and the derivative of H identifies the limiting
ray. The nominal cut identifies its sign with the outgoing source ray; continuity
keeps that sign locally. Compare with the supplied unstable tail by
saddleHalfOrbitComparison. In reverse time, the regular tube time is strictly
decreasing, while every section point has time coordinate zero. The remaining
axis tail lies in the section-avoiding local branch ball after compact restriction.
The two half-orbits thus have no further section hit; ODE uniqueness and section
injectivity identify the outgoing zero hit with unstableCoordinate. Subtract the
smooth stableCoordinate from every output. The resulting g is jointly smooth
and satisfies g(p,0)=unstableCoordinate-stableCoordinate=gap D p k.

4. Apply nominalDomainInvariance to the inverse regular passage: the three boundary
factor signs are preserved in either time direction by their scalar cofactor
ODEs. The positive physical section side and the supplied positive quadrant
therefore correspond at the outgoing face. Regularity of the boundary factor
and invertibility of DH identify its negative side with positive first coordinate.
The inverse scalar derivative is nonzero and positive, so the forward derivative
is positive as well. For nearby parameters and positive internal inputs, both
coordinates keep their signs along the first segment by the factorized equations.
Restrict parameters and inputs to keep its closed image in N.sector, and the
second segment in N.outgoing. Continuity keeps the centered output inside the
physical section. Take one open U contained in C.W and a positive signed radius r
for these conclusions. No incoming trajectory, corner crossing, compact parameter
set, or equality with a transition selector is asserted.
-/
theorem suppliedOutgoingRegularGerm {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (hT : 0 < T) (D₀ D : HostSectionGaps.Data d T) (N : Neighborhoods D)
    (ε buffer : ℝ) (R : TransitionMaps D N)
    (H : Edge s → Parameters s → OpenPartialHomeomorph (ℝ × ℝ) Plane)
    (u v speed : Edge s → ℝ) (A B : Edge s → Parameters s → (ℝ × ℝ) → ℝ)
    (tube : Edge s → OpenPartialHomeomorph
      (Parameters s × (ℝ × ℝ)) (Parameters s × Plane))
    (lo hi width : Edge s → ℝ)
    (hgeom :
      let box := fun k ↦ Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k)
      let closedBox := fun k ↦ Icc (0 : ℝ) (2 * u k) ×ˢ Icc (0 : ℝ) (2 * v k)
      let quadrant := fun k ↦ Ioo (0 : ℝ) (2 * u k) ×ˢ Ioo (0 : ℝ) (2 * v k)
      let initialPatch := (D.localData (last s)).crossSection.parametrization ''
        Icc (-buffer) buffer
      0 < ε ∧ 0 < buffer ∧
      (D.localData (last s)).crossSection.radius < buffer ∧
      buffer < width (last s) ∧
      (∀ k, (D.localData k).crossSection.radius < width k ∧
        width k < (D₀.localData k).crossSection.radius) ∧
      (∀ k, R.domain k = D.parameters ×ˢ Ioo (0 : ℝ) ε) ∧
      (∀ k l, k ≠ l → Disjoint (closure (N.corner k)) (closure (N.corner l))) ∧
      (∀ k l, k ≠ l → Disjoint (closure (N.incoming k)) (closure (N.incoming l))) ∧
      (∀ k l, k ≠ l → Disjoint (closure (N.outgoing k)) (closure (N.outgoing l))) ∧
      (∀ k l, k ≠ l → Disjoint (closure (N.incoming k)) (closure (N.corner l))) ∧
      (∀ k l, k ≠ l → Disjoint (closure (N.outgoing k)) (closure (N.corner l))) ∧
      (∀ k l, k ≠ ChebyshevGeometry.next l →
        Disjoint (closure (N.incoming k)) (closure (N.outgoing l))) ∧
      (∀ k, Disjoint (closure (N.corner k)) initialPatch) ∧
      (∀ k, k ≠ ChebyshevGeometry.next (last s) →
        Disjoint (closure (N.incoming k)) initialPatch) ∧
      (∀ k, k ≠ last s → Disjoint (closure (N.outgoing k)) initialPatch) ∧
      (∀ k, 0 < u k ∧ 0 < v k ∧ 0 < speed k ∧
        (∀ p ∈ D.parameters, box k ⊆ (H k p).source ∧
          H k p 0 = HostSectionGaps.vertexPoint d k ∧
          H k p '' closedBox k ⊆ N.corner k ∧
          N.sector p k = H k p '' quadrant k) ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ H k z.1 z.2)
          (D.parameters ×ˢ box k) ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × Plane ↦ (H k z.1).symm z.2)
          {z | z.1 ∈ D.parameters ∧ z.2 ∈ H k z.1 '' box k} ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ A k z.1 z.2)
          (D.parameters ×ˢ box k) ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ B k z.1 z.2)
          (D.parameters ×ˢ box k) ∧
        (∀ p ∈ D.parameters,
          A k p 0 / B k p 0 = perturbedRatio d p.2 k ∧
          ∀ z ∈ box k, speed k ≤ A k p z ∧ speed k ≤ B k p z ∧
            fderiv ℝ (H k p) z (-z.1 * A k p z, z.2 * B k p z) =
              parameterField d T p (H k p z)) ∧
        H k 0 (u k, 0) =
          HostSectionGaps.edgePoint d (previous k) (D.incomingCut (previous k)) ∧
        H k 0 (0, v k) = HostSectionGaps.edgePoint d k (D.outgoingCut k) ∧
        (finTwoArrowEquiv ℝ) '' (H k 0 '' quadrant k) ⊆ ChebyshevData.domain s) ∧
      (∀ k, ∀ p ∈ D.parameters, ∀ x ∈ Ioo (0 : ℝ) ε,
        ∃ entry exit a b : ℝ,
          0 < entry ∧ entry < exit ∧ exit < R.flight k p x ∧
          a ∈ Ioo (0 : ℝ) (v k) ∧ b ∈ Ioo (0 : ℝ) (u k) ∧
          R.path k p x entry = H k p (u k, a) ∧
          R.path k p x exit = H k p (b, v k) ∧
          (∀ t ∈ Icc 0 entry, R.path k p x t ∈ N.incoming k) ∧
          (∀ t ∈ Icc entry exit,
            R.path k p x t ∈ H k p '' (Ioc (0 : ℝ) (u k) ×ˢ Ioc (0 : ℝ) (v k))) ∧
          (∀ t ∈ Icc exit (R.flight k p x), R.path k p x t ∈ N.outgoing k)) ∧
      (∀ e, lo e < 0 ∧ 0 < hi e ∧ 0 < width e ∧
        (tube e).source =
          D.parameters ×ˢ (Ioo (lo e) (hi e) ×ˢ Ioo (-width e) (width e)) ∧
        ContDiffOn ℝ ∞ (tube e) (tube e).source ∧
        ContDiffOn ℝ ∞ (tube e).symm (tube e).target ∧
        (∀ z ∈ (tube e).source, (tube e z).1 = z.1) ∧
        (∀ z ∈ (tube e).target, ((tube e).symm z).1 = z.1) ∧
        D.parameters ×ˢ (N.outgoing e ∪ N.incoming (ChebyshevGeometry.next e)) ⊆
          (tube e).target ∧
        (∀ p ∈ D.parameters, ∀ r ∈ Ioo (-width e) (width e),
          (tube e (p, (0, r))).2 = (D.localData e).crossSection.parametrization r) ∧
        (∀ p ∈ D.parameters, ∀ t ∈ Ioo (lo e) (hi e),
          ∀ r ∈ Ioo (-width e) (width e),
            HasDerivAt (fun a ↦ (tube e (p, (a, r))).2)
              (parameterField d T p (tube e (p, (t, r))).2) t)) ∧
      (∀ e, ∀ p ∈ D.parameters, ∀ L : ℝ, 0 < L → ∀ path : ℝ → Plane,
        IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L) →
        (∀ t ∈ Icc 0 L, path t ∈ N.outgoing e ∪ N.incoming (ChebyshevGeometry.next e)) →
        ∀ t ∈ Icc 0 L,
          ((tube e).symm (p, path t)).2.1 = ((tube e).symm (p, path 0)).2.1 + t ∧
          ((tube e).symm (p, path t)).2.2 = ((tube e).symm (p, path 0)).2.2))
    (hhits : ∀ j : Edge s,
      ContDiffOn ℝ ∞ (D.localData j).stableCoordinate D.parameters ∧
      ContDiffOn ℝ ∞ (D.localData j).unstableCoordinate D.parameters)
    (hinward : ∃ a : ℝ, 0 < a ∧ ∀ j : Edge s, ∀ x ∈ Ioo 0 a,
      finTwoArrowEquiv ℝ ((D.localData j).crossSection.parametrization x) ∈
        ChebyshevData.domain s) (k : Edge s)
    (C : SuppliedCornerDulacData D.parameters (A k) (B k) (u k) (v k)) :
    ∃ (U : Set (Parameters s)) (r : ℝ) (g : Parameters s → ℝ → ℝ),
      IsOpen U ∧ (0 : Parameters s) ∈ U ∧ U ⊆ C.W ∧ 0 < r ∧
      ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ g z.1 z.2)
        (U ×ˢ Ioo (-r) r) ∧
      (∀ p ∈ U, g p 0 = gap D p k) ∧ 0 < deriv (g 0) 0 ∧
      (∀ p ∈ U, ∀ y ∈ Ioo 0 r,
        g p y ∈ centeredInterval D p k ∧
        ∃ (L exit : ℝ) (path : ℝ → Plane),
          0 < exit ∧ exit < L ∧
          IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L) ∧
          path 0 = H k p (y, C.v₀) ∧
          path L = centeredParametrization D p k (g p y) ∧
          (∀ t ∈ Icc 0 exit, path t ∈ N.sector p k) ∧
          (∀ t ∈ Icc exit L, path t ∈ N.outgoing k)) := by
  obtain ⟨_, _, _, _, hwidths, _, _, _, _, _, _, _, _, _, _, hcharts, _, htubes, hclock⟩ := hgeom
  obtain ⟨V, b, g₀, hV, h0V, hVD, hb, hg₀, hg₀zero, hg₀pos, hg₀path⟩ :=
    outgoingFaceRegularGerm hT D N H u v speed A B tube lo hi width k
      (hcharts k) (htubes k) (hclock k) (hwidths k).1 (hhits k)
      (by obtain ⟨a, ha, hin⟩ := hinward; exact ⟨a, ha, hin k⟩)
  obtain ⟨hu, hv, hspeed, hchart, hH, _, hA, hB, hfield, _, _, _⟩ := hcharts k
  have hDopen := (D.localData k).parameters_open
  have hDzero := (D.localData k).zero_mem
  obtain ⟨W, a, f, hW, h0W, hWD, ha, hf, hfzero, hfpos, hfpath⟩ :=
    factorizedOutgoingTransport D.parameters (0 : Parameters s) hDopen hDzero
      (A k) (B k) (u k) (v k) C.v₀ (speed k) hu C.v₀_pos C.v₀_lt hspeed hA hB
      (fun p hp z hz ↦ ⟨((hfield p hp).2 z hz).1, ((hfield p hp).2 z hz).2.1⟩)
  have hfcont : ContinuousAt (fun z : Parameters s × ℝ ↦ f z.1 z.2) (0, 0) :=
    hf.continuousOn.continuousAt ((hW.prod isOpen_Ioo).mem_nhds
      ⟨h0W, neg_neg_of_pos ha, ha⟩)
  obtain ⟨U, r, hU, h0U, hr, hgood⟩ := exists_common_germ_domain hW h0W hV h0V
    C.W_open C.zero_mem ha hb hfcont (hfzero 0 h0W)
  let g : Parameters s → ℝ → ℝ := fun p y ↦ g₀ p (f p y)
  have hfs : ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ f z.1 z.2)
      (U ×ˢ Ioo (-r) r) :=
    hf.mono (fun z hz ↦ ⟨(hgood z.1 hz.1 z.2 hz.2).1,
      (hgood z.1 hz.1 z.2 hz.2).2.2.2.1⟩)
  have hgs : ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ g z.1 z.2)
      (U ×ˢ Ioo (-r) r) :=
    hg₀.comp (contDiffOn_fst.prodMk hfs) (fun z hz ↦
      ⟨(hgood z.1 hz.1 z.2 hz.2).2.1, (hgood z.1 hz.1 z.2 hz.2).2.2.2.2⟩)
  have hfd : DifferentiableAt ℝ (f 0) 0 :=
    ((hf.contDiffAt ((hW.prod isOpen_Ioo).mem_nhds
      ⟨h0W, neg_neg_of_pos ha, ha⟩)).comp 0
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hgd : DifferentiableAt ℝ (g₀ 0) 0 :=
    ((hg₀.contDiffAt ((hV.prod isOpen_Ioo).mem_nhds
      ⟨h0V, neg_neg_of_pos hb, hb⟩)).comp 0
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  refine ⟨U, r, g, hU, h0U, ?_, hr, hgs, ?_, ?_, ?_⟩
  · intro p hp
    exact (hgood p hp 0 ⟨neg_neg_of_pos hr, hr⟩).2.2.1
  · intro p hp
    have hp' := hgood p hp 0 ⟨neg_neg_of_pos hr, hr⟩
    simp only [g, hfzero p hp'.1, hg₀zero p hp'.2.1]
  · have hgd' : HasDerivAt (g₀ 0) (deriv (g₀ 0) 0) (f 0 0) := by
      simpa only [hfzero 0 h0W] using hgd.hasDerivAt
    have hd := hgd'.comp 0 hfd.hasDerivAt
    change 0 < deriv (g₀ 0 ∘ f 0) 0
    rw [hd.deriv]
    exact mul_pos hg₀pos hfpos
  · intro p hp y hy
    have hys : y ∈ Ioo (-r) r := ⟨(neg_neg_of_pos hr).trans hy.1, hy.2⟩
    obtain ⟨hpW, hpV, _, hya, hfb⟩ := hgood p hp y hys
    obtain ⟨_, L₁, α, hL₁, hα0, hαL, hαbox, hαode⟩ :=
      hfpath p hpW y ⟨hy.1, hya.2⟩
    obtain ⟨hout, L₂, β, hL₂, hβode, hβ0, hβL, hβsupport⟩ := hg₀path p hpV (f p y) hfb
    have hpD := hWD hpW
    have hHslice : ContDiffOn ℝ ∞ (H k p)
        (Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k)) :=
      hH.comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz ↦ ⟨hpD, hz⟩)
    have hαbig (t : ℝ) (ht : t ∈ Icc 0 L₁) :
        α t ∈ Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k) := by
      obtain ⟨⟨hx0, hxu⟩, ⟨hy0, hyv⟩⟩ := hαbox t ht
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hαphysical : IsIntegralCurveOn (fun t ↦ H k p (α t))
        (fun _ ↦ parameterField d T p) (Icc 0 L₁) := by
      intro t ht
      have hdH := ((hHslice.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        (hαbig t ht))).differentiableAt (by simp)).hasFDerivAt
      have hd := hdH.comp_hasDerivAt t (hαode t ht)
      rw [((hfield p hpD).2 (α t) (hαbig t ht)).2.2] at hd
      exact hd.hasDerivWithinAt
    obtain ⟨path, hpath, hleft, hright⟩ := integralCurve_append
      (parameterField d T p) L₁ L₂ hL₁.le hL₂.le (fun t ↦ H k p (α t)) β
      hαphysical hβode (by rw [hαL, hβ0])
    refine ⟨hout, L₁ + L₂, L₁, path, hL₁, by linarith, hpath, ?_, ?_, ?_, ?_⟩
    · rw [hleft 0 ⟨le_rfl, hL₁.le⟩, hα0]
    · rw [hright L₂ ⟨hL₂.le, le_rfl⟩, hβL]
    · intro t ht
      rw [hleft t ht, (hchart p hpD).2.2.2]
      exact mem_image_of_mem _ (hαbox t ht)
    · intro t ht
      have ht' : t - L₁ ∈ Icc 0 L₂ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have heq := hright (t - L₁) ht'
      rw [add_sub_cancel] at heq
      rw [heq]
      exact hβsupport _ ht'

end Hilbert16.HostCyclicPassage
