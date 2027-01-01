/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import LeanPool.Hilbert16.Analysis.ODE.ChartPullback
public import LeanPool.Hilbert16.Proof.Geometry.SeparatedPassageNominalFaceGerms
public import Mathlib.Analysis.Normed.Group.Bounded

/-! # Identifying the supplied nominal passage in its fixed saddle and tube charts
Source: corrected manuscript §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

private theorem integralCurveOn_shift {F : Plane → Plane} {path : ℝ → Plane} {c e : ℝ}
    (hpath : IsIntegralCurveOn path (fun _ ↦ F) (Icc c e)) :
    IsIntegralCurveOn (fun t ↦ path (t + c)) (fun _ ↦ F) (Icc 0 (e - c)) := by
  intro t ht
  have hd := hpath (t + c) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simpa only [Function.comp_def, id_eq, one_smul] using hd.scomp t
    ((hasDerivAt_id t).add_const c).hasDerivWithinAt
    (fun r hr ↦ by
      dsimp only [id_eq]
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)

private theorem exists_positive_upper_bound {f : ℝ × ℝ → ℝ} {C : Set (ℝ × ℝ)}
    (hC : IsCompact C) (hf : ContinuousOn f C) : ∃ L : ℝ, 0 < L ∧ ∀ z ∈ C, f z ≤ L := by
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hf
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z hz ↦ ?_⟩
  have hbM : |f z| ≤ M := by simpa only [Real.norm_eq_abs] using hM z hz
  exact (le_abs_self _).trans (hbM.trans (le_max_left _ _))

private theorem corner_coordinates (H : OpenPartialHomeomorph (ℝ × ℝ) Plane)
    {F : Plane → Plane} {A B : ℝ × ℝ → ℝ} {u v speed L : ℝ} (hu : 0 < u) (hv : 0 < v)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hCU : Icc (0 : ℝ) u ×ˢ Icc (0 : ℝ) v ⊆ U)
    (hsource : U ⊆ H.source) (hH : ContDiffOn ℝ ∞ H U) (hHi : ContDiffOn ℝ ∞ H.symm (H '' U))
    (hfield : ∀ z ∈ U, speed ≤ A z ∧ speed ≤ B z ∧
      fderiv ℝ H z (-z.1 * A z, z.2 * B z) = F (H z))
    (hupper : ∀ z ∈ Icc (0 : ℝ) u ×ˢ Icc (0 : ℝ) v, B z ≤ L)
    {path : ℝ → Plane} {entry exit a b : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) v) (hb : b ∈ Ioo (0 : ℝ) u)
    (hentry : path entry = H (u, a)) (hexit : path exit = H (b, v))
    (hpath : IsIntegralCurveOn path (fun _ ↦ F) (Icc entry exit))
    (hmid : ∀ t ∈ Icc entry exit, path t ∈ H '' (Ioc (0 : ℝ) u ×ˢ Ioc (0 : ℝ) v)) :
    ∃ X Y X' Y' : ℝ → ℝ,
      X 0 = u ∧ X (exit - entry) = b ∧ Y 0 = a ∧ Y (exit - entry) = v ∧
      (∀ t ∈ Icc 0 (exit - entry), HasDerivWithinAt X (X' t) (Icc 0 (exit - entry)) t) ∧
      (∀ t ∈ Icc 0 (exit - entry), HasDerivWithinAt Y (Y' t) (Icc 0 (exit - entry)) t) ∧
      (∀ t ∈ Icc 0 (exit - entry), X' t ≤ -speed * X t ∧ Y' t ≤ L * Y t) := by
  have hrect : Ioc (0 : ℝ) u ×ˢ Ioc (0 : ℝ) v ⊆ Icc (0 : ℝ) u ×ˢ Icc (0 : ℝ) v := by
    rintro z ⟨hx, hy⟩
    exact ⟨⟨hx.1.le, hx.2⟩, ⟨hy.1.le, hy.2⟩⟩
  have hcontained (t : ℝ) (ht : t ∈ Icc 0 (exit - entry)) :
      path (t + entry) ∈ H '' (Ioc (0 : ℝ) u ×ˢ Ioc (0 : ℝ) v) :=
    hmid (t + entry) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let γ := fun t ↦ H.symm (path (t + entry))
  have hγ := H.integralCurveOn_symm U hU hsource
    (hH.differentiableOn (by simp)) (hHi.differentiableOn (by simp))
    F (fun z ↦ (-z.1 * A z, z.2 * B z)) (fun z hz ↦ (hfield z hz).2.2)
    (Icc 0 (exit - entry)) (fun t ↦ path (t + entry)) (integralCurveOn_shift hpath)
    (fun t ht ↦ Set.image_mono (hrect.trans hCU) (hcontained t ht))
  have hγmem (t : ℝ) (ht : t ∈ Icc 0 (exit - entry)) :
      γ t ∈ Ioc (0 : ℝ) u ×ˢ Ioc (0 : ℝ) v := by
    obtain ⟨z, hz, heq⟩ := hcontained t ht
    change H.symm (path (t + entry)) ∈ _
    rw [← heq, H.left_inv (hsource (hCU (hrect hz)))]
    exact hz
  have hγ0 : γ 0 = (u, a) := by
    change H.symm (path (0 + entry)) = _
    rw [zero_add, hentry, H.left_inv]
    exact hsource (hCU ⟨⟨hu.le, le_rfl⟩, ⟨ha.1.le, ha.2.le⟩⟩)
  have hγend : γ (exit - entry) = (b, v) := by
    change H.symm (path ((exit - entry) + entry)) = _
    rw [sub_add_cancel, hexit, H.left_inv]
    exact hsource (hCU ⟨⟨hb.1.le, hb.2.le⟩, ⟨hv.le, le_rfl⟩⟩)
  refine ⟨fun t ↦ (γ t).1, fun t ↦ (γ t).2,
    fun t ↦ -(γ t).1 * A (γ t), fun t ↦ (γ t).2 * B (γ t),
    congrArg Prod.fst hγ0, congrArg Prod.fst hγend,
    congrArg Prod.snd hγ0, congrArg Prod.snd hγend,
    fun t ht ↦ (hγ t ht).fst, fun t ht ↦ (hγ t ht).snd, ?_⟩
  intro t ht
  have hm := hγmem t ht
  have hlow := (hfield (γ t) (hCU (hrect hm))).1
  have hupp := hupper (γ t) (hrect hm)
  dsimp only
  constructor <;> nlinarith [hm.1.1, hm.2.1]

/-- The supplied nominal trajectories admit incoming coordinates tending to zero,
and their outgoing face is transported to the positive side of the original section.
The middle trajectories satisfy the two scalar differential inequalities needed for
zero-output convergence. No limit of the middle output is assumed here.

Source: manuscript §2.4, lines 253–280, corrected stable-to-unstable passage and
transport through the regular legs. DAG: G11_SeparatedPassageNominalFaceData.

Proof to be formalized:
1. Freeze parameter zero. LocalData.stable_zero and unstable_zero identify all
centered section origins with the reference edge points. The supplied axis cut
identities identify the two faces with the incident reference half-branches.
Use uniqueness for the smooth physical field to identify the nominal axis orbits
with these half-branches. The supplied tube inverse sends each regular reference
arc to a constant transverse coordinate, which is zero at its section endpoint.
2. The incoming face is transverse, because its chart velocity has strictly negative
first component at (u,0). The chart and tube inverses are smooth local inverses.
The implicit function theorem applied to the tube time coordinate therefore gives
a smooth local section-to-face germ taking zero to zero, with nonzero derivative.
Its nearby trajectories stay in the incoming open neighborhood by compactness of
the reference arc. Match this germ to the supplied incoming segment by ODE
uniqueness and the strict coordinate motion in the chart. The tube clock increases
by elapsed time; hence no extra turn inside a regular leg is possible. This shows
that its value a(x) tends to zero. Existence of the supplied positive crossings
for every sufficiently small x>0 selects the positive face side, so a(x)>0.
3. Select the entry and exit witnesses of hgeom for each sufficiently small input.
Shift the middle time interval to start at zero and pull its path back by H.symm.
The inverse chart chain rule and the stated conjugacy give X'=-X*A and Y'=Y*B.
Both coordinates stay positive in [0,u] times [0,v]. The lower bound speed on A
therefore gives X'<=-speed*X. Smoothness bounds B on this compact rectangle by
some L>0, giving Y'<=L*Y. The endpoints are (u,a(x)) and (b(x),v), and the
crossing duration is positive. Arbitrarily extend the chosen functions elsewhere.
4. Define j(b) as the transverse component of the supplied outgoing tube inverse
at H(0,(b,v)). At b=0 it is zero by step 1. Transversality and the smooth inverse
charts give a nonzero derivative at zero. The positive quadrant lies inside the
source domain. Nominal flow preserves the signs of its three boundary factors,
so transport of its positive outgoing face reaches the interior side of the
physical section. Step 2 applied to the next corner shows that this interior side
is exactly the positive coordinate side of that SAME section. Thus j maps small
positive b to positive values, and continuity at zero gives its right-filter limit.
This uses every corner's positive input domain, including the cyclic wraparound;
one isolated passage with an independently reversed outgoing section would not suffice.
5. On the outgoing part of each supplied trajectory the transverse tube coordinate
is constant by the last clause of hgeom (after shifting time). The tube slice at
time zero equals the original section parametrization. Its injectivity and the
zero stable center identify this constant with R.passage k 0 x. Consequently
R.passage k 0 x=j(b(x)) on the chosen positive neighborhood. All identifications
use the supplied H, tube and R; unrelated existential passage maps are insufficient.
-/
theorem separatedPassageNominalFaceData {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D₀ D : HostSectionGaps.Data d T) (N : Neighborhoods D)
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
    (hsections :
      (∀ p ∈ D.parameters, ∀ k,
        ContDiffOn ℝ ∞ (HostSectionGaps.centeredParametrization D p k)
          (HostSectionGaps.centeredInterval D p k) ∧
        Topology.IsEmbedding (fun x : HostSectionGaps.centeredInterval D p k ↦
          HostSectionGaps.centeredParametrization D p k x) ∧
        ∀ x ∈ HostSectionGaps.centeredInterval D p k,
          deriv (HostSectionGaps.centeredParametrization D p k) x 0 *
              parameterField d T p (HostSectionGaps.centeredParametrization D p k x) 1 -
            deriv (HostSectionGaps.centeredParametrization D p k) x 1 *
              parameterField d T p (HostSectionGaps.centeredParametrization D p k x) 0 ≠ 0))
    (hunique : (∀ p ∈ D.parameters, ∀ k x y duration path,
      IsTransition D N p k x y duration path → x ∈ Ioo 0 ε →
      y = R.passage k p x ∧ duration = R.flight k p x)) :
    ∀ k, ∃ (a b time : ℝ → ℝ) (L : ℝ),
      0 < L ∧
      Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) ∧
      Tendsto (fun y : ℝ ↦ ((tube k).symm (0, H k 0 (y, v k))).2.2)
        (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) ∧
      (∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < a x ∧ 0 < b x ∧ 0 ≤ time x ∧
        ∃ X Y X' Y' : ℝ → ℝ,
          X 0 = u k ∧ X (time x) = b x ∧ Y 0 = a x ∧ Y (time x) = v k ∧
          (∀ t ∈ Icc 0 (time x), HasDerivWithinAt X (X' t) (Icc 0 (time x)) t) ∧
          (∀ t ∈ Icc 0 (time x), HasDerivWithinAt Y (Y' t) (Icc 0 (time x)) t) ∧
          (∀ t ∈ Icc 0 (time x), X' t ≤ -speed k * X t ∧ Y' t ≤ L * Y t)) ∧
      (∀ᶠ x in 𝓝[>] (0 : ℝ),
        R.passage k 0 x = ((tube k).symm (0, H k 0 (b x, v k))).2.2) := by
  classical
  have hgerms := separatedPassageNominalFaceGerms
    D₀ D N ε buffer R H u v speed A B tube lo hi width hgeom hsections hunique
  obtain ⟨hε, _, _, _, hwidth, hdom, _, _, _, _, _, _, _, _, _,
    hcharts, hcross, htubes, hevolution⟩ := hgeom
  have hzero : (0 : Parameters s) ∈ D.parameters := (D.localData (last s)).zero_mem
  intro k
  obtain ⟨hu, hv, _, hchart, hH, hHi, _, hB, hfield, _⟩ := hcharts k
  let U : Set (ℝ × ℝ) := Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k)
  let C : Set (ℝ × ℝ) := Icc (0 : ℝ) (u k) ×ˢ Icc (0 : ℝ) (v k)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hCU : C ⊆ U := by
    rintro z ⟨hx, hy⟩
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
      ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hsmooth : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ ((0 : Parameters s), z)) U :=
    contDiff_const.contDiffOn.prodMk contDiff_id.contDiffOn
  have hmaps : MapsTo (fun z : ℝ × ℝ ↦ ((0 : Parameters s), z)) U
      (D.parameters ×ˢ U) := fun _ hz ↦ ⟨hzero, hz⟩
  have hH0 : ContDiffOn ℝ ∞ (H k 0) U := hH.comp hsmooth hmaps
  have hHi0 : ContDiffOn ℝ ∞ (H k 0).symm (H k 0 '' U) :=
    hHi.comp (contDiff_const.contDiffOn.prodMk contDiff_id.contDiffOn)
      (fun _ hz ↦ ⟨hzero, hz⟩)
  have hB0 : ContinuousOn (B k 0) C :=
    ((hB.comp hsmooth hmaps).continuousOn).mono hCU
  obtain ⟨L, hL, hupper⟩ :=
    exists_positive_upper_bound (isCompact_Icc.prod isCompact_Icc) hB0
  have hchoose : ∀ x : ℝ, ∃ entry exit a b : ℝ,
      x ∈ Ioo (0 : ℝ) ε →
        0 < entry ∧ entry < exit ∧ exit < R.flight k 0 x ∧
        a ∈ Ioo (0 : ℝ) (v k) ∧ b ∈ Ioo (0 : ℝ) (u k) ∧
        R.path k 0 x entry = H k 0 (u k, a) ∧
        R.path k 0 x exit = H k 0 (b, v k) ∧
        (∀ t ∈ Icc 0 entry, R.path k 0 x t ∈ N.incoming k) ∧
        (∀ t ∈ Icc entry exit,
          R.path k 0 x t ∈ H k 0 '' (Ioc (0 : ℝ) (u k) ×ˢ Ioc (0 : ℝ) (v k))) ∧
        (∀ t ∈ Icc exit (R.flight k 0 x), R.path k 0 x t ∈ N.outgoing k) := by
    intro x
    by_cases hx : x ∈ Ioo (0 : ℝ) ε
    · obtain ⟨entry, exit, a, b, hw⟩ := hcross k 0 hzero x hx
      exact ⟨entry, exit, a, b, fun _ ↦ hw⟩
    · exact ⟨0, 0, 0, 0, fun h ↦ (hx h).elim⟩
  choose entry exit a b hw using hchoose
  have ha := (hgerms k).2 entry exit a b hw
  have hevent : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo (0 : ℝ) ε :=
    Ioo_mem_nhdsGT hε
  refine ⟨a, b, fun x ↦ exit x - entry x, L, hL, ha, (hgerms k).1, ?_, ?_⟩
  · filter_upwards [hevent] with x hx
    obtain ⟨hen, hee, hef, ha, hb, hentry, hexit, _, hmid, _⟩ := hw x hx
    have hR := R.realizes k (0, x) (by rw [hdom k]; exact ⟨hzero, hx⟩)
    exact ⟨ha.1, hb.1, sub_nonneg.mpr hee.le,
      corner_coordinates (H k 0) hu hv hU hCU (hchart 0 hzero).1 hH0 hHi0
        (hfield 0 hzero).2 hupper ha hb hentry hexit
        (hR.2.2.2.2.2.1.mono (Icc_subset_Icc hen.le hef.le)) hmid⟩
  · filter_upwards [hevent] with x hx
    obtain ⟨_, _, hef, _, _, _, hexit, _, _, hout⟩ := hw x hx
    have hR := R.realizes k (0, x) (by rw [hdom k]; exact ⟨hzero, hx⟩)
    obtain ⟨_, _, _, hy, _, hpath, _, hend, _⟩ := hR
    have hexpos : 0 < exit x := (hw x hx).1.trans (hw x hx).2.1
    let path := fun t ↦ R.path k 0 x (t + exit x)
    have htime (t : ℝ) (ht : t ∈ Icc 0 (R.flight k 0 x - exit x)) :
        t + exit x ∈ Icc (exit x) (R.flight k 0 x) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hshift : IsIntegralCurveOn path (fun _ ↦ parameterField d T 0)
        (Icc 0 (R.flight k 0 x - exit x)) :=
      integralCurveOn_shift (hpath.mono (Icc_subset_Icc_left hexpos.le))
    have hc := hevolution k 0 hzero (R.flight k 0 x - exit x) (sub_pos.mpr hef)
      path hshift (fun t ht ↦ Or.inl (hout _ (htime t ht)))
      (R.flight k 0 x - exit x) ⟨(sub_pos.mpr hef).le, le_rfl⟩
    have hcenter : HostSectionGaps.movingCenter D 0 k = 0 := (D.localData k).stable_zero
    have hy' : R.passage k 0 x ∈ Ioo (-width k) (width k) := by
      simp only [HostSectionGaps.centeredInterval, hcenter, sub_zero] at hy
      exact ⟨by linarith [hy.1, (hwidth k).1], hy.2.trans (hwidth k).1⟩
    obtain ⟨hl, hh, _, hsource, _, _, hparam, _, _, hslice, _⟩ := htubes k
    have hz : ((0 : Parameters s), (0, R.passage k 0 x)) ∈ (tube k).source := by
      rw [hsource]
      exact ⟨hzero, ⟨hl, hh⟩, hy'⟩
    have htube : tube k (0, (0, R.passage k 0 x)) =
        (0, R.path k 0 x (R.flight k 0 x)) := by
      apply Prod.ext
      · exact hparam _ hz
      · rw [hslice 0 hzero _ hy', hend]
        simp only [HostSectionGaps.centeredParametrization, hcenter, zero_add]
    have hinv := (tube k).left_inv hz
    rw [htube] at hinv
    have heq := hc.2
    simp only [path, sub_add_cancel, zero_add, hexit] at heq
    rw [hinv] at heq
    exact heq

end Hilbert16.HostCyclicPassage
