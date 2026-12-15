/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.TransitionCornerHitCriterion
public import LeanPool.Hilbert16.Topology.TimeCoordinateSection

/-!
# Terminal-section avoidance from the prescribed outgoing saddle balls

Source: manuscript §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5,
with the corrected stable-to-unstable forward passage.

The original endpoint theorem does not include the containment used below. The first
result is explicitly conditional. The second supplies the geometric construction step:
smaller chart boxes, on a common smaller parameter neighborhood, avoid each entire
original terminal section. It does not identify these boxes with a previously supplied
sector, change a section, or reattach an existing transition to new cuts.
-/

@[expose] public section

noncomputable section
open Set
open scoped Topology ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)

/-- Under the existing regular-leg comparison conditions, it suffices to put the
outgoing-supported part of the sector in the prescribed outgoing saddle ball.

Source: §2.4, local saddle neighborhoods and regular edge transport. The ball already
avoids the whole section by `BranchRoute.ball_avoids_section`. Apply the exact corner-hit
criterion to obtain equality of durations, then ODE uniqueness and the original section
coordinate left inverse to identify the outputs. No output positivity is needed.
This containment is an additional, explicit hypothesis, not a consequence asserted for
the arbitrary charts in `separatedTransitionEndpointUniqueness`.
-/
theorem transition_endpoints_eq_of_terminal_ball
    {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    {D : HostSectionGaps.Data d T} {N : Neighborhoods D}
    {p : Parameters s} {k : Edge s} {x y₁ y₂ L₁ L₂ : ℝ} {α β : ℝ → Plane}
    (hinout : Disjoint (N.incoming k) (N.outgoing k))
    (hball : N.sector p k ∩ N.outgoing k ⊆
      Metric.ball (vertexPoint d k) (D.localData k).outgoing.radius)
    (harrive : ∀ L : ℝ, 0 < L → ∀ path : ℝ → Plane,
      IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L) →
      (∀ t ∈ Icc 0 L, path t ∈ N.outgoing k) →
      path L ∈ (D.localData k).crossSection.image →
      ∀ t ∈ Ico 0 L, path t ∉ (D.localData k).crossSection.image)
    (h₁ : IsTransition D N p k x y₁ L₁ α)
    (h₂ : IsTransition D N p k x y₂ L₂ β) : y₁ = y₂ ∧ L₁ = L₂ := by
  have hp := h₁.1
  have hsep := (D.localData k).outgoing.ball_avoids_section p hp
  rw [D.outgoing_endpoint k p hp] at hsep
  have htimes : L₁ = L₂ := by
    apply (transition_duration_unique_iff_no_corner_hit x hinout harrive).mpr ?_
      y₁ y₂ L₁ L₂ α β h₁ h₂
    intro y L path _ entry exit _ _ _ _ hmid t ht ho
    exact Set.disjoint_left.mp hsep (hball ⟨hmid t ⟨ht.1.le, ht.2.le⟩, ho⟩)
  have heq := transitionPath_eqOn h₁ h₂
  rcases h₁ with ⟨_, _, _, hy₁, hL₁, _, _, hend₁, _⟩
  rcases h₂ with ⟨_, _, _, hy₂, _, _, _, hend₂, _⟩
  have hpoints : centeredParametrization D p k y₁ =
      centeredParametrization D p k y₂ := by
    rw [← hend₁, ← hend₂, ← htimes]
    exact heq ⟨hL₁.le, le_min le_rfl htimes.le⟩
  have hcoords (z : ℝ) (hz : z ∈ centeredInterval D p k) :
      (D.localData k).crossSection.coordinate (centeredParametrization D p k z) =
        movingCenter D p k + z := by
    apply (D.localData k).crossSection.left_inverse
    change -(D.localData k).crossSection.radius - movingCenter D p k < z ∧
      z < (D.localData k).crossSection.radius - movingCenter D p k at hz
    constructor <;> linarith [hz.1, hz.2]
  have hc := congrArg (D.localData k).crossSection.coordinate hpoints
  rw [hcoords y₁ hy₁, hcoords y₂ hy₂] at hc
  exact ⟨add_left_cancel hc, htimes⟩

/-- Choose simultaneous small chart boxes avoiding the entire original terminal sections.

Source: §2.4, the local neighborhood choice before joining the forward Dulac and regular
edge passages. Joint continuity at the zero parameter and saddle point puts a product
neighborhood in the prescribed outgoing ball. For each of the finitely many corners take
one quarter of the minimum of that radius and the requested bound, and intersect the
parameter balls with the original open parameter set. Every closed positive box then
lies strictly within its ball. The existing branch-route separation proves whole-section
avoidance for every parameter in the common neighborhood. This is a construction of new
boxes; it makes no claim about an arbitrary previously chosen `N.sector`.
-/
theorem exists_terminalSection_avoiding_chart_boxes
    {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D : HostSectionGaps.Data d T)
    (H : Edge s → Parameters s → (ℝ × ℝ) → Plane)
    (hcontinuous : ∀ k,
      ContinuousAt (fun z : Parameters s × (ℝ × ℝ) ↦ H k z.1 z.2) (0, 0))
    (hcenter : ∀ k, H k 0 0 = vertexPoint d k)
    (bound : Edge s → ℝ) (hbound : ∀ k, 0 < bound k) :
    ∃ (W : Set (Parameters s)) (r : Edge s → ℝ),
      IsOpen W ∧ (0 : Parameters s) ∈ W ∧ W ⊆ D.parameters ∧
      (∀ k, 0 < r k ∧ 2 * r k < bound k) ∧
      ∀ k p, p ∈ W →
        H k p '' (Icc (0 : ℝ) (2 * r k) ×ˢ Icc (0 : ℝ) (2 * r k)) ⊆
          Metric.ball (vertexPoint d k) (D.localData k).outgoing.radius ∧
        Disjoint (H k p '' (Icc (0 : ℝ) (2 * r k) ×ˢ Icc (0 : ℝ) (2 * r k)))
          (D.localData k).crossSection.image := by
  have hnear (k : Edge s) : ∃ δ : ℝ, 0 < δ ∧
      ∀ z : Parameters s × (ℝ × ℝ), dist z (0, 0) < δ →
        H k z.1 z.2 ∈ Metric.ball (vertexPoint d k) (D.localData k).outgoing.radius := by
    apply Metric.eventually_nhds_iff.mp
    apply (hcontinuous k).eventually
    change Metric.ball (vertexPoint d k) (D.localData k).outgoing.radius ∈ 𝓝 (H k 0 0)
    rw [hcenter k]
    exact Metric.ball_mem_nhds _ (D.localData k).outgoing.radius_pos
  choose δ hδ hδball using hnear
  let r : Edge s → ℝ := fun k ↦ min (δ k) (bound k) / 4
  have hr (k : Edge s) : 0 < r k := div_pos (lt_min (hδ k) (hbound k)) (by norm_num)
  have hrδ (k : Edge s) : 2 * r k < δ k := by
    dsimp [r]
    linarith [min_le_left (δ k) (bound k), hδ k]
  have hrbound (k : Edge s) : 2 * r k < bound k := by
    dsimp [r]
    linarith [min_le_right (δ k) (bound k), hbound k]
  let W := D.parameters ∩ ⋂ k, Metric.ball (0 : Parameters s) (δ k)
  have hW : IsOpen W := (D.localData (last s)).parameters_open.inter
    (isOpen_iInter_of_finite (fun _ ↦ Metric.isOpen_ball))
  have hzero : (0 : Parameters s) ∈ W :=
    ⟨(D.localData (last s)).zero_mem,
      mem_iInter.mpr (fun k ↦ Metric.mem_ball_self (hδ k))⟩
  refine ⟨W, r, hW, hzero, inter_subset_left, fun k ↦ ⟨hr k, hrbound k⟩, ?_⟩
  intro k p hp
  have hbox : H k p '' (Icc (0 : ℝ) (2 * r k) ×ˢ Icc (0 : ℝ) (2 * r k)) ⊆
      Metric.ball (vertexPoint d k) (D.localData k).outgoing.radius := by
    rintro z ⟨a, ha, rfl⟩
    apply hδball k (p, a)
    have hpa : dist p 0 < δ k := Metric.mem_ball.mp (mem_iInter.mp hp.2 k)
    simpa only [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero,
      abs_of_nonneg ha.1.1,
      abs_of_nonneg ha.2.1, max_lt_iff] using
      And.intro hpa (And.intro (ha.1.2.trans_lt (hrδ k)) (ha.2.2.trans_lt (hrδ k)))
  refine ⟨hbox, ?_⟩
  have hsep := (D.localData k).outgoing.ball_avoids_section p hp.1
  rw [D.outgoing_endpoint k p hp.1] at hsep
  exact hsep.mono_left hbox

/-- The exact frozen endpoint conclusion with one explicit construction obligation.

Source: §2.4, lines 253–280. All original `hgeom` clauses and output quantifiers are
retained. The extra `hball` is not derived from them. Incoming/outgoing separation follows
from the fixed-point-free cyclic successor. The supplied tube clock gives arrival
avoidance on the entire original terminal section; the radius/width inequality includes
all centered outputs. The preceding ball criterion then compares with `R.realizes`.
This theorem is a conditional integration point, not a replacement proof of the original
unconditional endpoint theorem.
-/
theorem separatedTransitionEndpointUniqueness_of_terminal_ball {s : ℕ} {d :
  HostSourceFamily.Data s} {T : ℝ}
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
    (hball : ∀ p ∈ D.parameters, ∀ k, N.sector p k ∩ N.outgoing k ⊆
      Metric.ball (vertexPoint d k) (D.localData k).outgoing.radius) :
    (∀ p ∈ D.parameters, ∀ k x y duration path,
      IsTransition D N p k x y duration path → x ∈ Ioo 0 ε →
      y = R.passage k p x ∧ duration = R.flight k p x) := by
  dsimp only at hgeom
  rcases hgeom with ⟨hε, hbuffer, hradius, hbufferwidth, hwidth, hdomain,
    hcorners, hincoming, houtgoing, hincorner, houtcorner, hinout, hcornerpatch,
    hinpatch, houtpatch, hcharts, hpaths, htubes, hclock⟩
  have havoid (k : Edge s) (p : Parameters s) (hp : p ∈ D.parameters) (L : ℝ) (hL : 0 < L)
      (path : ℝ → Plane)
      (hode : IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L))
      (hcontained : ∀ t ∈ Icc 0 L,
        path t ∈ N.outgoing k ∪ N.incoming (ChebyshevGeometry.next k)) :
      (path 0 ∈ (D.localData k).crossSection.image →
        ∀ t ∈ Ioc 0 L, path t ∉ (D.localData k).crossSection.image) ∧
      (path L ∈ (D.localData k).crossSection.image →
        ∀ t ∈ Ico 0 L, path t ∉ (D.localData k).crossSection.image) := by
    obtain ⟨hlo, hhi, _, hsource, _, _, hparam, _, _, hsection, _⟩ := htubes k
    have hsmall : ∀ r ∈ Ioo (-(D.localData k).crossSection.radius)
        (D.localData k).crossSection.radius,
        r ∈ Ioo (-width k) (width k) := by
      intro r hr
      exact ⟨(neg_lt_neg (hwidth k).1).trans hr.1,
        hr.2.trans (hwidth k).1⟩
    have hsource' : ∀ r ∈ Ioo (-(D.localData k).crossSection.radius)
        (D.localData k).crossSection.radius,
        (p, (0, r)) ∈ (tube k).source := by
      intro r hr
      rw [hsource]
      exact ⟨hp, ⟨hlo, hhi⟩, hsmall r hr⟩
    have hsection' : ∀ r ∈ Ioo (-(D.localData k).crossSection.radius)
        (D.localData k).crossSection.radius,
        tube k (p, (0, r)) =
          (p, (D.localData k).crossSection.parametrization r) := by
      intro r hr
      exact Prod.ext (hparam _ (hsource' r hr)) (hsection p hp r (hsmall r hr))
    exact (tube k).timeCoordinate_section_avoidance p
      (D.localData k).crossSection.parametrization _ hsource' hsection' path L
      (fun t ht ↦ (hclock k p hp L hL path hode hcontained t ht).1)
  intro p hp k x y duration path ht hx
  have hR := R.realizes k (p, x) (by rw [hdomain]; exact ⟨hp, hx⟩)
  have hnext : k ≠ ChebyshevGeometry.next k := by
    intro he
    have hh := congrArg Fin.val he
    change k.val = (k.val + 1) % ChebyshevGeometry.size s at hh
    have hs : 2 ≤ ChebyshevGeometry.size s := by unfold ChebyshevGeometry.size; omega
    have hk := k.isLt
    by_cases hlt : k.val + 1 < ChebyshevGeometry.size s
    · rw [Nat.mod_eq_of_lt hlt] at hh
      omega
    · have heq : k.val + 1 = ChebyshevGeometry.size s := by omega
      rw [heq, Nat.mod_self] at hh
      omega
  exact transition_endpoints_eq_of_terminal_ball
    ((hinout k k hnext).mono subset_closure subset_closure) (hball p hp k)
    (fun L hL path hode hmem ↦
      (havoid k p hp L hL path hode (fun t ht ↦ Or.inl (hmem t ht))).2) ht hR

end Hilbert16.HostCyclicPassage
