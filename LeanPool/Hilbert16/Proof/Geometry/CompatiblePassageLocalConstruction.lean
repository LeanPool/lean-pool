/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import LeanPool.Hilbert16.Proof.Geometry.CompatiblePassageCornerwise
public import LeanPool.Hilbert16.Proof.Analysis.FiniteWeightedBounds

/-! # Local analytic passage construction in separated supports
Source: manuscript §2.4, lines 253–280. The finite physical first-return gluing is
proved separately in SeparatedPassageFirstReturn.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.HostCyclicPassage
open Set HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)
open scoped ContDiff

/-- Construct the same analytic, locally unique passages inside separated supports.

Source: manuscript §2.4, lines 253–280; corrected forward direction in
PROOF_ROUTE Section 2, items 4–5. DAG: G11_CompatiblePassageLocalConstruction.
This remaining obligation constructs only local passages; no whole-circuit
first-return assertion is assumed or concluded.

Proof:
1. Apply G11B_SeparatedCyclicNeighborhoods to D₀, hhits and hinward. Retain
its restrictions, charts, regular tubes, corner supports and actual passages on
a common positive strip. Retain the larger closed patch of the initial section,
including its negative side. All old section functions and branch coordinates
are unchanged on the smaller parameter neighborhood.

2. Use G09A_ParameterSaddleCharts and G09E_LocalPassage on these same supports.
The incoming scalar map vanishes at the stable branch, and the outgoing scalar
map takes zero to the unstable branch's stable-centered coordinate, gap D.
Branch uniqueness identifies these hits with the supplied LocalData. Inward
orientation gives positive incoming and outgoing scalar derivatives. Restrict
the parameter domain to preserve their signs and |tau|<ratioRadius d. Parameter
restrictions keep physical sections fixed once the separation has been chosen.

3. Compose the incoming regular path, the corrected G09_ForwardDulac corner
path, and the outgoing regular path for the original field. G09D smooth ODE
dependence and the transverse hitting theorem give joint smooth passage and
flight on the positive input domain. To compare any other contained transition,
apply ODE uniqueness along the common initial segment. In the regular tubes the
clock increases at speed one, and within the chosen positive saddle sector the
stable coordinate decreases and the unstable coordinate increases strictly.
Thus each prescribed cut is crossed at most once and the final section is the
unique time-zero slice of the outgoing tube. Continue equality to the exit;
injectivity of the section chart gives the displayed output equality. This
argument is local to a single transition, even if no full circuit is possible.
Shrink uniformly over a compact parameter neighborhood and the finitely many
corners to obtain R.domain = D.parameters times (0,epsilon). This does not
bound saddle flight times at zero and does not constrain final outputs to be
positive or in the input strip.

4. Apply G09E_RegularSectionTransport to that very composition, not to an
independently selected existential passage. The leading coefficient is
b*C_corner*a^nu, continuous and positive, and the translation is exactly gap D.
Choose a positive closed parameter ball P inside the construction domain.
Compactness gives uniform bounds for the regular coordinate derivatives and
positive ratios. Finite minima of the radii and exponents and a finite maximum
of the constants give tStar,C,eta, with tStar<min(epsilon,1) and eta below one
and every ratio on P. Reducing an exponent preserves the remainder bound for
t<1. The error is C1 on positive inputs by its quotient formula. Local equality
of passage functions identifies their derivatives, so the estimates hold for R.

5. Preserve the separation and the two arbitrary-trajectory flow-clock conclusions
of G11B throughout these restrictions. Its larger closed section patch contains
the whole retained open section: if |r| is below the retained radius and that
radius is below buffer, then r belongs to [-buffer,buffer]. Thus disjointness
of each required closed support from that patch implies the displayed disjointness
of its open neighborhood from the physical section. Reducing parameters preserves
the clock conclusions; shortening the physical section preserves the time-zero
slice identity. For departure the clock is positive after time zero, and for
arrival it is negative before the endpoint, so both conclusions hold for every
contained integral curve, regardless of its transverse coordinate.

All parameter restrictions and radius reductions must be made before finalizing
D,N,R, and the regular maps in step 4 must be those defining R. An arbitrary R
chosen existentially by G11B cannot simply be asserted smooth. Carry out its
regular/corner construction with the smooth hit maps, and use crossing uniqueness
to identify any previously chosen contained passage. The remaining work includes
this bridge to the same charts and passages, not just a compactness calculation.
Outputs and gaps may be negative; no full circuit or uniform saddle flight bound
is asserted. The frozen source field and all supplied section functions are kept.
-/
theorem compatiblePassageLocalConstruction {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
    (hhits : ∀ k : Edge s,
      ContDiffOn ℝ ∞ (D₀.localData k).stableCoordinate D₀.parameters ∧
      ContDiffOn ℝ ∞ (D₀.localData k).unstableCoordinate D₀.parameters)
    (hinward : ∃ a : ℝ, 0 < a ∧ ∀ k : Edge s, ∀ x ∈ Ioo 0 a,
      finTwoArrowEquiv ℝ ((D₀.localData k).crossSection.parametrization x) ∈
        ChebyshevData.domain s) :
    ∃ (D : HostSectionGaps.Data d T) (N : Neighborhoods D) (R : TransitionMaps D N)
      (r ε tStar C η : ℝ) (κ : Edge s → Parameters s → ℝ)
      (error : Edge s → Parameters s → ℝ → ℝ),
      let P := Metric.closedBall (0 : Parameters s) r
      D.parameters ⊆ D₀.parameters ∧
      (∀ k, (D.localData k).crossSection.radius ≤ (D₀.localData k).crossSection.radius ∧
        (D.localData k).crossSection.parametrization =
          (D₀.localData k).crossSection.parametrization ∧
        (D.localData k).crossSection.coordinate = (D₀.localData k).crossSection.coordinate ∧
        ∀ p ∈ D.parameters,
          (D.localData k).stableCoordinate p = (D₀.localData k).stableCoordinate p ∧
          (D.localData k).unstableCoordinate p = (D₀.localData k).unstableCoordinate p) ∧
      0 < r ∧ P ⊆ D.parameters ∧ IsCompact P ∧
      (∀ p ∈ D.parameters, |p.2| < ratioRadius d) ∧
        0 < ε ∧ 0 < tStar ∧ tStar < ε ∧ tStar < 1 ∧
        0 < C ∧ 0 < η ∧ η < 1 ∧
        (∀ p ∈ P, ∀ k, η < perturbedRatio d p.2 k) ∧
        (∀ k, R.domain k = D.parameters ×ˢ Ioo (0 : ℝ) ε) ∧
        (∀ k, ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.passage k z.1 z.2)
            (R.domain k) ∧
          ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.flight k z.1 z.2) (R.domain k)) ∧
        (∀ k, ContinuousOn (κ k) D.parameters ∧ ∀ p ∈ D.parameters, 0 < κ k p) ∧
        (∀ k, ∀ p ∈ P, ContDiffOn ℝ 1 (error k p) (Ioo 0 tStar) ∧
          ∀ t ∈ Ioo 0 tStar,
            R.passage k p t = gap D p k +
              κ k p * t ^ perturbedRatio d p.2 k * (1 + error k p t) ∧
            |error k p t| + t * |deriv (error k p) t| ≤ C * t ^ η) ∧
        (∀ p ∈ D.parameters, ∀ k x y duration path,
          IsTransition D N p k x y duration path → x ∈ Ioo 0 ε →
          y = R.passage k p x) ∧
        (∀ k, Disjoint (N.corner k) (D.localData (last s)).crossSection.image) ∧
        (∀ k, k ≠ ChebyshevGeometry.next (last s) →
          Disjoint (N.incoming k) (D.localData (last s)).crossSection.image) ∧
        (∀ k, k ≠ last s →
          Disjoint (N.outgoing k) (D.localData (last s)).crossSection.image) ∧
        (∀ p ∈ D.parameters, ∀ L : ℝ, 0 < L → ∀ path : ℝ → Plane,
          IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L) →
          (∀ t ∈ Icc 0 L, path t ∈ N.incoming (ChebyshevGeometry.next (last s))) →
          path 0 ∈ (D.localData (last s)).crossSection.image →
          ∀ t ∈ Ioc 0 L, path t ∉ (D.localData (last s)).crossSection.image) ∧
        (∀ p ∈ D.parameters, ∀ L : ℝ, 0 < L → ∀ path : ℝ → Plane,
          IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L) →
          (∀ t ∈ Icc 0 L, path t ∈ N.outgoing (last s)) →
          path L ∈ (D.localData (last s)).crossSection.image →
          ∀ t ∈ Ico 0 L, path t ∉ (D.localData (last s)).crossSection.image) := by
  classical
  have : Nonempty (Edge s) := ⟨last s⟩
  obtain ⟨D, N, R, ε, buffer, κ, error, hsub, hrestrict, hratio, hε, _hbuffer,
    hradius, hdomain, hsmooth, hκ, hlocal, hunique, hcorner, hincoming, houtgoing,
    hdepart, harrive⟩ := compatiblePassageCornerwise d T hT D₀ hhits hinward
  choose r₀ t₀ C₀ η₀ hr₀ ht₀ hC₀ hη₀ hlocal using hlocal
  -- The source data supply an open parameter neighborhood of zero.
  obtain ⟨radius, hradius_pos, hball⟩ : ∃ radius : ℝ, 0 < radius ∧
      Metric.closedBall (0 : Parameters s) radius ⊆ D.parameters :=
    Metric.nhds_basis_closedBall.mem_iff.mp
      ((D.localData (last s)).parameters_open.mem_nhds (D.localData (last s)).zero_mem)
  obtain ⟨r, tStar, C, η, hr, hr_le, hr_le_each, ht, htε, ht1, ht_le_each,
    hC, hη, hη1, hη_le_each, hbound⟩ :=
    finiteWeightedBounds (0 : Parameters s) radius ε hradius_pos hε r₀ t₀ C₀ η₀
      (fun k p t ↦ |error k p t| + t * |deriv (error k p) t|)
      (fun k ↦ ⟨hr₀ k, ht₀ k, hC₀ k, hη₀ k⟩)
      (fun k p hp t ht ↦ ((hlocal k p hp).2.2 t ht).2)
  have hparam (k : Edge s) : Metric.closedBall (0 : Parameters s) r ⊆
      Metric.closedBall (0 : Parameters s) (r₀ k) :=
    Metric.closedBall_subset_closedBall (hr_le_each k)
  have hinput (k : Edge s) : Ioo (0 : ℝ) tStar ⊆ Ioo 0 (t₀ k) :=
    Ioo_subset_Ioo le_rfl (ht_le_each k)
  -- The buffered closed patch contains the entire retained physical section.
  have himage : (D.localData (last s)).crossSection.image ⊆
      (D.localData (last s)).crossSection.parametrization '' Icc (-buffer) buffer := by
    rintro z ⟨x, hx, rfl⟩
    exact ⟨x, ⟨(neg_le_neg hradius.le).trans hx.1.le, hx.2.le.trans hradius.le⟩, rfl⟩
  refine ⟨D, N, R, r, ε, tStar, C, η, κ, error, hsub, hrestrict,
    hr, (Metric.closedBall_subset_closedBall hr_le).trans hball,
    isCompact_closedBall _ _, hratio, hε, ht, htε, ht1, hC, hη, hη1,
    ?_, hdomain, hsmooth, hκ, ?_, hunique,
    (fun k ↦ (hcorner k).mono subset_closure himage),
    (fun k hk ↦ (hincoming k hk).mono subset_closure himage),
    (fun k hk ↦ (houtgoing k hk).mono subset_closure himage), hdepart, harrive⟩
  · intro p hp k
    exact (hη_le_each k).trans_lt (hlocal k p (hparam k hp)).1
  · intro k p hp
    have hk := hlocal k p (hparam k hp)
    exact ⟨hk.2.1.mono (hinput k), fun t ht ↦
      ⟨(hk.2.2 t (hinput k ht)).1, hbound k p hp t ht⟩⟩

end Hilbert16.HostCyclicPassage
