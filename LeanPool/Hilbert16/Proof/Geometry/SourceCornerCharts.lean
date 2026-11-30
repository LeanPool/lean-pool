/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import LeanPool.Hilbert16.Proof.Geometry.HostSectionParameterRestriction
public import LeanPool.Hilbert16.Paper.ForwardDulac
public import LeanPool.Hilbert16.Proof.Geometry.SourceCornerLegs
public import LeanPool.Hilbert16.Analysis.IntegralCurveAppend

/-!
# Raw source corner charts in the given physical sections

Source: manuscript §2.4, lines 253–274; PROOF_ROUTE Section 2 items 4–5.
This is the remaining geometric construction before compact scalar packaging.
It retains the source field, signed sections, stable centers and exact gap.
-/

@[expose] public section

noncomputable section
namespace Hilbert16
open Set HostSourceFamily HostSectionGaps HostCyclicPassage ForwardDulac
open scoped ContDiff

/-- Construct the raw Dulac expansion and regular maps in the supplied physical sections.

Source: §2.4, lines 253–274, with the authorized forward-direction correction.
DAG: G11_SourceCornerCharts. This is an agent expansion of the source's passage
construction. No transported weighted estimate, compact transport package or final
host conclusion is an input.

Proof to be formalized:
1. Use sourceEdgeSaddleData at fixed T and hostSaddleConnections to obtain smooth
stable and unstable eigenvalue magnitudes at vertex k, with quotient exactly
perturbedRatio d tau k. The vertex jet is independent of q. Identify Parameters s
with Fin (finrank real (Parameters s)) -> real by a continuous linear equivalence E,
and Plane with the real pair. Restrict parameters within the given ratio strip.
Apply parameter_saddle_charts to the transported field at this fixed equilibrium.
Its axis tangents are eigenvectors. The source incoming and outgoing rays span the
respective simple eigenspaces. Their nonzero tangent coefficients vary continuously;
reflect each axis by its sign at zero and shrink the parameter neighborhood so both
coefficients are positive. This reflection must precede the Dulac integration: a
positive-quadrant passage cannot simply be reflected into another quadrant afterward.
The factorized ODE and its positive speed bounds survive these constant reflections.
Apply factorized_forward_dulac on a larger compact parameter ball inside this open
chart neighborhood, then restrict to its interior. This gives the raw corner map,
positive continuous coefficient C, continuous positive exponent nu and the weighted
expansion H, in the corrected direction (u0,t) -> (corner(t),v0).

2. The supplied labeled half-orbits agree with the chart axes by
saddleHalfOrbitComparison and their prescribed normalized limiting rays. At parameter
zero the source edge orbits connect each physical section to the corresponding small
saddle cut in finite positive time; choose cuts closer to the vertex than the section.
Apply localPassage on these two compact regular arcs, using smooth moving sections
and the smooth chart inverse. Center the incoming physical coordinate at its supplied
stable hit, and center the outgoing physical coordinate at its supplied stable hit.
Uniqueness of labeled half-orbits then gives incoming(p,0)=0 and
outgoing(p,0)=unstableCoordinate(p)-stableCoordinate(p)=gap(p,k) exactly.
No branch center or physical section is replaced. The inward hypothesis places
positive physical coordinates in the same interior sector at parameter zero.
The nonvanishing regular passage derivatives therefore both have positive signs.
Continuity preserves those signs after shrinking the parameter neighborhood.
The chart/section changes are smooth on a common signed strip, giving S.

3. Work inside a smaller parameter neighborhood with compact closure in all domains
just chosen. The zero-centered incoming map is smooth with positive slope. Compactness
therefore gives a common positive input radius u for which its values lie in (0,t0).
The uniform Dulac bound and a positive lower exponent bound make the corner output
tend uniformly to zero; shrink u to place it in the outgoing regular-map domain.
The supplied smooth branch coordinates stay strictly inside the original physical
section radii, so the outgoing physical hit also remains in the original section.
These restrictions leave all zero-coordinate identities unchanged. No flight-time
bound as t tends to zero is asserted.

4. For each positive input, concatenate the incoming regular, corner and outgoing
original-field trajectories. Their endpoints agree by construction. Local ODE
uniqueness identifies the adjacent local extensions at the seams, yielding an integral
curve on the entire closed finite time interval and the sum of the three positive
flight times. Smooth finite-time dependence and transverse hitting imply smoothness
of passage and flight on an open positive-input domain. These local maps agree on
overlaps by uniqueness of the three successive local hits, hence give total functions
with arbitrary extensions off this domain. Retain the exact scalar composition.
One may take all incoming/corner/outgoing neighborhoods to be univ and each sector to
be the complement of its vertex. The actual path avoids the stationary vertex by ODE
uniqueness. The original positive incoming and corner flight times give two strict
intermediate times in IsTransition. At all other corners choose empty transition
domains. This satisfies every Neighborhoods reference-arc field, including fixed cuts.

5. Restrict once more to an open neighborhood W of zero and a common u so W times
(0,u) is contained in the selected transition domain. This restriction follows from
the compact parameter closure and the uniform positive-input choices of step 3,
not from compactness of the noncompact interval (0,u). Record all scalar functions
on E '' W and restrict H and S to this parameter set. The original time and state
coordinates, exact forward ratio and stable-centered gap give the matching clauses.
All smoothness and weighted estimates are inherited by restriction. This completes
the raw geometric data; compact packaging and the coefficient b*C*a^nu are separate.
-/
theorem sourceCornerCharts {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
    (hglobal : ∀ j, (D₀.localData j).domain = univ)
    (hstrip : ∀ p ∈ D₀.parameters, |p.2| < ratioRadius d)
    (hsmooth : ∀ j, ContDiffOn ℝ ∞ (D₀.localData j).unstableCoordinate D₀.parameters ∧
      ContDiffOn ℝ ∞ (D₀.localData j).stableCoordinate D₀.parameters)
    (hinward : ∀ j, ∀ t ∈ Ioo (0 : ℝ) (D₀.localData j).crossSection.radius,
      finTwoArrowEquiv ℝ ((D₀.localData j).crossSection.parametrization t) ∈
        ChebyshevData.domain s) (k : Edge s) :
    ∃ (W : Set (Parameters s)) (hW : IsOpen W) (hzero : (0 : Parameters s) ∈ W)
      (hsub : W ⊆ D₀.parameters),
      let D := D₀.restrictParameters W hW hzero hsub
      ∃ (N : HostCyclicPassage.Neighborhoods D) (R : HostCyclicPassage.TransitionMaps D N)
        (u : ℝ) (m : ℕ) (E : Parameters s ≃L[ℝ] (Fin m → ℝ))
        (nu C : (Fin m → ℝ) → ℝ) (corner : (Fin m → ℝ) → ℝ → ℝ)
        (t₀ eta K : ℝ) (S : RegularSectionChanges (E '' W)),
        0 < u ∧ W ×ˢ Ioo (0 : ℝ) u ⊆ R.domain k ∧
        (ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.passage k z.1 z.2) (R.domain k) ∧
          ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.flight k z.1 z.2) (R.domain k)) ∧
        ContinuousOn nu (E '' W) ∧ (∀ p ∈ E '' W, 0 < nu p) ∧
        HasWeightedExpansion (E '' W) nu (fun _ ↦ 0) C corner t₀ eta K ∧
        (∀ p ∈ W, nu (E p) = perturbedRatio d p.2 k) ∧
        (∀ p ∈ W, S.outgoing (E p) 0 = gap D p k) ∧
        (∀ p ∈ W, ∀ t ∈ Ioo 0 u,
          S.incoming (E p) t ∈ Ioo 0 t₀ ∧
          S.outgoing (E p) (corner (E p) (S.incoming (E p) t)) = R.passage k p t) := by
  classical
  obtain ⟨W, hW, hzero, hsub, u, m, E, nu, C, corner, t₀, eta, K, S,
    a, b, c, hu, hmap, htime, hnu, hnupos, hexp, hratio, hgap, hlegs⟩ :=
    sourceCornerLegs d T hT D₀ hglobal hstrip hsmooth hinward k
  let D := D₀.restrictParameters W hW hzero hsub
  let N : HostCyclicPassage.Neighborhoods D := {
    incoming := fun _ ↦ univ
    corner := fun _ ↦ univ
    outgoing := fun _ ↦ univ
    incoming_open := fun _ ↦ isOpen_univ
    corner_open := fun _ ↦ isOpen_univ
    outgoing_open := fun _ ↦ isOpen_univ
    vertex_mem := fun _ ↦ mem_univ _
    incoming_reference := fun _ _ _ ↦ mem_univ _
    outgoing_reference := fun _ _ _ ↦ mem_univ _
    corner_incoming_reference := fun _ _ _ ↦ mem_univ _
    corner_outgoing_reference := fun _ _ _ ↦ mem_univ _
    sector := fun _ j ↦ {vertexPoint d j}ᶜ
    sector_open := fun _ _ _ ↦ isClosed_singleton.isOpen_compl
    sector_sub := fun _ _ _ ↦ subset_univ _
    sector_avoids_vertex := fun _ _ _ ↦ by simp }
  let value : Parameters s → ℝ → ℝ :=
    fun p x ↦ S.outgoing (E p) (corner (E p) (S.incoming (E p) x))
  let duration : Parameters s → ℝ → ℝ := fun p x ↦ a p x + b p x + c p x
  have paths (p : Parameters s) (x : ℝ) : ∃ path : ℝ → Hilbert16Target.Plane,
      p ∈ W → x ∈ Ioo 0 u → IsTransition D N p k x (value p x) (duration p x) path := by
    by_cases hp : p ∈ W
    · by_cases hx : x ∈ Ioo 0 u
      · obtain ⟨_, hxmem, hymem, ha, hb, hc, α, β, γ,
          hα, hβ, hγ, hα0, hαβ, hβγ, hγend, havoid⟩ := hlegs p hp x hx
        obtain ⟨q, hq, hqα, hqβ⟩ := integralCurve_append (parameterField d T p)
          (a p x) (b p x) ha.le hb.le α β hα hβ hαβ
        have hqγ : q (a p x + b p x) = γ 0 :=
          (hqβ (b p x) ⟨hb.le, le_rfl⟩).trans hβγ
        obtain ⟨path, hpath, hpathq, hpathγ⟩ := integralCurve_append (parameterField d T p)
          (a p x + b p x) (c p x) (by positivity) hc.le q γ hq hγ hqγ
        refine ⟨path, fun _ _ ↦ ⟨hp, hx.1, hxmem, hymem, ?_, hpath, ?_, ?_,
          a p x, a p x + b p x, ha, ?_, ?_, ?_, ?_, ?_⟩⟩
        · dsimp [duration]
          positivity
        · exact (hpathq 0 ⟨le_rfl, by positivity⟩).trans
            ((hqα 0 ⟨le_rfl, ha.le⟩).trans hα0)
        · exact (hpathγ (c p x) ⟨hc.le, le_rfl⟩).trans hγend
        · linarith
        · dsimp [duration]
          linarith
        · exact fun _ _ ↦ mem_univ _
        · intro t ht
          have htq : t ∈ Icc 0 (a p x + b p x) := ⟨by linarith [ht.1], ht.2⟩
          have htb : t - a p x ∈ Icc 0 (b p x) :=
            ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have heq : path t = β (t - a p x) := by
            rw [hpathq t htq]
            simpa only [add_sub_cancel] using hqβ (t - a p x) htb
          change path t ≠ vertexPoint d k
          rw [heq]
          exact havoid _ htb
        · exact fun _ _ ↦ mem_univ _
      · exact ⟨fun _ ↦ 0, fun _ hx' ↦ (hx hx').elim⟩
    · exact ⟨fun _ ↦ 0, fun hp' _ ↦ (hp hp').elim⟩
  choose path hpath using paths
  let R : HostCyclicPassage.TransitionMaps D N := {
    domain := fun j ↦ if j = k then W ×ˢ Ioo (0 : ℝ) u else ∅
    domain_open := fun j ↦ by
      split_ifs
      · exact hW.prod isOpen_Ioo
      · exact isOpen_empty
    passage := fun _ ↦ value
    flight := fun _ ↦ duration
    path := fun _ ↦ path
    realizes := fun j z hz ↦ by
      by_cases hj : j = k
      · subst j
        simp only [ite_true] at hz
        exact hpath z.1 z.2 hz.1 hz.2
      · simp only [ite_eq_right hj, mem_empty_iff_false] at hz }
  refine ⟨W, hW, hzero, hsub, N, R, u, m, E, nu, C, corner, t₀, eta, K, S,
    hu, ?_, ?_, hnu, hnupos, hexp, hratio, hgap, ?_⟩
  · simp [R]
  · simpa only [R, ite_true] using And.intro hmap htime
  · intro p hp x hx
    exact ⟨(hlegs p hp x hx).1, rfl⟩

end Hilbert16
