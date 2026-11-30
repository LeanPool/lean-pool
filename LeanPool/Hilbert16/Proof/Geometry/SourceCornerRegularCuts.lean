/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostNominalSaddleChartData
public import LeanPool.Hilbert16.Proof.Geometry.HostNominalRegularLegs
public import LeanPool.Hilbert16.Proof.Geometry.SourceCornerRegularContinuation

/-! # Oriented source charts and the two regular physical legs
Source: manuscript §2.4, lines 253–274; PROOF_ROUTE Section 2 items 4–5.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16
open HostSourceFamily HostSectionGaps HostCyclicPassage

/-- Choose an oriented chart small enough that every pair of its positive cuts can
be joined to the supplied physical sections by regular positive-time passages.

Source: §2.4, lines 253–274. DAG: G11_SourceCornerRegularCuts.
Proof to be formalized:
Apply hostNominalSaddleChart and the existing hostNominalOrientedAxisCuts theorem.
The latter already reflects the axes and supplies positive bounds a,b on segments
of the actual incident edges, strictly between the old physical cuts and the vertex.
Restrict the chart square below min(a,b); scalar monotonicity preserves both half-orbit
bounds and confinement clauses on the smaller square. Thus the positive axis segments
lie strictly between the vertex and the prescribed physical section origins.
This is possible by the tail limits and embeddedness of each closed source edge.
The local source sector and the hypothesis hinward identify the positive quadrant
as the interior side of both regular reference arcs.

For any positive u,v smaller than this new radius, the incoming source trajectory
runs from the preceding physical section to H(0,(u,0)) in finite strictly positive
time; the outgoing one runs from H(0,(0,v)) to the current section likewise. Apply
localPassage to each arc, with the smoothly moving cuts H(p,(u,x)) and H(p,(y,v)).
The physical sections have their given parametrizations translated by the smooth
stable hit coordinate. Chart invertibility and positive factorized speeds verify
cut transversality; LocalData supplies physical transversality. Obtain separate
open domains A,B about (0,0), smooth scalar maps and smooth positive flight times.
The incoming physical stable branch has the prescribed incoming ray, and the
outgoing physical unstable branch has the prescribed outgoing ray. Compare each
with the corresponding axis half-orbit via saddleHalfOrbitComparison, using global
field domains (hglobal). Their first-hit uniqueness identifies incoming(p,0)=0
and outgoing(p,0)=unstableCoordinate(p)-stableCoordinate(p)=gap D₀ p k exactly.
At zero, interior-side preservation and the local passage diffeomorphism give
positive scalar derivatives. Shrink the parameter and regular domains to retain
these signs, positivity of both flight times and membership in the physical
centered intervals. Intersect the parameter neighborhoods with C.W and transport
parameters through the supplied arbitrary linear equivalence E. Keep the actual
original-field paths with both endpoints. All arbitrary extensions occur outside
A,B, where no assertion is made. No corner estimate or corner-time smoothness is
asserted by this theorem, and no section, center or gap is replaced. -/
theorem sourceCornerRegularCuts {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
    (hglobal : ∀ j, (D₀.localData j).domain = univ)
    (hstrip : ∀ p ∈ D₀.parameters, |p.2| < ratioRadius d)
    (hsmooth : ∀ j, ContDiffOn ℝ ∞ (D₀.localData j).unstableCoordinate D₀.parameters ∧
      ContDiffOn ℝ ∞ (D₀.localData j).stableCoordinate D₀.parameters)
    (hinward : ∀ j, ∀ t ∈ Ioo (0 : ℝ) (D₀.localData j).crossSection.radius,
      finTwoArrowEquiv ℝ ((D₀.localData j).crossSection.parametrization t) ∈
        ChebyshevData.domain s) (k : Edge s) :
    ∃ C : HostNominalSaddleChartData D₀ k,
      ∀ (m : ℕ) (E : Parameters s ≃L[ℝ] (Fin m → ℝ))
        (u v : ℝ), 0 < u → u < C.radius → 0 < v → v < C.radius →
      ∃ (W : Set (Parameters s)), IsOpen W ∧ (0 : Parameters s) ∈ W ∧ W ⊆ C.W ∧
      ∃ (A B : Set ((Fin m → ℝ) × ℝ))
        (incoming outgoing a c : (Fin m → ℝ) → ℝ → ℝ),
        IsOpen A ∧ (0, 0) ∈ A ∧ IsOpen B ∧ (0, 0) ∈ B ∧
        ContDiffOn ℝ ∞ (fun z : (Fin m → ℝ) × ℝ ↦ incoming z.1 z.2) A ∧
        ContDiffOn ℝ ∞ (fun z : (Fin m → ℝ) × ℝ ↦ outgoing z.1 z.2) B ∧
        ContDiffOn ℝ ∞ (fun z : (Fin m → ℝ) × ℝ ↦ a z.1 z.2) A ∧
        ContDiffOn ℝ ∞ (fun z : (Fin m → ℝ) × ℝ ↦ c z.1 z.2) B ∧
        (∀ p ∈ E '' W, (p, 0) ∈ A → incoming p 0 = 0 ∧ 0 < deriv (incoming p) 0) ∧
        (∀ p ∈ E '' W, (p, 0) ∈ B → 0 < deriv (outgoing p) 0) ∧
        (∀ p ∈ W, (E p, 0) ∈ B → outgoing (E p) 0 = gap D₀ p k) ∧
        (∀ p ∈ W, ∀ x, (E p, x) ∈ A →
          x ∈ centeredInterval D₀ p (previous k) ∧ 0 < a (E p) x ∧
          ∃ α : ℝ → Hilbert16Target.Plane,
            IsIntegralCurveOn α (fun _ ↦ parameterField d T p) (Icc 0 (a (E p) x)) ∧
            α 0 = centeredParametrization D₀ p (previous k) x ∧
            α (a (E p) x) = C.H p (u, incoming (E p) x)) ∧
        (∀ p ∈ W, ∀ y, (E p, y) ∈ B →
          outgoing (E p) y ∈ centeredInterval D₀ p k ∧ 0 < c (E p) y ∧
          ∃ γ : ℝ → Hilbert16Target.Plane,
            IsIntegralCurveOn γ (fun _ ↦ parameterField d T p) (Icc 0 (c (E p) y)) ∧
            γ 0 = C.H p (y, v) ∧
            γ (c (E p) y) = centeredParametrization D₀ p k (outgoing (E p) y)) := by
  obtain ⟨C, hin, hout, hinpath, houtpath⟩ := hostNominalRegularLegs d T hT D₀ k
  refine ⟨C, ?_⟩
  intro m E u v hu hur hv hvr
  obtain ⟨W, hW, h0W, hWC, A, B, incoming, outgoing, a, c,
    hA, h0A, hB, h0B, hi, ho, ha, hc, hi0, ho0, hgap, hα, hγ⟩ :=
    sourceCornerRegularContinuation d T hT D₀ hglobal hstrip hsmooth hinward k C hin hout
      u v ⟨hu, hur⟩ ⟨hv, hvr⟩ (hinpath u ⟨hu, hur⟩) (houtpath v ⟨hv, hvr⟩)
  let F : ((Fin m → ℝ) × ℝ) → Parameters s × ℝ := fun z ↦ (E.symm z.1, z.2)
  have hF : ContDiff ℝ ∞ F :=
    (E.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hF0 : F (0, 0) = (0, 0) := by simp only [F, map_zero]
  have hFE (p : Parameters s) (x : ℝ) : F (E p, x) = (p, x) := by
    simp only [F, E.symm_apply_apply]
  refine ⟨W, hW, h0W, hWC, F ⁻¹' A, F ⁻¹' B,
    (fun p ↦ incoming (E.symm p)), (fun p ↦ outgoing (E.symm p)),
    (fun p ↦ a (E.symm p)), (fun p ↦ c (E.symm p)),
    hA.preimage hF.continuous, ?_, hB.preimage hF.continuous, ?_,
    hi.comp hF.contDiffOn (fun _ hz ↦ hz), ho.comp hF.contDiffOn (fun _ hz ↦ hz),
    ha.comp hF.contDiffOn (fun _ hz ↦ hz), hc.comp hF.contDiffOn (fun _ hz ↦ hz),
    ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [mem_preimage, hF0] using h0A
  · simpa only [mem_preimage, hF0] using h0B
  · rintro _ ⟨p, hp, rfl⟩ hz
    simpa only [E.symm_apply_apply] using hi0 p hp (by simpa only [mem_preimage, hFE] using hz)
  · rintro _ ⟨p, hp, rfl⟩ hz
    simpa only [E.symm_apply_apply] using ho0 p hp (by simpa only [mem_preimage, hFE] using hz)
  · intro p hp hz
    simpa only [E.symm_apply_apply] using hgap p hp (by simpa only [mem_preimage, hFE] using hz)
  · intro p hp x hz
    simpa only [E.symm_apply_apply] using hα p hp x (by simpa only [mem_preimage, hFE] using hz)
  · intro p hp y hz
    simpa only [E.symm_apply_apply] using hγ p hp y (by simpa only [mem_preimage, hFE] using hz)

end Hilbert16
