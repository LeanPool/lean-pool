/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostNominalSaddleChart
public import LeanPool.Hilbert16.Proof.Geometry.HostNominalOrientedAxisCuts
public import LeanPool.Hilbert16.Proof.Geometry.HostNominalSaddleChartRestriction
public import LeanPool.Hilbert16.Proof.Geometry.SourceEdgeRegularSegment

/-! # Choosing all nominal regular cuts inside one saddle square

Source: manuscript §2.4, lines 253–274; PROOF_ROUTE Section 2 items 4–5.
-/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)

/-- A single oriented square supplies regular positive-time reference legs for every
pair of its positive cuts, with the original physical section origins as endpoints.

Source: §2.4, lines 253–274, the regular legs omitted in the displayed corner formula.
DAG: G11B_HostNominalRegularLegs.
Proof: reflect an exact-field chart using hostNominalOrientedAxisCuts. Restrict its
radius to min(a,b), so every positive axis point lies on the incident source edge
strictly beyond the old cut toward the vertex. The previous section parameter is
strictly smaller than the incoming cut, and the outgoing cut is strictly smaller
than the current section parameter. Apply positiveTimeSegment to each ordered pair.
At zero parameters the prescribed stable coordinate is zero, so the original
section origins are precisely the centered section origins. Retain the full
reference paths, their nonzero velocities, and their injectivity. -/
theorem hostNominalRegularLegs {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T) (D₀ : HostSectionGaps.Data d T) (k : Edge s) :
    ∃ C : HostNominalSaddleChartData D₀ k,
      (∀ u ∈ Ioo 0 C.radius, C.H 0 (u, 0) ∈
        edgePoint d (previous k) '' Ioo (D₀.incomingCut (previous k)) 1) ∧
      (∀ v ∈ Ioo 0 C.radius, C.H 0 (0, v) ∈
        edgePoint d k '' Ioo 0 (D₀.outgoingCut k)) ∧
      (∀ u ∈ Ioo 0 C.radius, ∃ (L : ℝ) (α : ℝ → Plane), 0 < L ∧
        α 0 = centeredParametrization D₀ 0 (previous k) 0 ∧
        α L = C.H 0 (u, 0) ∧ Function.Injective α ∧
        (∀ t, HasDerivAt α (parameterField d T 0 (α t)) t) ∧
        (∀ t, parameterField d T 0 (α t) ≠ 0)) ∧
      (∀ v ∈ Ioo 0 C.radius, ∃ (L : ℝ) (γ : ℝ → Plane), 0 < L ∧
        γ 0 = C.H 0 (0, v) ∧ γ L = centeredParametrization D₀ 0 k 0 ∧
        Function.Injective γ ∧
        (∀ t, HasDerivAt γ (parameterField d T 0 (γ t)) t) ∧
        (∀ t, parameterField d T 0 (γ t) ≠ 0)) := by
  obtain ⟨C₀⟩ := hostNominalSaddleChart d T hT.le D₀ k
  obtain ⟨C₁, a, b, _, _, _, ha, har, hb, _, hin, hout⟩ :=
    hostNominalOrientedAxisCuts d T hT.le C₀
  obtain ⟨C, _, hr, _, hH, _, _⟩ :=
    C₁.restrictRadius (min a b) (lt_min ha hb) ((min_le_left a b).trans har.le)
  have hin' (u : ℝ) (hu : u ∈ Ioo 0 C.radius) : C.H 0 (u, 0) ∈
      edgePoint d (previous k) '' Ioo (D₀.incomingCut (previous k)) 1 := by
    rw [hH]
    apply hin u
    exact ⟨hu.1, (hu.2.trans_le (by simpa only [hr] using min_le_left a b)).le⟩
  have hout' (v : ℝ) (hv : v ∈ Ioo 0 C.radius) : C.H 0 (0, v) ∈
      edgePoint d k '' Ioo 0 (D₀.outgoingCut k) := by
    rw [hH]
    apply hout v
    exact ⟨hv.1, (hv.2.trans_le (by simpa only [hr] using min_le_right a b)).le⟩
  obtain ⟨δ, hδ, _, ⟨S⟩⟩ := SourceEdgeSaddleData.sourceEdgeSaddleData d T hT
  have hzero : |(0 : ℝ)| < δ := by simpa using hδ
  have hcenter (e : Edge s) :
      centeredParametrization D₀ 0 e 0 = edgePoint d e (D₀.sectionPosition e) := by
    simp only [centeredParametrization, movingCenter, (D₀.localData e).stable_zero,
      zero_add, D₀.section_origin]
  refine ⟨C, hin', hout', ?_, ?_⟩
  · intro u hu
    obtain ⟨r, hrange, heq⟩ := hin' u hu
    have horder : D₀.sectionPosition (previous k) < r :=
      (D₀.incomingCut_mem (previous k)).1.trans hrange.1
    have hrmem : r ∈ Ioo (0 : ℝ) 1 :=
      ⟨(D₀.sectionPosition_mem (previous k)).1.trans horder, hrange.2⟩
    obtain ⟨L, α, hL, hα0, hαL, hαinj, hαd, hαreg⟩ :=
      S.positiveTimeSegment (previous k) 0 hzero _ r
        (D₀.sectionPosition_mem (previous k)) hrmem horder
    exact ⟨L, α, hL, hα0.trans (hcenter _).symm, hαL.trans heq, hαinj, hαd, hαreg⟩
  · intro v hv
    obtain ⟨r, hrange, heq⟩ := hout' v hv
    have horder : r < D₀.sectionPosition k := hrange.2.trans (D₀.outgoingCut_mem k).2
    have hrmem : r ∈ Ioo (0 : ℝ) 1 :=
      ⟨hrange.1, horder.trans (D₀.sectionPosition_mem k).2⟩
    obtain ⟨L, γ, hL, hγ0, hγL, hγinj, hγd, hγreg⟩ :=
      S.positiveTimeSegment k 0 hzero r _ hrmem (D₀.sectionPosition_mem k) horder
    exact ⟨L, γ, hL, hγ0.trans heq, hγL.trans (hcenter _).symm, hγinj, hγd, hγreg⟩

end Hilbert16.HostCyclicPassage
