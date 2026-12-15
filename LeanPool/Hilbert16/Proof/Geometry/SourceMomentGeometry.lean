/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.ConcentrationMoments
public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Proof.Geometry.SourceSamplerBridge
public import Mathlib.Analysis.Analytic.Polynomial

/-!
# The source quadratic-zero and sampler hypotheses in the fixed edge coordinates

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 217–251;
`coord/PROOF_ROUTE.md`, Section 2, item 3. The coordinate is the already supplied
`HostSectionGaps.edgePoint`, not a newly selected arc. The measure is supplied by the
separate Melnikov bridge; this module makes no assertion about perturbed ODE hits.
-/

@[expose] public section

noncomputable section

namespace Hilbert16

open Set MeasureTheory HostSourceFamily HostSectionGaps
open scoped ContDiff

/-- The actual source concentration polynomial in the existing regular edge coordinate.
Source: §2.3, lines 224–227. -/
def sourceMomentZ {s : ℕ} (d : HostSourceFamily.Data s) (e : Edge s) (r : ℝ) : ℝ :=
  MvPolynomial.eval (edgePoint d e r) (SamplingData.Z s)

/-- The actual source sampler in a row coordinate, extended by zero across components.
Source: §2.3, lines 227–249. The zero branch expresses the vanishing normal forcing
from the square of the active factor. It does not change the source sampler polynomial.
-/
def sourceMomentSampler {s : ℕ} (d : HostSourceFamily.Data s) (e b : Edge s)
    (r : ℝ) : ℝ :=
  if component d.labeling.geometry b = component d.labeling.geometry e then
    MvPolynomial.eval (edgePoint d e r) (sampler d b)
  else 0

/-- The source polynomials supply all geometric hypotheses for quadratic concentration.

Source: §2.3, lines 217–231 and 249–251; DAG `G08_SourceMomentGeometry`.
The arbitrary measures are finite and have positive continuous densities locally in
the open edge. Their origin in the Melnikov formula is a separate obligation.
The conclusion preserves each supplied measure exactly.

Proof:
1. Apply G04_EdgeSamples with `d.two_le`. The labeling identifies each cyclic edge
   with one intrinsic open edge, and its fixed closed parametrization is injective,
   smooth and regular on `[0,1]`. Pull its finite, nonempty sample set back to this
   interval. Samples are not vertices, so every preimage is in `(0,1)`; there are
   exactly one or two of them. In coordinates, `SamplingData.Z` is G04's `evalAt Z`.
   Its nonnegativity and exact zero set give the corresponding row properties.
   Polynomial evaluation composed with the smooth edge gives continuity on `[0,1]`.
2. At each sample shrink inside `(0,1)` to an open set where the fixed edge is C².
   G04's coordinate-independent quadratic assertion applies because the derivative
   is nonzero. It gives zero first derivative and second derivative `2*c > 0`.
   Restrict the supplied density to this open set. Its positivity and continuity,
   together with the supplied restriction identity, give `local_density`.
   Assemble `QuadraticMomentData` with the original measure, without changing it.
3. Identify the source horizontal root finsets with G04's rows by `rowA_iff` and
   `rowB_iff` and the polynomial root criterion. The slice polynomials are nonzero:
   their leading x coefficient is that of the squared Chebyshev polynomial and is
   nonzero for `s >= 2`. Expand `Lagrange.interpolate` as the sum of basis terms.
   On a component grid, membership in `edgeSamples` agrees with membership in the
   edge. Thus `HostSourceFamily.sampler` equals the G04 indicator on A and B;
   on C both are one. G04's full-grid interpolation and disjointness of the cyclic
   open edges give value one for the row's own column and zero for every other
   same-component column, at every row sample. For different components the
   definition is zero and equality of the indices would contradict that case.
4. Each sampler branch is either polynomial evaluation along the fixed smooth edge
   or the zero function. Hence it is continuous on the compact interval and C¹ on
   some open neighborhood of each sample. These assertions use no sign condition
   on a sampler, and retain both samples of a two-sample B edge.
-/
theorem source_moment_geometry {s : ℕ} (d : HostSourceFamily.Data s)
    (μ : Edge s → Measure ℝ) (hfinite : ∀ e, IsFiniteMeasure (μ e))
    (hdensity : ∀ e, ∃ ρ : ℝ → ℝ,
      ContinuousOn ρ (Ioo 0 1) ∧ (∀ r ∈ Ioo (0 : ℝ) 1, 0 < ρ r) ∧
      ∀ U : Set ℝ, IsOpen U → U ⊆ Ioo 0 1 →
        (μ e).restrict U = (volume.restrict U).withDensity (fun r ↦ ENNReal.ofReal (ρ r))) :
    ∃ D : (e : Edge s) → QuadraticMomentData (sourceMomentZ d e),
      (∀ e, (D e).measure = μ e) ∧
      (∀ e b, ContinuousOn (sourceMomentSampler d e b) (Icc 0 1)) ∧
      (∀ e b, ∀ p ∈ (D e).samples,
        ∃ U : Set ℝ, IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ 1 (sourceMomentSampler d e b) U) ∧
      (∀ e b, ∀ p ∈ (D e).samples,
        sourceMomentSampler d e b p = if e = b then 1 else 0) := by
  classical
  obtain ⟨S⟩ := EdgeSampling.exists_edgeSamples s d.two_le
  let g := d.labeling.geometry
  have hcoordinate (P : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
      MvPolynomial.eval ((finTwoArrowEquiv ℝ).symm p) P = EdgeSampling.evalAt P p := by
    unfold EdgeSampling.evalAt
    apply congrArg (fun f ↦ MvPolynomial.eval f P)
    funext i
    fin_cases i <;> rfl
  have hpoly (P : MvPolynomial (Fin 2) ℝ) : ContDiff ℝ ∞ (EdgeSampling.evalAt P) := by
    let C := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
    have h := (AnalyticOnNhd.eval_mvPolynomial P).contDiff (n := ∞)
    convert h.comp C.contDiff using 1
    funext p
    exact (hcoordinate P p).symm
  have hedge (e : Edge s) : ContDiffOn ℝ ∞ (g.edge e) (Icc 0 1) :=
    fun r hr ↦ (g.edge_smooth e r hr).contDiffWithinAt
  have hZ (e : Edge s) : sourceMomentZ d e =
      fun r ↦ EdgeSampling.evalAt (SamplingData.Z s) (g.edge e r) := by
    funext r
    exact hcoordinate _ _
  have hZsmooth (e : Edge s) : ContDiffOn ℝ ∞ (sourceMomentZ d e) (Icc 0 1) := by
    rw [hZ]
    exact (hpoly _).comp_contDiffOn (hedge e)
  have hopen (e : Edge s) : edgeSet g e ∈ SamplingData.openEdges s := by
    rw [← d.labeling.edge_set]
    exact mem_range_self e
  have hvertex (e : Edge s) : g.vertex e ∈ SamplingData.vertices s := by
    rw [← d.labeling.vertex_set]
    exact mem_range_self e
  have hsampleNonempty (e : Edge s) :
      (SamplingData.edgeSamples s (edgeSet g e)).Nonempty := by
    have he := d.labeling.component_edge e
    cases hc : component g e with
    | A =>
      have hn := (S.edgeA_samples _ (hc ▸ he)).1
      exact (Set.ncard_pos (s := SamplingData.edgeSamples s (edgeSet g e))
        (S.samples_finite.subset inter_subset_right)).mp (by rw [hn]; norm_num)
    | B =>
      have hn := (S.edgeB_samples _ (hc ▸ he)).1
      exact (Set.ncard_pos (s := SamplingData.edgeSamples s (edgeSet g e))
        (S.samples_finite.subset inter_subset_right)).mp (by
          rcases hn with hn | hn <;> rw [hn] <;> norm_num)
    | C =>
      rw [S.edgeC_samples _ (hc ▸ he)]
      exact Set.singleton_nonempty _
  let Q (e : Edge s) : Set ℝ := Icc 0 1 ∩ (g.edge e) ⁻¹' SamplingData.samples s
  have hQfinite (e : Edge s) : (Q e).Finite :=
    S.samples_finite.of_injOn (f := g.edge e) (fun _ hr ↦ hr.2)
      (fun _ hr _ ht he ↦ g.edge_injective e hr.1 ht.1 he)
  have hQinterior (e : Edge s) (r : ℝ) (hr : r ∈ Q e) : r ∈ Ioo (0 : ℝ) 1 := by
    have hv := (S.samples_in_boundary hr.2).2
    have h0 : r ≠ 0 := by
      intro he
      apply hv
      simpa [he, g.edge_start] using hvertex e
    have h1 : r ≠ 1 := by
      intro he
      apply hv
      simpa [he, g.edge_finish] using hvertex (ChebyshevGeometry.next e)
    exact ⟨lt_of_le_of_ne hr.1.1 (Ne.symm h0), lt_of_le_of_ne hr.1.2 h1⟩
  have hQsample (e : Edge s) (r : ℝ) (hr : r ∈ Q e) :
      g.edge e r ∈ SamplingData.edgeSamples s (edgeSet g e) :=
    ⟨⟨r, hQinterior e r hr, rfl⟩, hr.2⟩
  have hQnonempty (e : Edge s) : (Q e).Nonempty := by
    obtain ⟨p, ⟨r, hr, rfl⟩, hp⟩ := hsampleNonempty e
    exact ⟨r, ⟨Ioo_subset_Icc_self hr, hp⟩⟩
  have hquadratic (e : Edge s) (r : ℝ) (hr : r ∈ Q e) :
      deriv (sourceMomentZ d e) r = 0 ∧ 0 < deriv (deriv (sourceMomentZ d e)) r := by
    have hh := S.quadratic (edgeSet g e) (hopen e) (g.edge e) r (Ioo 0 1)
      isOpen_Ioo (hQinterior e r hr)
      (((hedge e).mono Ioo_subset_Icc_self).of_le (by simp))
      (fun t ht ↦ ⟨t, ht, rfl⟩) (hQsample e r hr) (g.edge_regular e r hr.1)
    obtain ⟨c, hc, _, hd, hdd, _⟩ := hh
    rw [hZ]
    exact ⟨hd, by rw [hdd]; positivity⟩
  let D (e : Edge s) : QuadraticMomentData (sourceMomentZ d e) := {
    measure := μ e
    finite := hfinite e
    samples := (hQfinite e).toFinset
    nonempty := (hQfinite e).toFinset_nonempty.mpr (hQnonempty e)
    interior := fun r hr ↦ hQinterior e r ((hQfinite e).mem_toFinset.mp hr)
    continuous := (hZsmooth e).continuousOn
    nonnegative := by
      intro r _
      rw [hZ]
      exact S.Z_nonnegative _
    zeros := by
      intro r hr
      rw [hZ, S.Z_zero_iff, Set.Finite.mem_toFinset]
      exact ⟨fun h ↦ ⟨hr, h⟩, fun h ↦ h.2⟩
    local_density := by
      intro r hr
      have hrQ := (hQfinite e).mem_toFinset.mp hr
      obtain ⟨ρ, hρ, hρpos, hμ⟩ := hdensity e
      refine ⟨Ioo 0 1, ρ, isOpen_Ioo, hQinterior e r hrQ, subset_rfl,
        ((hZsmooth e).mono Ioo_subset_Icc_self).of_le (by simp),
        (hquadratic e r hrQ).1, (hquadratic e r hrQ).2, hρ,
        fun t ht ↦ (hρpos t ht).le, hρpos r (hQinterior e r hrQ),
        hμ _ isOpen_Ioo subset_rfl⟩ }
  have hsamplerSmooth (e b : Edge s) :
      ContDiffOn ℝ ∞ (sourceMomentSampler d e b) (Icc 0 1) := by
    unfold sourceMomentSampler
    split_ifs
    · have heq : (fun r ↦ MvPolynomial.eval (edgePoint d e r) (sampler d b)) =
          fun r ↦ EdgeSampling.evalAt (sampler d b) (g.edge e r) := by
        funext r
        exact hcoordinate _ _
      rw [heq]
      exact (hpoly _).comp_contDiffOn (hedge e)
    · exact contDiffOn_const
  refine ⟨D, fun _ ↦ rfl, fun e b ↦ (hsamplerSmooth e b).continuousOn, ?_, ?_⟩
  · intro e b r hr
    exact ⟨Ioo 0 1, isOpen_Ioo, (D e).interior r hr,
      ((hsamplerSmooth e b).mono Ioo_subset_Icc_self).of_le (by simp)⟩
  · intro e b r hr
    unfold sourceMomentSampler
    by_cases hc : component g b = component g e
    · rw [ite_eq_left hc]
      rw [show MvPolynomial.eval (edgePoint d e r) (sampler d b) =
          EdgeSampling.evalAt (sampler d b) (g.edge e r) from hcoordinate _ _]
      exact sourceSampler_value d S e b _
        (hQsample e r ((hQfinite e).mem_toFinset.mp hr)) hc
    · rw [ite_eq_right hc]
      have hne : e ≠ b := fun h ↦ hc (congrArg (component g) h.symm)
      simp [hne]

end Hilbert16
