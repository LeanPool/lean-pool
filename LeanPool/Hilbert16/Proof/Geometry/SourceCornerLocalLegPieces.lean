/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Paper.ForwardDulac
public import LeanPool.Hilbert16.Proof.Geometry.SourceCornerRegularCuts
public import LeanPool.Hilbert16.Proof.Geometry.HostNominalSaddleDulac
public import LeanPool.Hilbert16.Proof.Geometry.HostChartPassageSmooth
public import LeanPool.Hilbert16.Proof.Geometry.ChartPassagePhysical

/-! # Source corner legs on separate open regular domains

Source: manuscript §2.4, lines 253–274, with the corrected forward direction.
This is the geometric construction before choosing a compact parameter control set
and a common signed scalar radius. All paths use the original physical vector field.
-/

@[expose] public section

noncomputable section
namespace Hilbert16
open Set HostSourceFamily HostSectionGaps ForwardDulac
open scoped ContDiff

/-- Construct the three geometric legs, retaining the open domains of the regular legs.

Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §2.4 lines 253–274;
coord/PROOF_ROUTE.md, Section 2 items 4–5. DAG: G11_SourceCornerLocalLegPieces.
This expands the omitted geometric argument; it is not a scalar transport hypothesis.

Proof to be formalized:
1. Apply sourceEdgeSaddleData and hostSaddleConnections at fixed T. The source vertex
jet is independent of q. Identify Parameters s with finite real coordinates by E,
and the target Plane with real pairs. Apply parameter_saddle_charts at corner k.
The negative and positive rates are uniquely determined by the source eigenpairs,
so their quotient is perturbedRatio d tau k. Each chart axis tangent is a nonzero
multiple of its fixed source eigenray. Choose its sign at zero, reflect that axis,
and restrict parameters so the coefficient stays positive. The square is symmetric;
constant reflections preserve the positive factorized speed bounds and conjugacy.
Choose the square smaller than the distance along both incident branches to their
supplied physical sections. The source oriented edges identify the inner quadrant.

2. Choose a compact parameter ball inside this chart neighborhood with zero in its
interior. Apply factorized_forward_dulac there. Its fixed cuts u0,v0 give the physical
maps inputCut(p,t)=H(p,(u0,t)) and outputCut(p,y)=H(p,(y,v0)). Retain corner, C,
t0, nu_min, eta and K. The raw expansion has zero offset and eta<min(1,nu_min).
On each closed positive passage the two coordinates stay positive, including the
endpoints, so chart injectivity excludes the vertex. Retain its positive duration b.
For every positive input the passage is a finite regular orbit transverse to both
cuts. Apply localPassage near that input. The monotonicity of the factorized vertical
coordinate and ODE uniqueness identify its local hitting time and scalar output with
the ones already selected by factorized_forward_dulac. These identifications glue the
local smooth functions, giving joint smoothness of b and corner for positive inputs.
Restrict to the interior of the compact parameter ball; expansion bounds restrict
without changing constants. No extension of b or corner to input zero is needed.

3. At nominal parameter zero, source edge orbits connect the incoming physical section
to the incoming cut, and the outgoing cut to the outgoing physical section, in finite
positive times. The cuts lie closer to the saddle, so both times are strictly positive.
Apply localPassage to each reference regular arc, using the smooth moving cut sections.
Factorized speed bounds and chart invertibility prove cut transversality; the supplied
LocalData gives physical transversality. Translate each physical section by its GIVEN
smooth stable coordinate. SaddleHalfOrbitComparison with the prescribed source rays
identifies the axis half-orbits with the given stable and unstable half-orbits. Their
no-other-section-hit clauses force incoming(p,0)=0 and
outgoing(p,0)=unstableCoordinate(p)-stableCoordinate(p)=gap D0 p k exactly.
At zero the given inward orientations select the inner sector. Regular passage
invertibility and preservation of that side give positive scalar derivatives at zero.
Continuity preserves these derivative signs on smaller open domains A and B. Shrink
these domains so all durations remain positive and physical coordinates stay inside
the original centered intervals. Their total scalar functions may be extended
arbitrarily outside A and B. Their restrictions are jointly smooth there.

4. Intersect the finitely many parameter neighborhoods with the earlier ball interior
and D0.parameters, obtaining an open U containing zero. Restrict the estimates and
positive-input smoothness to E '' U. Keep the two open regular domains A and B around
(0,0), with the exact endpoint and zero-coordinate identities wherever the corresponding
domain applies. The three original-field paths are recorded separately. This step does
not choose a common signed strip or compact parameter set; sourceCornerLegPieces makes
those choices using an ordinary product neighborhood and a smaller closed parameter ball.
Resonant ratios and ratios below one are allowed. The regular domains include input zero;
the corner domain only includes positive inputs. All physical sections and centers are
unchanged, and no common domain for the composed passage is claimed. -/
theorem sourceCornerLocalLegPieces {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
    (hglobal : ∀ j, (D₀.localData j).domain = univ)
    (hstrip : ∀ p ∈ D₀.parameters, |p.2| < ratioRadius d)
    (hsmooth : ∀ j, ContDiffOn ℝ ∞ (D₀.localData j).unstableCoordinate D₀.parameters ∧
      ContDiffOn ℝ ∞ (D₀.localData j).stableCoordinate D₀.parameters)
    (hinward : ∀ j, ∀ t ∈ Ioo (0 : ℝ) (D₀.localData j).crossSection.radius,
      finTwoArrowEquiv ℝ ((D₀.localData j).crossSection.parametrization t) ∈
        ChebyshevData.domain s) (k : Edge s) :
    ∃ (U : Set (Parameters s)), IsOpen U ∧ (0 : Parameters s) ∈ U ∧ U ⊆ D₀.parameters ∧
      ∃ (m : ℕ) (E : Parameters s ≃L[ℝ] (Fin m → ℝ))
        (nu C : (Fin m → ℝ) → ℝ) (corner : (Fin m → ℝ) → ℝ → ℝ)
        (t₀ nu_min eta K : ℝ) (A B : Set ((Fin m → ℝ) × ℝ))
        (incoming outgoing a b c : (Fin m → ℝ) → ℝ → ℝ)
        (inputCut outputCut : (Fin m → ℝ) → ℝ → Hilbert16Target.Plane),
        IsOpen A ∧ (0, 0) ∈ A ∧ IsOpen B ∧ (0, 0) ∈ B ∧
        ContinuousOn nu (E '' U) ∧ 0 < nu_min ∧ (∀ p ∈ E '' U, nu_min ≤ nu p) ∧
        eta < 1 ∧ eta < nu_min ∧
        HasWeightedExpansion (E '' U) nu (fun _ ↦ 0) C corner t₀ eta K ∧
        ContDiffOn ℝ ∞ (fun z : (Fin m → ℝ) × ℝ ↦ corner z.1 z.2)
          ((E '' U) ×ˢ Ioo 0 t₀) ∧
        ContDiffOn ℝ ∞ (fun z : (Fin m → ℝ) × ℝ ↦ incoming z.1 z.2) A ∧
        ContDiffOn ℝ ∞ (fun z : (Fin m → ℝ) × ℝ ↦ outgoing z.1 z.2) B ∧
        ContDiffOn ℝ ∞ (fun z : (Fin m → ℝ) × ℝ ↦ a z.1 z.2) A ∧
        ContDiffOn ℝ ∞ (fun z : (Fin m → ℝ) × ℝ ↦ b z.1 z.2)
          ((E '' U) ×ˢ Ioo 0 t₀) ∧
        ContDiffOn ℝ ∞ (fun z : (Fin m → ℝ) × ℝ ↦ c z.1 z.2) B ∧
        (∀ p ∈ E '' U, (p, 0) ∈ A → incoming p 0 = 0 ∧ 0 < deriv (incoming p) 0) ∧
        (∀ p ∈ E '' U, (p, 0) ∈ B → 0 < deriv (outgoing p) 0) ∧
        (∀ p ∈ U, nu (E p) = perturbedRatio d p.2 k) ∧
        (∀ p ∈ U, (E p, 0) ∈ B → outgoing (E p) 0 = gap D₀ p k) ∧
        (∀ p ∈ U, ∀ x, (E p, x) ∈ A →
          x ∈ centeredInterval D₀ p (previous k) ∧ 0 < a (E p) x ∧
          ∃ α : ℝ → Hilbert16Target.Plane,
            IsIntegralCurveOn α (fun _ ↦ parameterField d T p) (Icc 0 (a (E p) x)) ∧
            α 0 = centeredParametrization D₀ p (previous k) x ∧
            α (a (E p) x) = inputCut (E p) (incoming (E p) x)) ∧
        (∀ p ∈ U, ∀ t ∈ Ioo 0 t₀,
          0 < b (E p) t ∧ ∃ β : ℝ → Hilbert16Target.Plane,
            IsIntegralCurveOn β (fun _ ↦ parameterField d T p) (Icc 0 (b (E p) t)) ∧
            β 0 = inputCut (E p) t ∧
            β (b (E p) t) = outputCut (E p) (corner (E p) t) ∧
            ∀ r ∈ Icc 0 (b (E p) t), β r ≠ vertexPoint d k) ∧
        (∀ p ∈ U, ∀ y, (E p, y) ∈ B →
          outgoing (E p) y ∈ centeredInterval D₀ p k ∧ 0 < c (E p) y ∧
          ∃ γ : ℝ → Hilbert16Target.Plane,
            IsIntegralCurveOn γ (fun _ ↦ parameterField d T p) (Icc 0 (c (E p) y)) ∧
            γ 0 = outputCut (E p) y ∧
            γ (c (E p) y) = centeredParametrization D₀ p k (outgoing (E p) y)) := by
  obtain ⟨C, hregular⟩ :=
    sourceCornerRegularCuts d T hT D₀ hglobal hstrip hsmooth hinward k
  obtain ⟨U, hU, h0U, hUC, m, E, nu, coeff, corner, u, v, t₀, nu_min, eta, K,
    hu, hur, hv, hvr, htv, hnu, hmin, hbound, heta1, hetamin, H, hratio, hpass⟩ := C.dulac
  obtain ⟨hcorner, b, hb, hpath⟩ := C.passage_smooth U hU hUC E u v t₀ hu hur hv hvr
    corner hpass
  obtain ⟨W, hW, h0W, hWC, A, B, incoming, outgoing, a, c,
    hA, h0A, hB, h0B, hin, hout, ha, hc, hin0, hout0, hgap, hlegA, hlegC⟩ :=
    hregular m E u v hu hur hv hvr
  have hEU : E '' (U ∩ W) ⊆ E '' U := image_mono inter_subset_left
  have hEW : E '' (U ∩ W) ⊆ E '' W := image_mono inter_subset_right
  let inputCut := fun p t ↦ C.H (E.symm p) (u, t)
  let outputCut := fun p t ↦ C.H (E.symm p) (t, v)
  refine ⟨U ∩ W, hU.inter hW, ⟨h0U, h0W⟩,
    (fun p hp ↦ C.valid.2.2.1 (hUC hp.1)),
    m, E, nu, coeff, corner, t₀, nu_min, eta, K, A, B,
    incoming, outgoing, a, b, c, inputCut, outputCut,
    hA, h0A, hB, h0B, hnu.mono hEU, hmin,
    (fun p hp ↦ hbound p (hEU hp)), heta1, hetamin, H.mono hEU,
    hcorner.mono (prod_mono hEU Subset.rfl), hin, hout, ha,
    hb.mono (prod_mono hEU Subset.rfl), hc,
    (fun p hp ↦ hin0 p (hEW hp)), (fun p hp ↦ hout0 p (hEW hp)),
    (fun p hp ↦ hratio p hp.1), (fun p hp ↦ hgap p hp.2), ?_, ?_, ?_⟩
  · intro p hp x hx
    simpa only [inputCut, E.symm_apply_apply] using hlegA p hp.2 x hx
  · intro p hp t ht
    obtain ⟨path, h⟩ := hpath p hp.1 t ht
    obtain ⟨hode, havoid⟩ := h.physical (hUC hp.1) hur hvr
    refine ⟨h.1, (fun r ↦ C.H p (path r)), hode, ?_, ?_, havoid⟩
    · simp only [inputCut, E.symm_apply_apply, h.2.1]
    · simp only [outputCut, E.symm_apply_apply, h.2.2.1]
  · intro p hp y hy
    simpa only [outputCut, E.symm_apply_apply] using hlegC p hp.2 y hy

end Hilbert16
