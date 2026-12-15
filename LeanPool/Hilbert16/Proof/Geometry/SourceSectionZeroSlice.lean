/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SourceEdgeSaddleData
public import LeanPool.Hilbert16.Proof.Geometry.SaddleHalfOrbitComparison
public import LeanPool.Hilbert16.Proof.Geometry.FirstHitEndpoint
public import Mathlib.Analysis.Normed.Module.Normalize

/-! The complete zero-splitting slice of source-compatible section data.
Source: §2.3, lines 239–250; PROOF_ROUTE Section 2, items 3–5. -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.HostSectionGaps
open HostSourceFamily SeparatrixGap SourceEdgeSaddleData

/-- A section meeting its reference edge only at the origin has zero gap on the full
small zero-q slice. Source: §2.3. At each tau the source orbit covers exactly the same
edge. Its injectivity and the geometric section condition exclude all other hits.
Compare it with each certified half-orbit using the fixed normalized edge rays;
first-hit uniqueness gives zero signed coordinates. The speeds and eigenvalues may vary. -/
theorem sourceSectionZeroSlice {s : ℕ} {d : HostSourceFamily.Data s} {T δ : ℝ}
    (A : SourceEdgeSaddleData.Data d T δ) (D : HostSectionGaps.Data d T)
    (hglobal : ∀ e, (D.localData e).domain = univ)
    (hunique : ∀ e z, z ∈ edgePoint d e '' Ioo (0 : ℝ) 1 →
      z ∈ (D.localData e).crossSection.image →
      z = (D.localData e).crossSection.parametrization 0)
    (τ : ℝ) (hτ : |τ| < δ) (hp : (0, τ) ∈ D.parameters) :
    (∀ e, (D.localData e).unstableCoordinate (0, τ) = 0 ∧
      (D.localData e).stableCoordinate (0, τ) = 0 ∧
      (D.localData e).unstableIntersection (0, τ) =
        (D.localData e).crossSection.parametrization 0 ∧
      (D.localData e).stableIntersection (0, τ) =
        (D.localData e).crossSection.parametrization 0) ∧ gap D (0, τ) = 0 := by
  have hcoords e : (D.localData e).unstableCoordinate (0, τ) = 0 ∧
      (D.localData e).stableCoordinate (0, τ) = 0 := by
    obtain ⟨γ, hγzero, hγinj, hγrange, hγderiv, _, hγbot, hγtop, hγout, hγin, _⟩ :=
      A.orbit_exists e τ hτ (D.sectionPosition e) (D.sectionPosition_mem e)
    have hγ : IsIntegralCurve γ (fun _ ↦ parameterField d T (0, τ)) := hγderiv
    have hγcenter : γ 0 = (D.localData e).crossSection.parametrization 0 :=
      hγzero.trans (D.section_origin e).symm
    have hγavoid t (ht : t ≠ 0) : γ t ∉ (D.localData e).crossSection.image := by
      intro hm
      have he := hunique e (γ t) (hγrange ▸ mem_range_self t) hm
      exact ht (hγinj (he.trans hγcenter.symm))
    have hout : (D.localData e).outgoing.equilibrium (0, τ) = edgePoint d e 0 :=
      (D.outgoing_endpoint e (0, τ) hp).trans (A.edge_start e).symm
    have hin : (D.localData e).incoming.equilibrium (0, τ) = edgePoint d e 1 :=
      (D.incoming_endpoint e (0, τ) hp).trans (A.edge_finish e).symm
    have hrout : (D.localData e).outgoing.ray (0, τ) = outgoingRay d e := by
      obtain ⟨c, hc, he⟩ := D.outgoing_direction e (0, τ) hp
      calc
        _ = NormedSpace.normalize ((D.localData e).outgoing.ray (0, τ)) :=
          (NormedSpace.normalize_eq_self_of_norm_eq_one
            ((D.localData e).outgoing.ray_unit (0, τ) hp)).symm
        _ = NormedSpace.normalize (deriv (edgePoint d e) 0) :=
          he ▸ NormedSpace.normalize_smul_of_pos hc _
        _ = outgoingRay d e := rfl
    have hrin : (D.localData e).incoming.ray (0, τ) = incomingRay d e := by
      obtain ⟨c, hc, he⟩ := D.incoming_direction e (0, τ) hp
      calc
        _ = NormedSpace.normalize ((D.localData e).incoming.ray (0, τ)) :=
          (NormedSpace.normalize_eq_self_of_norm_eq_one
            ((D.localData e).incoming.ray_unit (0, τ) hp)).symm
        _ = NormedSpace.normalize (-deriv (edgePoint d e) 1) :=
          he ▸ NormedSpace.normalize_smul_of_pos hc _
        _ = incomingRay d e := by simp only [NormedSpace.normalize, incomingRay, norm_neg]
    have h0 : (0 : ℝ) ∈ Ioo (-(D.localData e).crossSection.radius)
        (D.localData e).crossSection.radius :=
      ⟨neg_neg_of_pos (D.localData e).crossSection.radius_pos,
        (D.localData e).crossSection.radius_pos⟩
    constructor
    · obtain ⟨hu, R, η, _, hη, hηzero, hηlimit, hηray, _, _, hηavoid⟩ :=
        (D.localData e).unstable_hit (0, τ) hp
      have hc := saddleHalfOrbitComparison (D.localData e).domain_open
        (D.localData e).field_smooth (D.localData e).outgoing (0, τ) hp
        1 (Or.inl rfl) (by simpa using (D.localData e).outgoing_rate_pos (0, τ) hp)
        η γ (hη.mono (by intro t ht; simpa using ht)) (hγ.isIntegralCurveOn _)
        (by simp [hglobal]) (by simp [hglobal])
        (by simpa using hηlimit) (by simpa [hout] using hγbot)
        (by simpa using hηray) (by simpa [hout, hrout] using hγout)
      exact signedEndpoint_eq_of_halfOrbitComparison (D.localData e).crossSection
        1 one_ne_zero η γ _ 0 hu h0 hηzero hγcenter
        (by simpa using hηavoid) (fun t ht ↦ hγavoid t (by simpa using ne_of_lt ht)) hc
    · obtain ⟨hu, R, η, _, hη, hηzero, hηlimit, hηray, _, _, hηavoid⟩ :=
        (D.localData e).stable_hit (0, τ) hp
      have hc := saddleHalfOrbitComparison (D.localData e).domain_open
        (D.localData e).field_smooth (D.localData e).incoming (0, τ) hp
        (-1) (Or.inr rfl) (by simpa using (D.localData e).incoming_rate_neg (0, τ) hp)
        η γ (hη.mono (by intro t ht; simpa using ht)) (hγ.isIntegralCurveOn _)
        (by simp [hglobal]) (by simp [hglobal])
        (by simpa only [neg_one_mul, Function.comp_def] using
          hηlimit.comp tendsto_neg_atBot_atTop)
        (by simpa only [neg_one_mul, Function.comp_def, hin] using
          hγtop.comp tendsto_neg_atBot_atTop)
        (by simpa only [neg_one_mul, Function.comp_def] using
          hηray.comp tendsto_neg_atBot_atTop)
        (by simpa only [neg_one_mul, Function.comp_def, hin, hrin] using
          hγin.comp tendsto_neg_atBot_atTop)
      exact signedEndpoint_eq_of_halfOrbitComparison (D.localData e).crossSection
        (-1) (by norm_num) η γ _ 0 hu h0 hηzero hγcenter
        (by simpa using hηavoid) (fun t ht ↦ hγavoid t (by intro he; simp [he] at ht)) hc
  constructor
  · intro e
    exact ⟨(hcoords e).1, (hcoords e).2,
      congrArg _ (hcoords e).1, congrArg _ (hcoords e).2⟩
  · funext e
    change (D.localData e).unstableCoordinate (0, τ) -
      (D.localData e).stableCoordinate (0, τ) = 0
    simp only [(hcoords e).1, (hcoords e).2, sub_self]

end Hilbert16.HostSectionGaps
