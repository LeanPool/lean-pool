/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SourceSamplerRows
public import LeanPool.Hilbert16.Proof.Geometry.SourceSamplerIndicators

/-! Exact source sampler identification, §2.3, lines 219–231. -/

@[expose] public section

noncomputable section
namespace Hilbert16.HostSourceFamily
open Set SamplingData EdgeSampling

/-- The exact source sampler takes its Kronecker value on every sample of an edge
of the same component. Source: §2.3, lines 227–231. Identify the full root rows,
expand the interpolants, and use disjointness of the positively labeled open edges. -/
theorem sourceSampler_value {s : ℕ} (d : Data s) (S : Specification s)
    (e b : Edge s) (p : ℝ × ℝ)
    (hp : p ∈ edgeSamples s (edgeSet d.labeling.geometry e))
    (hc : component d.labeling.geometry b = component d.labeling.geometry e) :
    evalAt (sampler d b) p = if e = b then 1 else 0 := by
  classical
  have hmem : p ∈ edgeSet d.labeling.geometry b ↔ e = b := by
    constructor
    · intro hb
      by_contra hne
      exact Set.disjoint_left.mp (d.labeling.geometry.edge_disjoint e b hne) hp.1 hb
    · intro he
      simpa [← he] using hp.1
  have he := d.labeling.component_edge e
  have hb := d.labeling.component_edge b
  cases hcomp : component d.labeling.geometry e with
  | A =>
    have hbc : component d.labeling.geometry b = .A := hc.trans hcomp
    have hrow := (sourceRows_eq S).1
    have hpoly : sampler d b =
        indicatorPolynomial (SamplingData.d s) S.rowA (edgeSet d.labeling.geometry b) := by
      simp only [sampler, hbc]
      simp_rw [hrow]
      apply samplerOnRows_eq_indicator
      intro i x hx
      exact Or.inl (Or.inl ⟨⟨i, rfl⟩, (S.rowA_iff i x).mp hx⟩)
    rw [hpoly, S.indicatorA_value _ p ((S.edgeA_samples _ (hcomp ▸ he)).2 hp)]
    simp only [hmem]
  | B =>
    have hbc : component d.labeling.geometry b = .B := hc.trans hcomp
    have hrow := (sourceRows_eq S).2
    have hpoly : sampler d b =
        indicatorPolynomial (SamplingData.e s) S.rowB (edgeSet d.labeling.geometry b) := by
      simp only [sampler, hbc]
      simp_rw [hrow]
      apply samplerOnRows_eq_indicator
      intro i x hx
      exact Or.inl (Or.inr ⟨⟨i, rfl⟩, (S.rowB_iff i x).mp hx⟩)
    rw [hpoly, S.indicatorB_value _ p ((S.edgeB_samples _ (hcomp ▸ he)).2 hp)]
    simp only [hmem]
  | C =>
    have hbc : component d.labeling.geometry b = .C := hc.trans hcomp
    have hpC : p ∈ samplesC := S.edgeC_samples _ (hcomp ▸ he) ▸ hp
    have hpb : p ∈ edgeSamples s (edgeSet d.labeling.geometry b) :=
      (S.edgeC_samples _ (hbc ▸ hb)).symm ▸ hpC
    have heb := hmem.mp hpb.1
    simp [sampler, hbc, evalAt, heb]
end Hilbert16.HostSourceFamily
