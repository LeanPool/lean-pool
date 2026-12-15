/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.TensorIndicatorPartition
public import LeanPool.Hilbert16.Proof.Geometry.SourceSamplerBridge
public import LeanPool.Hilbert16.Proof.Geometry.SamplingRows
public import Mathlib.Tactic.Push

/-!
# Source samplers cannot vanish simultaneously within a component

Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §2.3, lines 217–250;
coord/PROOF_ROUTE.md, Section 2, item 3.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.HostSourceFamily

open Set EdgeSampling SamplingData

/-- A sample with vanishing component F lies on exactly one labeled F edge.
Existence is the sample incidence property; two different vanishing factors would
make it a vertex. Disjointness of the labeled open edges proves uniqueness. -/
theorem sample_unique_edge {s : ℕ} (d : HostSourceFamily.Data s)
    (S : Specification s) (F : PerturbationFamily.Component) (p : ℝ × ℝ)
    (hp : p ∈ samples s) (hF : componentValue s F p = 0) :
    ∃! b : Edge s, component d.labeling.geometry b = F ∧
      p ∈ edgeSet d.labeling.geometry b := by
  obtain ⟨E, hE, hpE⟩ := S.samples_on_edges p hp
  rw [← d.labeling.edge_set] at hE
  obtain ⟨b, rfl⟩ := hE
  have hzero := (d.labeling.component_edge b).2.2 hpE
  have hbd := (S.samples_in_boundary hp).1
  have hnv := (S.samples_in_boundary hp).2
  have hc : component d.labeling.geometry b = F := by
    cases hcomp : component d.labeling.geometry b <;> cases F <;>
      simp_all [componentValue, vertices]
  refine ⟨b, ⟨hc, hpE⟩, ?_⟩
  intro c hc
  by_contra hne
  exact Set.disjoint_left.mp (d.labeling.geometry.edge_disjoint c b hne) hc.2 hpE

/-- The edge indicators for one component sum to one at every node of that
component's grid, because the unique edge contributes one and every other edge zero. -/
theorem sample_indicator_sum {s : ℕ} (d : HostSourceFamily.Data s)
    (S : Specification s) (F : PerturbationFamily.Component) (p : ℝ × ℝ)
    (hp : p ∈ samples s) (hF : componentValue s F p = 0) :
    ∑ b ∈ Finset.univ.filter (fun b ↦ component d.labeling.geometry b = F),
      @ite ℝ (p ∈ edgeSet d.labeling.geometry b) (Classical.propDecidable _) 1 0 = 1 := by
  classical
  obtain ⟨b, hb, huniq⟩ := sample_unique_edge d S F p hp hF
  rw [Finset.sum_eq_single b]
  · simp [hb.2]
  · intro c hc hcb
    apply ite_eq_right
    intro hpc
    exact hcb (huniq c ⟨(Finset.mem_filter.mp hc).2, hpc⟩)
  · simp [hb.1]

/-- The sum of the actual A samplers is the constant polynomial one, not just
one on the sampling grid. This is the ordinary Lagrange partition of unity with
the disjoint edge indicators as its data. -/
theorem source_sampler_sum_A {s : ℕ} (d : HostSourceFamily.Data s)
    (S : Specification s) :
    ∑ b ∈ Finset.univ.filter (fun b ↦ component d.labeling.geometry b = .A),
      sampler d b = 1 := by
  have hs := d.two_le
  let B := Finset.univ.filter (fun b ↦ component d.labeling.geometry b = .A)
  have hgrid (i : Fin s) (x : ℝ) (hx : x ∈ S.rowA i) :
      (x, SamplingData.d s i) ∈ samples s :=
    Or.inl (Or.inl ⟨⟨i, rfl⟩, (S.rowA_iff i x).mp hx⟩)
  have hpoly (b : Edge s) (hb : b ∈ B) : sampler d b =
      indicatorPolynomial (SamplingData.d s) S.rowA (edgeSet d.labeling.geometry b) := by
    simp only [sampler, (Finset.mem_filter.mp hb).2]
    simp_rw [(sourceRows_eq S).1]
    exact samplerOnRows_eq_indicator _ _ _ _ hgrid
  change (∑ b ∈ B, sampler d b) = 1
  calc
    _ = ∑ b ∈ B, indicatorPolynomial (SamplingData.d s) S.rowA
        (edgeSet d.labeling.geometry b) := Finset.sum_congr rfl hpoly
    _ = 1 := indicator_partition B _ _ _ (by omega) (sampling_distinct_heights s).1
      (fun i ↦ Finset.card_pos.mp (by rw [S.rowA_count]; omega))
      (fun i x hx ↦ sample_indicator_sum d S .A _ (hgrid i x hx)
        ((S.rowA_iff i x).mp hx))

/-- The B samplers also sum to one; an edge with two samples is counted once
as an edge, while its indicator includes both grid nodes. -/
theorem source_sampler_sum_B {s : ℕ} (d : HostSourceFamily.Data s)
    (S : Specification s) :
    ∑ b ∈ Finset.univ.filter (fun b ↦ component d.labeling.geometry b = .B),
      sampler d b = 1 := by
  have hs := d.two_le
  let B := Finset.univ.filter (fun b ↦ component d.labeling.geometry b = .B)
  have hgrid (i : Fin (s + 1)) (x : ℝ) (hx : x ∈ S.rowB i) :
      (x, SamplingData.e s i) ∈ samples s :=
    Or.inl (Or.inr ⟨⟨i, rfl⟩, (S.rowB_iff i x).mp hx⟩)
  have hpoly (b : Edge s) (hb : b ∈ B) : sampler d b =
      indicatorPolynomial (SamplingData.e s) S.rowB (edgeSet d.labeling.geometry b) := by
    simp only [sampler, (Finset.mem_filter.mp hb).2]
    simp_rw [(sourceRows_eq S).2]
    exact samplerOnRows_eq_indicator _ _ _ _ hgrid
  change (∑ b ∈ B, sampler d b) = 1
  calc
    _ = ∑ b ∈ B, indicatorPolynomial (SamplingData.e s) S.rowB
        (edgeSet d.labeling.geometry b) := Finset.sum_congr rfl hpoly
    _ = 1 := indicator_partition B _ _ _ (by omega) (sampling_distinct_heights s).2.1
      (fun i ↦ Finset.card_pos.mp (by rw [S.rowB_count]; omega))
      (fun i x hx ↦ sample_indicator_sum d S .B _ (hgrid i x hx)
        ((S.rowB_iff i x).mp hx))

/-- At every point of the plane, at least one sampler of the chosen edge's
component is nonzero. For A and B this follows by evaluating the partition of
unity. For C the sampler of the edge itself is identically one. -/
theorem source_sampler_nonzero {s : ℕ} (d : HostSourceFamily.Data s)
    (S : Specification s) (e : Edge s) (z : Hilbert16Target.Plane) :
    ∃ b : Edge s, component d.labeling.geometry b = component d.labeling.geometry e ∧
      MvPolynomial.eval z (sampler d b) ≠ 0 := by
  classical
  have of_sum (F : PerturbationFamily.Component)
      (hsum : ∑ b ∈ Finset.univ.filter (fun b ↦ component d.labeling.geometry b = F),
        sampler d b = 1) :
      ∃ b : Edge s, component d.labeling.geometry b = F ∧
        MvPolynomial.eval z (sampler d b) ≠ 0 := by
    by_contra hn
    push Not at hn
    have heval := congrArg (MvPolynomial.eval z) hsum
    simp only [MvPolynomial.eval_sum, map_one] at heval
    have hzero : (∑ b ∈ Finset.univ.filter
        (fun b ↦ component d.labeling.geometry b = F),
        MvPolynomial.eval z (sampler d b)) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      exact hn b (Finset.mem_filter.mp hb).2
    rw [hzero] at heval
    exact zero_ne_one heval
  cases hc : component d.labeling.geometry e with
  | A => exact of_sum .A (source_sampler_sum_A d S)
  | B => exact of_sum .B (source_sampler_sum_B d S)
  | C => exact ⟨e, hc, by simp [sampler, hc]⟩

end Hilbert16.HostSourceFamily
