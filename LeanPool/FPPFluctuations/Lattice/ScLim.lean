/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.LawLimit
public import LeanPool.FPPFluctuations.Lattice.Planar.Monge
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.Metrizable.ContinuousMap

/-!
# Compact-open limits of Lipschitz fields

An origin tail bound gives compact containment for fields with a common Lipschitz constant.
Weak limits preserve closed constraints, and convergence in law to a fixed field gives
uniform convergence in probability on each compact window.

The module also exports the law toolkit and the convexity theorem for Monge difference kernels
used to identify subsequent limits.
-/

public section

namespace FPPLattice

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

/-- A common Lipschitz constant and a bound at the origin give compactness in the
compact-open topology (scales.tex, lines 428–429). -/
theorem sc_isCompact_lipschitz_value (L : ℝ≥0) (M : ℝ) :
    IsCompact {f : C(EuclideanSpace ℝ (Fin 2), ℝ) |
      LipschitzWith L (f : EuclideanSpace ℝ (Fin 2) → ℝ) ∧ |f 0| ≤ M} := by
  let S := {f : C(EuclideanSpace ℝ (Fin 2), ℝ) |
    LipschitzWith L (f : EuclideanSpace ℝ (Fin 2) → ℝ) ∧ |f 0| ≤ M}
  let T := {g : EuclideanSpace ℝ (Fin 2) → ℝ | LipschitzWith L g ∧ |g 0| ≤ M}
  have himage : ContinuousMap.toFun '' S = T := by
    ext g
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact hf
    · intro hg
      exact ⟨⟨g, hg.1.continuous⟩, hg, rfl⟩
  apply ArzelaAscoli.isCompact_of_equicontinuous S
  · rw [himage]
    have hclosed : IsClosed T :=
      (isClosed_setOfPred_lipschitzWith L).inter
        (isClosed_le (continuous_apply 0).abs continuous_const)
    let R := fun z : EuclideanSpace ℝ (Fin 2) => M + (L : ℝ) * ‖z‖
    have hbox : IsCompact (univ.pi fun z => Icc (-R z) (R z)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    refine hbox.of_isClosed_subset hclosed ?_
    intro g hg
    refine mem_univ_pi.mpr fun z => abs_le.mp ?_
    have hd := hg.1.dist_le_mul z 0
    rw [Real.dist_eq, dist_zero_right] at hd
    calc
      |g z| = |(g z - g 0) + g 0| := by rw [sub_add_cancel]
      _ ≤ |g z - g 0| + |g 0| := abs_add_le _ _
      _ ≤ (L : ℝ) * ‖z‖ + M := add_le_add hd hg.2
      _ = R z := add_comm _ _
  · have hc : Continuous (fun t : ℝ => (L : ℝ) * t) := continuous_const.mul continuous_id
    have hlim : Tendsto (fun t : ℝ => (L : ℝ) * t) (𝓝 0) (𝓝 0) := by
      have h := hc.tendsto 0
      change Tendsto _ _ (𝓝 ((L : ℝ) * 0)) at h
      rwa [mul_zero] at h
    exact (Metric.uniformEquicontinuous_of_continuity_modulus (fun t : ℝ => (L : ℝ) * t) hlim
      (fun f : S => (f.val : EuclideanSpace ℝ (Fin 2) → ℝ))
      (fun x y f => f.property.1.dist_le_mul x y)).equicontinuous

/-- Eventual almost-sure membership of a closed set passes to a weak limit. -/
theorem sc_ae_closed_of_law_limit {E : Type*} [TopologicalSpace E]
[TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] (ν : ℕ → ProbabilityMeasure E) (Λ : ProbabilityMeasure E)
    (hν : Tendsto ν atTop (𝓝 Λ)) (s : Set E) (hs : IsClosed s)
    (hfull : ∀ᶠ j in atTop, ∀ᵐ z ∂(ν j : Measure E), z ∈ s) :
    ∀ᵐ z ∂(Λ : Measure E), z ∈ s := by
  have heq : (fun j => (ν j : Measure E) s) =ᶠ[atTop] fun _ => 1 :=
    hfull.mono fun _ hj => (mem_ae_iff_prob_eq_one hs.measurableSet).mp hj
  have hle := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hν hs
  rw [limsup_congr heq, limsup_const] at hle
  exact (mem_ae_iff_prob_eq_one hs.measurableSet).mpr (le_antisymm (prob_le_one) hle)

/-- Tight origin values and a uniform Lipschitz bound yield a subsequential compact-open
law supported on the same Lipschitz locus (scales.tex, lines 428–429 and 468). -/
theorem sc_exists_subseq_tendsto_lipschitz_laws {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (L : ℝ≥0)
    (U : ℕ → Ω → C(EuclideanSpace ℝ (Fin 2), ℝ))
    (hU : ∀ j, Measurable (U j))
    (hL : ∀ j ω, LipschitzWith L (U j ω : EuclideanSpace ℝ (Fin 2) → ℝ))
    (h0 : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ j,
      (P : Measure Ω) {ω | M < |U j ω 0|} ≤ ENNReal.ofReal ε) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ Λ : ProbabilityMeasure C(EuclideanSpace ℝ (Fin 2), ℝ),
      Tendsto (fun j => P.map (U (σ j))) atTop (𝓝 Λ) ∧
      ∀ᵐ (f : C(EuclideanSpace ℝ (Fin 2), ℝ)) ∂(Λ : Measure C(EuclideanSpace ℝ (Fin 2), ℝ)),
        LipschitzWith L (f : EuclideanSpace ℝ (Fin 2) → ℝ) := by
  let laws := fun j => P.map (U j)
  have ht : IsTightMeasureSet {((μ : ProbabilityMeasure C(EuclideanSpace ℝ (Fin 2), ℝ)) :
      Measure C(EuclideanSpace ℝ (Fin 2), ℝ)) | μ ∈ range laws} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro δ hδ
    by_cases htop : δ = ∞
    · exact ⟨∅, isCompact_empty, fun _ _ => htop ▸ le_top⟩
    obtain ⟨M, _, hM⟩ := h0 δ.toReal (ENNReal.toReal_pos hδ.ne' htop)
    let K := {f : C(EuclideanSpace ℝ (Fin 2), ℝ) |
      LipschitzWith L (f : EuclideanSpace ℝ (Fin 2) → ℝ) ∧ |f 0| ≤ M}
    have hK : IsCompact K := sc_isCompact_lipschitz_value L M
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    change (P.map (U j) : Measure _) Kᶜ ≤ δ
    rw [P.map_apply' (hU j).aemeasurable hK.isClosed.measurableSet.compl]
    have hpre : U j ⁻¹' Kᶜ = {ω | M < |U j ω 0|} := by
      ext ω
      simp only [mem_preimage, mem_compl_iff, K, mem_ofPred_eq, hL j ω, true_and, not_le]
    rw [hpre, ← ENNReal.ofReal_toReal htop]
    exact hM j
  obtain ⟨Λ, _, σ, hσ, hΛ⟩ :=
    (isCompact_closure_of_isTightMeasureSet ht).tendsto_subseq
      (x := laws) (fun j => subset_closure (mem_range_self j))
  refine ⟨σ, hσ, Λ, hΛ, ?_⟩
  let S := {f : C(EuclideanSpace ℝ (Fin 2), ℝ) |
    LipschitzWith L (f : EuclideanSpace ℝ (Fin 2) → ℝ)}
  have hS : IsClosed S := (isClosed_setOfPred_lipschitzWith L).preimage continuous_coeFun
  apply sc_ae_closed_of_law_limit (fun j => laws (σ j)) Λ hΛ S hS
  refine Eventually.of_forall fun j => (mem_ae_iff_prob_eq_one hS.measurableSet).mpr ?_
  change (P.map (U (σ j)) : Measure _) S = 1
  have hpre : U (σ j) ⁻¹' S = univ := eq_univ_of_forall fun ω => hL (σ j) ω
  rw [P.map_apply' (hU (σ j)).aemeasurable hS.measurableSet, hpre, measure_univ]

/-- A deterministic weak limit gives uniform convergence in probability on compact
windows (scales.tex, line 561). -/
theorem sc_tendsto_compact_window_in_probability {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (U : ℕ → Ω → C(EuclideanSpace ℝ (Fin 2), ℝ))
    (hU : ∀ j, Measurable (U j)) (f : C(EuclideanSpace ℝ (Fin 2), ℝ))
    (hlim : Tendsto (fun j => P.map (U j)) atTop (𝓝 (⟨Measure.dirac f, inferInstance⟩ :
    ProbabilityMeasure _)))
    (K : Set (EuclideanSpace ℝ (Fin 2))) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun j => (P : Measure Ω) {ω | ∃ z ∈ K, ε < |U j ω z - f z|}) atTop (𝓝 0) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  -- The closed error event is the projection of a closed relation along the compact window.
  let R := {p : C(EuclideanSpace ℝ (Fin 2), ℝ) × K |
    ε ≤ |p.1 (p.2 : EuclideanSpace ℝ (Fin 2)) - f p.2|}
  let B := Prod.fst '' R
  have hR : IsClosed R :=
    isClosed_le continuous_const
      (((continuous_fst.eval (continuous_subtype_val.comp continuous_snd)).sub
        (f.continuous.comp (continuous_subtype_val.comp continuous_snd))).abs)
  have hB : IsClosed B := isClosedMap_fst_of_compactSpace R hR
  have hf : f ∉ B := by
    rintro ⟨⟨g, z⟩, hz, rfl⟩
    have hz' : ε ≤ |g z - g z| := hz
    rw [sub_self, abs_zero] at hz'
    exact hε.not_ge hz'
  have hupper := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hB
  have hzero : (Measure.dirac f) B = 0 := by
    rw [Measure.dirac_apply' _ hB.measurableSet, indicator_of_notMem hf]
  change atTop.limsup (fun j => (P.map (U j) : Measure _) B) ≤ (Measure.dirac f) B at hupper
  rw [hzero] at hupper
  refine tendsto_const_nhds.squeeze
    (tendsto_of_le_liminf_of_limsup_le zero_le hupper) (fun _ => zero_le) ?_
  intro j
  change (P : Measure Ω) {ω | ∃ z ∈ K, ε < |U j ω z - f z|} ≤ (P.map (U j) : Measure _) B
  rw [P.map_apply' (hU j).aemeasurable hB.measurableSet]
  apply measure_mono
  rintro ω ⟨z, hz, herr⟩
  exact ⟨(U j ω, ⟨z, hz⟩), herr.le, rfl⟩

end FPPLattice
