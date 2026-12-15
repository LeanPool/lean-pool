/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.HostNominalSaddleChartTails
public import LeanPool.Hilbert16.Proof.Geometry.HostSaddleConnections

/-! # The actual source connections in nominal saddle coordinates

Source: §§2.2–2.4, lines 209–280; PROOF_ROUTE Section 2 items 4–5.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- The complete source edges incident to a corner have nominal tails on the two
punctured axes of the supplied chart, with coordinates tending to zero.

Source: §§2.2–2.4, lines 209–280, expanding the incident-edge identification in the
cyclic neighborhood construction. DAG: G11B_HostNominalIncidentTails.
Proof: use hostSaddleConnections at q=0 and tau=0 and transport its complete trajectories
through the fixed linear equivalence to Plane. The Jordan edge partition excludes every
vertex from each open edge, so both trajectories avoid the selected corner. The incoming
endpoint is this corner by next(previous(k))=k, including the cyclic seam. Apply the
chart's incident_tails theorem to these actual trajectories. Their exact open-edge images,
injectivity and original field-time derivatives are retained. -/
theorem hostNominalIncidentTails {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 ≤ T) {D₀ : HostSectionGaps.Data d T} {k : Edge s}
    (C : HostNominalSaddleChartData D₀ k) :
    ∃ incoming outgoing : ℝ → Plane,
      Function.Injective incoming ∧ Function.Injective outgoing ∧
      range incoming = HostSectionGaps.edgePoint d (previous k) '' Ioo 0 1 ∧
      range outgoing = HostSectionGaps.edgePoint d k '' Ioo 0 1 ∧
      (∀ t, HasDerivAt incoming (parameterField d T 0 (incoming t)) t) ∧
      (∀ t, HasDerivAt outgoing (parameterField d T 0 (outgoing t)) t) ∧
      let u := fun t ↦ ((C.H 0).symm (incoming t)).1
      let v := fun t ↦ ((C.H 0).symm (outgoing t)).2
      Tendsto u atTop (𝓝 0) ∧ Tendsto v atBot (𝓝 0) ∧
        ∃ tin tout : ℝ,
          (∀ t ≥ tin, u t ∈ Ioo (-C.radius) C.radius ∧ u t ≠ 0 ∧
            incoming t = C.H 0 (u t, 0)) ∧
          (∀ t ≤ tout, v t ∈ Ioo (-C.radius) C.radius ∧ v t ≠ 0 ∧
            outgoing t = C.H 0 (0, v t)) := by
  let E := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  have hratio : |(0 : ℝ)| < ratioRadius d := by
    simpa [ratioRadius] using half_pos (d.ratio_pos (last s))
  have getPath (e : Edge s) : ∃ γ : ℝ → Plane,
      Function.Injective γ ∧
      range γ = HostSectionGaps.edgePoint d e '' Ioo 0 1 ∧
      (∀ t, HasDerivAt γ (parameterField d T 0 (γ t)) t) ∧
      Tendsto γ atBot (𝓝 (HostSectionGaps.vertexPoint d e)) ∧
      Tendsto γ atTop (𝓝 (HostSectionGaps.vertexPoint d (ChebyshevGeometry.next e))) ∧
      ∀ t j, γ t ≠ HostSectionGaps.vertexPoint d j := by
    obtain ⟨_, _, _, γ, hinj, hrange, hode, hbot, htop⟩ :=
      (hostSaddleConnections d T hT 0 hratio).2 e
    refine ⟨fun t ↦ E.symm (γ t), E.symm.injective.comp hinj, ?_, ?_,
      E.symm.continuous.continuousAt.tendsto.comp hbot,
      E.symm.continuous.continuousAt.tendsto.comp htop, ?_⟩
    · change range (E.symm ∘ γ) = _
      rw [range_comp, hrange, edgeSet, image_image]
      rfl
    · intro t
      have hfield : parameterField d T 0 (E.symm (γ t)) =
          E.symm (InvariantSaddles.pairValue (polynomialField d T 0 0) (γ t)) := by
        funext i
        fin_cases i <;> rfl
      rw [hfield]
      exact E.symm.hasFDerivAt.comp_hasDerivAt t (hode t)
    · intro t j heq
      have hm : γ t ∈ ChebyshevData.boundary s \ range d.labeling.geometry.vertex := by
        rw [d.labeling.geometry.edge_partition]
        have hedge : γ t ∈ edgeSet d.labeling.geometry e := hrange ▸ mem_range_self t
        exact mem_iUnion.mpr ⟨e, hedge⟩
      apply hm.2
      refine ⟨j, ?_⟩
      exact (E.symm.injective heq).symm
  obtain ⟨incoming, hinj, hinrange, hinODE, _, hinLimit, hinNe⟩ := getPath (previous k)
  obtain ⟨outgoing, houtinj, houtrange, houtODE, houtLimit, _, houtNe⟩ := getPath k
  refine ⟨incoming, outgoing, hinj, houtinj, hinrange, houtrange, hinODE, houtODE, ?_⟩
  apply C.incident_tails 0 C.valid.2.1 incoming outgoing hinODE houtODE
  · simpa only [next_previous] using hinLimit
  · exact houtLimit
  · exact fun t ↦ hinNe t k
  · exact fun t ↦ houtNe t k

end Hilbert16.HostCyclicPassage
