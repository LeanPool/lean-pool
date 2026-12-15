/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.OpenIncoming.Geometry
public import LeanPool.Hilbert16.Proof.Geometry.HostEdgeIncidence
public import LeanPool.Hilbert16.Analysis.ODE.TubeCoordinates
public import LeanPool.Hilbert16.Topology.TimeCoordinateSection

/-! # No repeated section hit on a supported incoming leg

Source: §2.4, lines 269–280; the regular factors of the return map.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage.OpenIncoming
open HostSourceFamily
open Hilbert16Target (Plane)

/-- Every supported incoming leg starting on the retained section avoids that whole
section at all later times, for every supplied parameter.

Source: §2.4, lines 269–280. The supplied product inclusion puts the entire incoming
support in the preceding tube target. Its inverse time coordinate increases by
elapsed physical time, whereas every point of the physical section has inverse time zero. -/
theorem incomingSupportNoReturn {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    {D₀ : HostSectionGaps.Data d T} (G : Geometry D₀) (k : Edge s) :
    ∃ W : Set (Parameters s), IsOpen W ∧ (0 : Parameters s) ∈ W ∧
      W ⊆ G.D.parameters ∧ ∀ p ∈ W, ∀ L : ℝ, 0 ≤ L → ∀ path : ℝ → Plane,
      IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L) →
      (∀ t ∈ Icc 0 L, path t ∈ G.N.incoming k) →
      path 0 ∈ (G.D.localData (previous k)).crossSection.image →
      ∀ t ∈ Ioc 0 L, path t ∉ (G.D.localData (previous k)).crossSection.image := by
  obtain ⟨hl, hh, hw, hsource, _, hti, hf, _, hbase, hstart, hode⟩ :=
    G.tubes (previous k)
  refine ⟨G.D.parameters, G.parameters_open, G.zero_mem, Subset.rfl, ?_⟩
  intro p hp L hL path hpath hcontained hzero
  let S := (G.D.localData (previous k)).crossSection
  have hclock := (G.tube (previous k)).tubeCoordinates_integralCurve
    G.D.parameters (Ioo (G.lo (previous k)) (G.hi (previous k)))
    (Ioo (-G.width (previous k)) (G.width (previous k))) isOpen_Ioo hsource hf
    (hti.differentiableOn (by simp)) (parameterField d T) hode p (Icc 0 L)
    (convex_Icc 0 L) path hpath
    (fun t ht ↦ hbase ⟨hp, Or.inr (by simpa only [next_previous] using hcontained t ht)⟩)
  have hwidth (r : ℝ) (hr : r ∈ Ioo (-S.radius) S.radius) :
      r ∈ Ioo (-G.width (previous k)) (G.width (previous k)) :=
    ⟨lt_trans (neg_lt_neg (G.widths (previous k))) hr.1,
      lt_trans hr.2 (G.widths (previous k))⟩
  apply ((G.tube (previous k)).timeCoordinate_section_avoidance p S.parametrization
    (Ioo (-S.radius) S.radius) (fun r hr ↦ ?_) (fun r hr ↦ ?_) path L
    (fun t ht ↦ ?_)).1 hzero
  · rw [hsource]
    exact ⟨hp, ⟨hl, hh⟩, hwidth r hr⟩
  · apply Prod.ext
    · apply hf
      rw [hsource]
      exact ⟨hp, ⟨hl, hh⟩, hwidth r hr⟩
    · exact hstart p hp r (hwidth r hr)
  · simpa only [sub_zero] using congrArg Prod.fst (hclock 0 ⟨le_rfl, hL⟩ t ht)

end Hilbert16.HostCyclicPassage.OpenIncoming
