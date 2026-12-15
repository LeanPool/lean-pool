/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostNominalSaddleChartReflection
public import LeanPool.Hilbert16.Proof.Geometry.HostNominalSignedAxisCuts

/-! # Positive nominal face centers with the full exact-field chart data

Source: §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
-/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps

/-- Orient both positive axes toward the incident edges, strictly beyond the old cuts.

Source: §2.4, lines 253–280, the omitted cyclic neighborhood construction.
DAG: G11B_HostNominalOrientedAxisCuts.
Proof: hostNominalSignedAxisCuts supplies two fixed signs and positive coordinate bounds
on the actual source edges, strictly between the old cuts and the vertex. Apply the full
reflection theorem to these signs. Its pointwise chart identity changes the signed-axis
containments into positive-axis containments; its data retain every smoothness, exact-field,
ratio, half-orbit and confinement clause. The parameter neighborhood, radius and speed
bound are retained exactly. Interior-quadrant inclusion is a separate geometric assertion. -/
theorem hostNominalOrientedAxisCuts {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 ≤ T) {D₀ : HostSectionGaps.Data d T} {k : Edge s}
    (C : HostNominalSaddleChartData D₀ k) :
    ∃ (C' : HostNominalSaddleChartData D₀ k) (a b : ℝ),
      C'.W = C.W ∧ C'.radius = C.radius ∧ C'.c = C.c ∧
      0 < a ∧ a < C'.radius ∧ 0 < b ∧ b < C'.radius ∧
      (∀ x ∈ Ioc 0 a, C'.H 0 (x, 0) ∈
        edgePoint d (previous k) '' Ioo (D₀.incomingCut (previous k)) 1) ∧
      (∀ y ∈ Ioc 0 b, C'.H 0 (0, y) ∈
        edgePoint d k '' Ioo 0 (D₀.outgoingCut k)) := by
  obtain ⟨ε, δ, a, b, hε, hδ, ha, har, hb, hbr, hin, hout⟩ :=
    hostNominalSignedAxisCuts d T hT C
  obtain ⟨C', hW, hr, hc, hH, _⟩ := C.reflect ε δ hε hδ
  refine ⟨C', a, b, hW, hr, hc, ha, hr.symm ▸ har, hb, hr.symm ▸ hbr, ?_, ?_⟩
  · intro x hx
    simpa only [hH, mul_zero] using hin x hx
  · intro y hy
    simpa only [hH, mul_zero] using hout y hy

end Hilbert16.HostCyclicPassage
