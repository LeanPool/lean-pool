/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.UnbufferedNominalSupportSeed
public import LeanPool.Hilbert16.Proof.Geometry.NominalSupportSeedInput
public import LeanPool.Hilbert16.Proof.Geometry.CompactSupportSectionBuffer

/-! # Reserving the initial section patch in a nominal support seed

Source: §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
-/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily

/-- Complete an unbuffered nominal seed without changing its analytic data or supports.

Source: §2.4, lines 253–280, the reserved initial section patch.
DAG: G11B_NominalSupportSeedBufferRetained.
Proof: apply CompactSupports.exists_section_buffer at the last edge, with the last tube's
positive width as the bound. The existing regular/corner and regular/regular exclusions
provide the hypotheses, even after corners have acquired their nominal chart boxes. Copy
the charts, tubes, cuts, parameters, supports and physical sections literally; use the new
positive buffer and its three exclusion conclusions for the only missing fields.
Return reflexive equalities of D,H,u,v so callers can transport additional evidence
about exactly the supplied witnesses, including all-parameter terminal-ball containment. -/
theorem UnbufferedNominalSupportSeed.toSeedInputRetained
    {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ} {D₀ : HostSectionGaps.Data d T}
    (G : UnbufferedNominalSupportSeed D₀) : ∃ S : NominalSupportSeedInput D₀, S.D = G.D ∧ S.H
      = G.H ∧ S.u = G.u ∧ S.v = G.v := by
  obtain ⟨b, hb, hbw, _, hc, hi, ho⟩ := G.K.exists_section_buffer (last s)
    (G.width (last s)) (G.tubes (last s)).2.2.1
    G.incoming_incoming G.outgoing_outgoing G.incoming_corner G.outgoing_corner
  exact ⟨{
    D := G.D
    buffer := b
    K := G.K
    H := G.H
    u := G.u
    v := G.v
    speed := G.speed
    A := G.A
    B := G.B
    tube := G.tube
    lo := G.lo
    hi := G.hi
    width := G.width
    parameters_sub := G.parameters_sub
    parameters_open := G.parameters_open
    zero_mem := G.zero_mem
    position := G.position
    sections := G.sections
    buffer_pos := hb
    buffer_width := hbw
    widths := G.widths
    corner_corner := G.corner_corner
    incoming_incoming := G.incoming_incoming
    outgoing_outgoing := G.outgoing_outgoing
    incoming_corner := G.incoming_corner
    outgoing_corner := G.outgoing_corner
    incoming_outgoing := G.incoming_outgoing
    corner_patch := hc
    incoming_patch := hi
    outgoing_patch := ho
    charts := G.charts
    tubes := G.tubes
    nominal_box_subset := G.nominal_box_subset }, rfl, rfl, rfl, rfl⟩

end Hilbert16.HostCyclicPassage
