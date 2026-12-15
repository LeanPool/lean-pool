/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostNominalRecutBoxes
public import LeanPool.Hilbert16.Proof.Geometry.TransitionTerminalSectionAvoidance

/-! # Recut source data compatible with uniformly terminal-ball-contained boxes

Source: manuscript §2.4, lines 269–280; PROOF_ROUTE Section 2 items 4–5.
This is a construction of NEW cuts and regular corridors, retaining the source field,
physical sections and both hit functions. It does not reattach arbitrary old transitions.
-/

@[expose] public section

noncomputable section
open Set
open scoped Topology
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)

/-- Recut actual source edges at small oriented chart faces while retaining uniform
terminal-ball containment on the SAME new parameter neighborhood.

Source: §2.4, lines 269–280, expanding the local choices before composing the forward
Dulac and regular passages. DAG: G11B_TerminalBallRecutBoxes.
Proof: obtain a common terminal-ball neighborhood and positive square bounds from
`exists_terminalSection_avoiding_chart_boxes`. Apply `hostNominalRecutBoxes` with each
axis bound intersected with its square bound and with the parameter neighborhood
intersected with the requested W. Thus its new face centers give the actual deeper
source cuts, not merely smaller boxes unrelated to the cuts. That construction enlarges
regular corridors and preserves the old local balls and actual branch-hit witnesses.
Every new closed rectangular box is a subset of the selected square for every retained
parameter. Transfer ball containment through the retained radius, and apply the original
branch-route section exclusion. Equality of the two total hit functions gives equality
of the original geometric gap, including its total extension. The supplied O may encode
further nominal support exclusions. No support, tube or transition existence is asserted.
-/
theorem terminalBallRecutBoxes {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 ≤ T) (D₀ : HostSectionGaps.Data d T)
    (C : ∀ k, HostNominalSaddleChartData D₀ k)
    (a b : Edge s → ℝ) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k)
    (hin : ∀ k, ∀ x ∈ Ioc 0 (a k), (C k).H 0 (x, 0) ∈
      edgePoint d (previous k) '' Ioo (D₀.incomingCut (previous k)) 1)
    (hout : ∀ k, ∀ y ∈ Ioc 0 (b k), (C k).H 0 (0, y) ∈
      edgePoint d k '' Ioo 0 (D₀.outgoingCut k))
    (O : Edge s → Set Plane) (hO : ∀ k, IsOpen (O k))
    (hvertex : ∀ k, vertexPoint d k ∈ O k)
    (W : Set (Parameters s)) (hW : IsOpen W) (hW0 : (0 : Parameters s) ∈ W) :
    ∃ (D : HostSectionGaps.Data d T) (u v : Edge s → ℝ),
      D.parameters ⊆ D₀.parameters ∩ W ∧
      (∀ k, D.parameters ⊆ (C k).W) ∧
      D.sectionPosition = D₀.sectionPosition ∧
      (∀ e, (D.localData e).crossSection = (D₀.localData e).crossSection ∧
        (D.localData e).stableCoordinate = (D₀.localData e).stableCoordinate ∧
        (D.localData e).unstableCoordinate = (D₀.localData e).unstableCoordinate ∧
        (D.localData e).outgoing.radius = (D₀.localData e).outgoing.radius ∧
        (D.localData e).incoming.radius = (D₀.localData e).incoming.radius ∧
        (D₀.localData e).outgoing.corridor ⊆ (D.localData e).outgoing.corridor ∧
        (D₀.localData e).incoming.corridor ⊆ (D.localData e).incoming.corridor) ∧
      gap D = gap D₀ ∧
      (∀ k, 0 < u k ∧ u k < a k ∧ 0 < v k ∧ v k < b k ∧
        3 * u k < (C k).radius ∧ 3 * v k < (C k).radius ∧
        (C k).H 0 (u k, 0) = edgePoint d (previous k) (D.incomingCut (previous k)) ∧
        (C k).H 0 (0, v k) = edgePoint d k (D.outgoingCut k) ∧
        IsCompact ((C k).H 0 '' (Icc (0 : ℝ) (2 * u k) ×ˢ Icc (0 : ℝ) (2 * v k))) ∧
        (C k).H 0 '' (Icc (0 : ℝ) (2 * u k) ×ˢ Icc (0 : ℝ) (2 * v k)) ⊆ O k) ∧
      (∀ k p, p ∈ D.parameters →
        (C k).H p '' (Icc (0 : ℝ) (2 * u k) ×ˢ Icc (0 : ℝ) (2 * v k)) ⊆
          Metric.ball (vertexPoint d k) (D.localData k).outgoing.radius ∧
        Disjoint ((C k).H p '' (Icc (0 : ℝ) (2 * u k) ×ˢ Icc (0 : ℝ) (2 * v k)))
          (D.localData k).crossSection.image) := by
  have hcont (k : Edge s) :
      ContinuousAt (fun z : Parameters s × (ℝ × ℝ) ↦ (C k).H z.1 z.2) (0, 0) := by
    obtain ⟨hopen, hzero, _, hr, _, _, hH, _⟩ := (C k).valid
    apply hH.continuousOn.continuousAt
    apply (hopen.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds
    exact ⟨hzero, ⟨⟨neg_lt_zero.mpr hr, hr⟩, ⟨neg_lt_zero.mpr hr, hr⟩⟩⟩
  obtain ⟨U, r, hU, hU0, _, hr, hball⟩ :=
    exists_terminalSection_avoiding_chart_boxes D₀ (fun k p z ↦ (C k).H p z)
      hcont (fun k ↦ ((C k).valid.2.2.2.2.2.1 0 (C k).valid.2.1).2) a ha
  obtain ⟨D, u, v, hD, hDC, hposition, hlocal, hbox⟩ := hostNominalRecutBoxes
    d T hT D₀ C (fun k ↦ min (a k) (r k)) (fun k ↦ min (b k) (r k))
    (fun k ↦ lt_min (ha k) (hr k).1) (fun k ↦ lt_min (hb k) (hr k).1)
    (fun k x hx ↦ hin k x ⟨hx.1, hx.2.trans (min_le_left _ _)⟩)
    (fun k y hy ↦ hout k y ⟨hy.1, hy.2.trans (min_le_left _ _)⟩)
    O hO hvertex (W ∩ U) (hW.inter hU) ⟨hW0, hU0⟩
  refine ⟨D, u, v, (fun p hp ↦ ⟨(hD hp).1, (hD hp).2.1⟩), hDC,
    hposition, hlocal, ?_, ?_, ?_⟩
  · funext p e
    simp only [gap, SeparatrixGap.vectorGap, SeparatrixGap.LocalData.gap,
      (hlocal e).2.1, (hlocal e).2.2.1]
  · intro k
    obtain ⟨hu, hua, hv, hvb, rest⟩ := hbox k
    exact ⟨hu, hua.trans_le (min_le_left _ _), hv, hvb.trans_le (min_le_left _ _), rest⟩
  · intro k p hp
    have hsub : Icc (0 : ℝ) (2 * u k) ×ˢ Icc (0 : ℝ) (2 * v k) ⊆
        Icc (0 : ℝ) (2 * r k) ×ˢ Icc (0 : ℝ) (2 * r k) := by
      intro z hz
      have hu := (hbox k).2.1.trans_le (min_le_right (a k) (r k))
      have hv := (hbox k).2.2.2.1.trans_le (min_le_right (b k) (r k))
      exact ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, ⟨hz.2.1, by linarith [hz.2.2]⟩⟩
    obtain ⟨hb', hs'⟩ := hball k p (hD hp).2.2
    constructor
    · rw [(hlocal k).2.2.2.1]
      exact (image_mono hsub).trans hb'
    · rw [(hlocal k).1]
      exact hs'.mono_left (image_mono hsub)

end Hilbert16.HostCyclicPassage
