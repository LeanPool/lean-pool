/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.TerminalBallNominalCornerSupports
public import LeanPool.Hilbert16.Proof.Geometry.NominalCornerSupportTubesRetained
public import LeanPool.Hilbert16.Proof.Geometry.NominalSupportSeedBufferRetained
public import LeanPool.Hilbert16.Proof.Geometry.NominalSupportSeedInteriorRetained

/-! # One nominal support seed carrying uniform terminal-ball containment

Source: manuscript §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
The closed boxes, actual recut faces, supports, tubes and physical sections all belong
 to the same returned seed. This does not impose new evidence on an arbitrary old seed.
-/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily

/-- Construct one complete nominal support seed with uniform containment of its own
moving closed double boxes in its outgoing local balls, preserving both original ball radii.

Source: §2.4, lines 253–280, expanding the neighborhood choices for the corrected forward
passage before rescaling. DAG: G11B_TerminalBallSupportSeed.
Proof: terminalBallNominalCornerSupports uses TerminalBallRecutBoxes inside separated
reference corner neighborhoods to choose the actual charts, face cuts and supports with
uniform ball containment. Adjoin regular tubes with toUnbufferedRetained. Its explicit
parameter inclusion restricts the same ball evidence; its chart/size equalities and
retained radii identify the new boxes and balls. Reserve the full initial section buffer
with toSeedInputRetained, then enlarge only corner supports with toSeedRetained. Both
conversions explicitly retain D,H,u,v, so transport the same evidence twice. All original
NominalSupportSeed conditions are supplied, including the section parametrization, inverse
coordinate, actual supplied hits and nominal interior margins. On retained parameters,
the hit equalities imply equality of the original geometric gap by its definition.
No later realization, transition map, or endpoint uniqueness is asserted here. -/
theorem terminalBallSupportSeed {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
    (reference : ReferenceSupportData D₀)
    (hinward : ∃ a : ℝ, 0 < a ∧ ∀ k : Edge s, ∀ x ∈ Ioo 0 a,
      (finTwoArrowEquiv ℝ) ((D₀.localData k).crossSection.parametrization x) ∈
        ChebyshevData.domain s) :
    ∃ G : NominalSupportSeed D₀,
      (∀ k, (G.D.localData k).outgoing.radius = (D₀.localData k).outgoing.radius ∧
        (G.D.localData k).incoming.radius = (D₀.localData k).incoming.radius) ∧
      (∀ k p, p ∈ G.D.parameters →
        G.H k p '' (Icc (0 : ℝ) (2 * G.u k) ×ˢ Icc (0 : ℝ) (2 * G.v k)) ⊆
          Metric.ball (HostSectionGaps.vertexPoint d k) (G.D.localData k).outgoing.radius) ∧
      (∀ p ∈ G.D.parameters, HostSectionGaps.gap G.D p = HostSectionGaps.gap D₀ p) := by
  obtain ⟨C, hCr, hCb⟩ := terminalBallNominalCornerSupports d T hT D₀ reference hinward
  obtain ⟨U, hsub, hH, hu, hv, hlocal⟩ := C.toUnbufferedRetained hT.le
  have hUr (k) :
      (U.D.localData k).outgoing.radius = (D₀.localData k).outgoing.radius ∧
      (U.D.localData k).incoming.radius = (D₀.localData k).incoming.radius :=
    ⟨(hlocal k).2.2.2.1.trans (hCr k).1, (hlocal k).2.2.2.2.trans (hCr k).2⟩
  have hUb (k p) (hp : p ∈ U.D.parameters) :
      U.H k p '' (Icc (0 : ℝ) (2 * U.u k) ×ˢ Icc (0 : ℝ) (2 * U.v k)) ⊆
        Metric.ball (HostSectionGaps.vertexPoint d k) (U.D.localData k).outgoing.radius := by
    rw [hH, hu, hv, (hlocal k).2.2.2.1]
    exact hCb k p (hsub hp)
  obtain ⟨B, hBD, hBH, hBu, hBv⟩ := U.toSeedInputRetained
  obtain ⟨G, hGD, hGH, hGu, hGv⟩ := B.toSeedRetained
  have hD := hGD.trans hBD
  refine ⟨G, ?_, ?_, ?_⟩
  · intro k
    rw [hD]
    exact hUr k
  · intro k p hp
    rw [hD] at hp ⊢
    rw [hGH.trans hBH, hGu.trans hBu, hGv.trans hBv]
    exact hUb k p hp
  · intro p hp
    funext k
    obtain ⟨hs, hu⟩ := (G.sections k).2.2.2 p hp
    simp only [HostSectionGaps.gap, SeparatrixGap.vectorGap, SeparatrixGap.LocalData.gap,
      hs, hu]

end Hilbert16.HostCyclicPassage
