/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostNominalSmallBox
public import LeanPool.Hilbert16.Proof.Geometry.HostSectionRecut
public import LeanPool.Hilbert16.Proof.Geometry.HostEdgeIncidence

/-! # Simultaneous nominal boxes and actual source-edge recutting

Source: §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
-/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)

/-- Positive oriented chart axes can be cut simultaneously inside prescribed vertex
neighborhoods, retaining compact closed boxes and the original actual section hits.

Source: §2.4, lines 253–280, finite nominal box selection and source recutting.
DAG: G11B_HostNominalRecutBoxes.
Proof: at each vertex apply smallPositiveBox below the two positive axis bounds.
The resulting face centers lie on the incident open tails, so choose their actual
source edge parameters. The incoming cut of edge e is the incoming face parameter
chosen at next e; previous(next e)=e and next(previous k)=k give the required cyclic
identifications. Each closed box lies inside the open chart source because twice its
face coordinates are smaller than the chart radius. Its image is therefore compact.
Intersect the finitely many chart parameter neighborhoods with the prescribed open
neighborhood, and apply hostSectionRecut to these deeper cuts. It retains the exact
sections, hit-coordinate functions, local balls and original orbit witnesses.
The prescribed spatial neighborhoods may already have been selected to be separated;
this theorem does not assume or manufacture any separation or inner-quadrant inclusion. -/
theorem hostNominalRecutBoxes {s : ℕ} (d : HostSourceFamily.Data s)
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
      (∀ k, 0 < u k ∧ u k < a k ∧ 0 < v k ∧ v k < b k ∧
        3 * u k < (C k).radius ∧ 3 * v k < (C k).radius ∧
        (C k).H 0 (u k, 0) = edgePoint d (previous k) (D.incomingCut (previous k)) ∧
        (C k).H 0 (0, v k) = edgePoint d k (D.outgoingCut k) ∧
        IsCompact ((C k).H 0 '' (Icc (0 : ℝ) (2 * u k) ×ˢ Icc (0 : ℝ) (2 * v k))) ∧
        (C k).H 0 '' (Icc (0 : ℝ) (2 * u k) ×ˢ Icc (0 : ℝ) (2 * v k)) ⊆ O k) := by
  classical
  have hboxes (k : Edge s) := (C k).smallPositiveBox (O k) (hO k) (hvertex k)
    (a k) (b k) (ha k) (hb k)
  choose u v hu hua hv hvb hur hvr hbox using hboxes
  have hcuts (k : Edge s) : ∃ ri ro : ℝ,
      ri ∈ Ioo (D₀.incomingCut (previous k)) 1 ∧ ro ∈ Ioo 0 (D₀.outgoingCut k) ∧
      (C k).H 0 (u k, 0) = edgePoint d (previous k) ri ∧
      (C k).H 0 (0, v k) = edgePoint d k ro := by
    obtain ⟨ri, hri, hi⟩ := hin k (u k) ⟨hu k, (hua k).le⟩
    obtain ⟨ro, hro, ho⟩ := hout k (v k) ⟨hv k, (hvb k).le⟩
    exact ⟨ri, ro, hri, hro, hi.symm, ho.symm⟩
  choose ri ro hri hro hfacei hfaceo using hcuts
  have hcompact (k : Edge s) :
      IsCompact ((C k).H 0 '' (Icc (0 : ℝ) (2 * u k) ×ˢ Icc (0 : ℝ) (2 * v k))) := by
    obtain ⟨_, h0, _, hr, _, hsrc, _⟩ := (C k).valid
    apply (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    apply ((C k).H 0).continuousOn.mono
    intro z hz
    apply (hsrc 0 h0).1
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2, hu k, hv k, hur k, hvr k]
  let P := W ∩ ⋂ k, (C k).W
  have hP : IsOpen P := hW.inter (isOpen_iInter_of_finite (fun k ↦ (C k).valid.1))
  have hP0 : (0 : Parameters s) ∈ P :=
    ⟨hW0, mem_iInter.mpr (fun k ↦ (C k).valid.2.1)⟩
  have hincut (e : Edge s) :
      ri (ChebyshevGeometry.next e) ∈ Ico (D₀.incomingCut e) 1 := by
    have h := hri (ChebyshevGeometry.next e)
    rw [previous_next] at h
    exact ⟨h.1.le, h.2⟩
  obtain ⟨D, hD, hposition, hroD, hriD, hlocal⟩ := hostSectionRecut d T hT D₀
    ro (fun e ↦ ri (ChebyshevGeometry.next e))
    (fun e ↦ ⟨(hro e).1, (hro e).2.le⟩)
    hincut
    P hP hP0
  refine ⟨D, u, v, (fun p hp ↦ ⟨(hD hp).1, (hD hp).2.1⟩),
    (fun k p hp ↦ mem_iInter.mp (hD hp).2.2 k), hposition, hlocal, fun k ↦
      ⟨hu k, hua k, hv k, hvb k, hur k, hvr k, ?_, ?_, hcompact k, hbox k⟩⟩
  · simpa only [hriD, next_previous] using hfacei k
  · simpa only [hroD] using hfaceo k

end Hilbert16.HostCyclicPassage
