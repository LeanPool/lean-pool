/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SamplingData
public import Mathlib.Data.Set.Card
public import LeanPool.Hilbert16.Proof.Geometry.InteriorBandEdges
public import LeanPool.Hilbert16.Proof.Geometry.TurningBandEdges
public import LeanPool.Hilbert16.Proof.Geometry.BottomEdgeEnumeration
public import LeanPool.Hilbert16.Proof.Geometry.BandEdgeExhaustion

/-! Enumeration of the source boundary edges, §2.3, lines 217–222. -/

@[expose] public section

noncomputable section
namespace Hilbert16.SamplingData
open ChebyshevData

/-- Enumeration of the five upper edge classes and the bottom edge.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 217–222.
DAG node `G04B_BandEdgeEnumeration`.

The bottom component, its endpoints and its sample are proved in
`bottomEdgeEnumeration`. The remaining source branch argument is split into
`interiorBandEdges` (adjacent row crossings on each monotone branch),
`turningBandEdges` (joining across peaks, valleys and the exterior ends), and
`bandEdgeExhaustion` (all successive marked graph intervals). Their docstrings
contain the full geometric arguments. Assemble their unchanged conclusions.
-/
theorem bandEdgeEnumeration (s : ℕ) (hs : 2 ≤ s) :
    let HasEndpointsAt (s : ℕ) (E : Set (ℝ × ℝ)) (a b : ℝ) : Prop :=
      ∃ p q : ℝ × ℝ, p ≠ q ∧ p ∈ vertices s ∧ q ∈ vertices s ∧
        closure E \ E = {p, q} ∧ p.2 = a ∧ q.2 = b
    let aBandEdges (s : ℕ) (i : Fin s) : Set (Set (ℝ × ℝ)) :=
      {E | IsComponentEdge s .A E ∧ ∀ p ∈ E,
        level s ⟨2 * i.val, by omega⟩ < p.2 ∧
          p.2 < level s ⟨2 * i.val + 1, by omega⟩}
    let bMiddleEdges (s : ℕ) (hs : 2 ≤ s) (i : Fin (s - 1)) : Set (Set (ℝ × ℝ)) :=
      {E | IsComponentEdge s .B E ∧ ∀ p ∈ E,
        level s ⟨2 * i.val + 1, by omega⟩ < p.2 ∧
          p.2 < level s ⟨2 * i.val + 2, by omega⟩}
    let bTopEdges (s : ℕ) (hs : 2 ≤ s) : Set (Set (ℝ × ℝ)) :=
      {E | IsComponentEdge s .B E ∧ ∀ p ∈ E,
        level s ⟨2 * s - 1, by omega⟩ < p.2}
    let bValleyEdges (s : ℕ) (hs : 2 ≤ s) : Set (Set (ℝ × ℝ)) :=
      {E | IsComponentEdge s .B E ∧
        (∀ p ∈ E, bottomLevel < p.2 ∧ p.2 < level s ⟨0, by omega⟩) ∧
        HasEndpointsAt s E (level s ⟨0, by omega⟩) (level s ⟨0, by omega⟩)}
    let bOuterEdges (s : ℕ) (hs : 2 ≤ s) : Set (Set (ℝ × ℝ)) :=
      {E | IsComponentEdge s .B E ∧
        (∀ p ∈ E, bottomLevel < p.2 ∧ p.2 < level s ⟨0, by omega⟩) ∧
        HasEndpointsAt s E bottomLevel (level s ⟨0, by omega⟩)}
    let HasRowSamples (s : ℕ) (E : Set (ℝ × ℝ)) (y : ℝ) (n : ℕ) : Prop :=
      edgeSamples s E = E ∩ {p | p.2 = y} ∧
        (edgeSamples s E).Finite ∧ (edgeSamples s E).ncard = n
    -- a_bands
    (∀ i : Fin s,
    (aBandEdges s i).Finite ∧ (aBandEdges s i).ncard = 2 * s ∧
    ∀ E ∈ aBandEdges s i,
      HasEndpointsAt s E (level s ⟨2 * i.val, by omega⟩)
        (level s ⟨2 * i.val + 1, by omega⟩) ∧ HasRowSamples s E (d s i) 1) ∧
    -- b_middle
    (∀ i : Fin (s - 1),
    (bMiddleEdges s hs i).Finite ∧ (bMiddleEdges s hs i).ncard = 2 * s ∧
    ∀ E ∈ bMiddleEdges s hs i,
      HasEndpointsAt s E (level s ⟨2 * i.val + 1, by omega⟩)
        (level s ⟨2 * i.val + 2, by omega⟩) ∧
      HasRowSamples s E (e s ⟨i.val + 1, by omega⟩) 1) ∧
    -- b_top
    ((bTopEdges s hs).Finite ∧ (bTopEdges s hs).ncard = s ∧
    ∀ E ∈ bTopEdges s hs,
      HasEndpointsAt s E (level s ⟨2 * s - 1, by omega⟩)
        (level s ⟨2 * s - 1, by omega⟩) ∧ HasRowSamples s E (e s ⟨s, by omega⟩) 2) ∧
    -- b_valley
    ((bValleyEdges s hs).Finite ∧ (bValleyEdges s hs).ncard = s - 1 ∧
    ∀ E ∈ bValleyEdges s hs, HasRowSamples s E (e s ⟨0, by omega⟩) 2) ∧
    -- b_outer
    ((bOuterEdges s hs).Finite ∧ (bOuterEdges s hs).ncard = 2 ∧
    ∀ E ∈ bOuterEdges s hs, HasRowSamples s E (e s ⟨0, by omega⟩) 1) ∧
    -- c_edge
    (∃ b : ℝ, 1 < b ∧
    let E : Set (ℝ × ℝ) := {p | -b < p.1 ∧ p.1 < b ∧ p.2 = bottomLevel}
    {E' | IsComponentEdge s .C E'} = {E} ∧
      closure E \ E = {(-b, bottomLevel), (b, bottomLevel)} ∧
      (-b, bottomLevel) ∈ vertices s ∧ (b, bottomLevel) ∈ vertices s ∧
      (0, bottomLevel) ∈ E ∧ edgeSamples s E = samplesC) ∧
    -- exhaustive
    (∀ E : Set (ℝ × ℝ), E ∈ openEdges s ↔
    (∃ i : Fin s, E ∈ aBandEdges s i) ∨
    (∃ i : Fin (s - 1), E ∈ bMiddleEdges s hs i) ∨
    E ∈ bTopEdges s hs ∨ E ∈ bValleyEdges s hs ∨ E ∈ bOuterEdges s hs ∨
    IsComponentEdge s .C E) := by
  obtain ⟨ha, hm⟩ := interiorBandEdges s hs
  obtain ⟨ht, hv, ho⟩ := turningBandEdges s hs
  exact ⟨ha, hm, ht, hv, ho, bottomEdgeEnumeration s hs, bandEdgeExhaustion s hs⟩

end Hilbert16.SamplingData
