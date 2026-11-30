/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.TransitionShorterOfCornerHit
public import LeanPool.Hilbert16.Proof.Geometry.TransitionStrictCornerObstruction

/-! # The exact corner-hit obstruction to endpoint uniqueness
Source: manuscript §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
This module supplies a checked reduction, not a geometric avoidance assertion.
-/

@[expose] public section

noncomputable section
open Set
open scoped Topology
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)

/-- Source: manuscript §2.4, endpoint comparison.
Under incoming/outgoing separation and outgoing arrival avoidance, uniqueness of
all supported durations at one input is equivalent to excluding terminal-section
hits in the outgoing-supported part of every strict corner phase. The forward
implication truncates at such a hit. The reverse implication applies the checked
strict-corner localization to either possible strict ordering of two durations.
This exact criterion adds no claim that the required exclusion already holds. -/
theorem transition_duration_unique_iff_no_corner_hit
    {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    {D : HostSectionGaps.Data d T} {N : Neighborhoods D}
    {p : Parameters s} {k : Edge s} (x : ℝ)
    (hinout : Disjoint (N.incoming k) (N.outgoing k))
    (harrive : ∀ L : ℝ, 0 < L → ∀ path : ℝ → Plane,
      IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L) →
      (∀ t ∈ Icc 0 L, path t ∈ N.outgoing k) →
      path L ∈ (D.localData k).crossSection.image →
      ∀ t ∈ Ico 0 L, path t ∉ (D.localData k).crossSection.image) :
    (∀ y₁ y₂ L₁ L₂ α β,
      IsTransition D N p k x y₁ L₁ α → IsTransition D N p k x y₂ L₂ β → L₁ = L₂) ↔
    (∀ y L α, IsTransition D N p k x y L α →
      ∀ entry exit, 0 < entry → entry < exit → exit < L →
      (∀ t ∈ Icc 0 entry, α t ∈ N.incoming k) →
      (∀ t ∈ Icc entry exit, α t ∈ N.sector p k) →
      ∀ t ∈ Ioo entry exit, α t ∈ N.outgoing k →
      α t ∉ (D.localData k).crossSection.image) := by
  constructor
  · intro hunique y L α h entry exit he hex hxL hin hmid t ht ho hs
    obtain ⟨z, hz, htL⟩ := exists_shorter_transition_of_corner_hit
      h entry exit he hex hxL hin hmid t ht ho hs
    exact htL.ne (hunique z y t L α α hz h)
  · intro havoid y₁ y₂ L₁ L₂ α β h₁ h₂
    have hnotlt {ya yb La Lb : ℝ} {a b : ℝ → Plane}
        (ha : IsTransition D N p k x ya La a)
        (hb : IsTransition D N p k x yb Lb b) : ¬ La < Lb := by
      intro hlt
      obtain ⟨entry, exit, he, hex, hxL, hin, hmid, hout⟩ := hb.2.2.2.2.2.2.2.2
      obtain ⟨hentry, hexit, hpoint⟩ := shorter_transition_endpoint_in_strict_corner
        hinout harrive ha hb hlt entry exit he hex hxL hin hmid hout
      have hab : a La = b La := transitionPath_eqOn ha hb
        ⟨ha.2.2.2.2.1.le, le_min le_rfl hlt.le⟩
      rw [hab] at hpoint
      exact havoid yb Lb b hb entry exit he hex hxL hin hmid La
        ⟨hentry, hexit⟩ hpoint.1.2 hpoint.2
    exact le_antisymm (le_of_not_gt (hnotlt h₂ h₁)) (le_of_not_gt (hnotlt h₁ h₂))

end Hilbert16.HostCyclicPassage
