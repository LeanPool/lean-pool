/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Whole-section avoidance from a tube time coordinate

Source: the first-return construction in §2.4, lines 269–280 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`, expanded in
`coord/PROOF_ROUTE.md`, Section 2 item 5. DAG: `G11B_TimeCoordinateSection`.
-/

@[expose] public section

namespace OpenPartialHomeomorph

/-- A path whose inverse time coordinate increases by elapsed time cannot hit the
time-zero section again after departure or before arrival.

Source: §2.4, lines 269–280; DAG `G11B_TimeCoordinateSection`. This elementary
argument supplies the whole-section exclusion in the expanded first-return proof.

Proof: Every section point is the image of `(p,(0,r))` in the chart source, so the
chart left-inverse identity gives inverse time zero on the entire section. At a
departure point the clock identity makes the inverse time equal to elapsed time,
which is strictly positive afterwards. At arrival, any earlier section hit would
give two zero inverse times; cancellation in the clock identity would equate the
earlier and terminal times, contradicting their strict order. Empty sections and
empty time intervals cause no problem. No differential equation hypothesis is
needed here: it is the caller's obligation to establish the clock identity.
-/
theorem timeCoordinate_section_avoidance {Q X : Type*}
    [TopologicalSpace Q] [TopologicalSpace X]
    (e : OpenPartialHomeomorph (Q × (ℝ × ℝ)) (Q × X))
    (p : Q) (σ : ℝ → X) (J : Set ℝ)
    (hsource : ∀ r ∈ J, (p, (0, r)) ∈ e.source)
    (hsection : ∀ r ∈ J, e (p, (0, r)) = (p, σ r))
    (path : ℝ → X) (L : ℝ)
    (hclock : ∀ t ∈ Set.Icc 0 L,
      (e.symm (p, path t)).2.1 = (e.symm (p, path 0)).2.1 + t) :
    (path 0 ∈ σ '' J → ∀ t ∈ Set.Ioc 0 L, path t ∉ σ '' J) ∧
    (path L ∈ σ '' J → ∀ t ∈ Set.Ico 0 L, path t ∉ σ '' J) := by
  have hzero : ∀ x ∈ σ '' J, (e.symm (p, x)).2.1 = 0 := by
    rintro x ⟨r, hr, rfl⟩
    have h := e.left_inv (hsource r hr)
    rw [hsection r hr] at h
    exact congrArg (fun z : Q × (ℝ × ℝ) ↦ z.2.1) h
  constructor
  · intro hstart t ht hhit
    have h := hclock t ⟨ht.1.le, ht.2⟩
    rw [hzero _ hhit, hzero _ hstart, zero_add] at h
    exact ht.1.ne h
  · intro hend t ht hhit
    have hterminal := hclock L ⟨ht.1.trans ht.2.le, le_rfl⟩
    have hearlier := hclock t ⟨ht.1, ht.2.le⟩
    rw [hzero _ hend] at hterminal
    rw [hzero _ hhit] at hearlier
    exact ht.2.ne (add_left_cancel (hearlier.symm.trans hterminal))

end OpenPartialHomeomorph
