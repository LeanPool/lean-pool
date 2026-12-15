/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixGap

/-!
# Equality of first-hit endpoints

Source: §2.3 lines 232–250, expanding the first-hit uniqueness argument in
PROOF_ROUTE Section 2 items 3–4. No ODE existence or uniqueness theorem is used here.
-/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16.SeparatrixGap
open Hilbert16Target (Plane)

/-- Ordered half-orbits with no other section crossings have the same signed endpoint.
Source: the first-hit argument implicit in §2.3. Proof: any comparison time is zero,
since a strict half-time would be a forbidden section hit. Apply the section left inverse.
-/
theorem signedEndpoint_eq_of_halfOrbitComparison
    (S : SignedSection) (ε : ℝ) (hε : ε ≠ 0)
    (γ η : ℝ → Plane) (s r : ℝ)
    (hs : s ∈ Ioo (-S.radius) S.radius) (hr : r ∈ Ioo (-S.radius) S.radius)
    (hγzero : γ 0 = S.parametrization s) (hηzero : η 0 = S.parametrization r)
    (hγavoid : ∀ t, ε * t < 0 → γ t ∉ S.image)
    (hηavoid : ∀ t, ε * t < 0 → η t ∉ S.image)
    (hcompare : (∃ t, ε * t ≤ 0 ∧ γ t = η 0) ∨
      (∃ t, ε * t ≤ 0 ∧ η t = γ 0)) : s = r := by
  have hγmem : γ 0 ∈ S.image := ⟨s, hs, hγzero.symm⟩
  have hηmem : η 0 ∈ S.image := ⟨r, hr, hηzero.symm⟩
  have heq : γ 0 = η 0 := by
    rcases hcompare with ⟨t, ht, heq⟩ | ⟨t, ht, heq⟩
    · have ht0 : ε * t = 0 := ht.eq_or_lt.resolve_right (fun hlt ↦
        hγavoid t hlt (heq ▸ hηmem))
      have : t = 0 := (mul_eq_zero.mp ht0).resolve_left hε
      simpa [this] using heq
    · have ht0 : ε * t = 0 := ht.eq_or_lt.resolve_right (fun hlt ↦
        hηavoid t hlt (heq ▸ hγmem))
      have : t = 0 := (mul_eq_zero.mp ht0).resolve_left hε
      simpa [this] using heq.symm
  have := congrArg S.coordinate (hγzero.symm.trans (heq.trans hηzero))
  simpa only [S.left_inverse s hs, S.left_inverse r hr] using this

end Hilbert16.SeparatrixGap
