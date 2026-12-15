/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P174.Def

/-! # Database of Ring Theory logic entry 000529 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000529`: "ring is maximal ring ===> ring is almost maximal ring".

`P171` ("maximal ring") is "commutative and linearly compact" (`P170`); `P174` ("almost maximal
ring") is "`R ⧸ I` is a maximal ring for every nonzero ideal `I`". So the rule is *not*
definitional: it needs the (standard, easy) fact that **a quotient of a linearly compact ring is
linearly compact**, and the hypothesis `I ≠ ⊥` is never used — the conclusion holds for every
ideal `I`.

Proof of the transfer: given a system of congruences `xBar ≡ c i [J i]` in `R ⧸ I` that is finitely
solvable, pull it back along the surjection `π : R → R ⧸ I` to the system
`x ≡ c' i [π⁻¹(J i)]` where `π (c' i) = c i`. Finite solvability lifts because `π` is surjective
(lift a finite solution `yBar` to any `y` with `π y = yBar`), so linear compactness of `R`
produces a
global solution `x`, and `π x` solves the original system.

Both properties are symmetric (commutativity is bundled by `ofCommRingProperty`), so no
handedness question arises; note that `P170` itself is one-sided and, per this repo's
convention, is the *left* linear-compactness condition — which is what both `P171` and `P174`
are built from, so the reading is consistent on both sides of the implication. -/
@[dart_ring_theorem]
theorem T529 : P171 R → P174 R := by
  dsimp [P171, P174]
  rintro ⟨hcomm, hlc⟩
  refine ⟨hcomm, ?_⟩
  let : CommRing R := IsMulCommutative.instCommRing
  intro I _hI
  refine ⟨inferInstance, ?_⟩
  intro ι J c hfin
  -- Choose preimages of the constants `c i` under the quotient map.
  choose c' hc' using fun i => Ideal.Quotient.mk_surjective (c i)
  -- The pulled-back system is finitely solvable, since the quotient map is surjective.
  have hfin' : ∀ s : Finset ι, ∃ x : R, ∀ i ∈ s, x - c' i ∈ (J i).comap (Ideal.Quotient.mk I) := by
    intro s
    obtain ⟨y, hy⟩ := hfin s
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨x, fun i hi => ?_⟩
    rw [Ideal.mem_comap, map_sub, hc' i]
    exact hy i hi
  obtain ⟨x, hx⟩ := hlc ι (fun i => (J i).comap (Ideal.Quotient.mk I)) c' hfin'
  refine ⟨Ideal.Quotient.mk I x, fun i => ?_⟩
  have hxi := hx i
  rw [Ideal.mem_comap, map_sub, hc' i] at hxi
  exact hxi

end DartLean
