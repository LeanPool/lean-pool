/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P98.Def
public import LeanPool.Dart.Proofs.RingProperties.P101.Def
public import LeanPool.Dart.Proofs.RingProperties.P178.Def

/-! # Database of Ring Theory logic entry 000581 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000581`: "ring is essential socle on the left AND ring is simple socle on the left
===> ring is subdirectly irreducible".

`P101` (essential socle) and `P98` (simple socle) are plain `RingProperty`s, formalized for the
left socle per this repo's convention, so both hypotheses are `.left`. `P178` (subdirectly
irreducible) is symmetric, so the mirror-image rule (both hypotheses on the other side) follows
from this one by instantiating at `Rᵐᵒᵖ` — no separate statement is needed.

Proof: the two hypotheses say `Soc(R) ⊓ K ≠ 0` for every nonzero left ideal `K`, and that
`Soc(R)` is simple as a left module. Simplicity forces the submodule `Soc(R) ⊓ K` of `Soc(R)` to
be `0` or all of `Soc(R)`; essentiality rules out `0`, so **`Soc(R)` is contained in every nonzero
left ideal**. In particular `Soc(R) ⊆ J` for every nonzero two-sided ideal `J` (a two-sided ideal
is in particular a nonzero left ideal), hence the two-sided ideal `span(Soc R) ≤ J`. It is nonzero
because `Soc(R)` is (simplicity gives `Nontrivial`), so it is the monolith witnessing `P178`.

(Taking the two-sided *span* of the socle sidesteps having to prove that the left socle is itself
a two-sided ideal — true, but not currently in this repo's `Socle.lean`; the span is squeezed
between `Soc(R)` and every nonzero two-sided ideal anyway.)

The zero ring is excluded automatically, since `IsSimpleModule R (socle R)` fails there. -/
@[dart_ring_theorem]
theorem T581 : P101.left R ∧ P98.left R → P178 R := by
  dsimp [P101, P98, P178]
  rintro ⟨hess, hsimple⟩
  have hsocne : Ring.socle R ≠ ⊥ :=
    Submodule.nontrivial_iff_ne_bot.mp (IsSimpleModule.nontrivial R (Ring.socle R))
  -- The socle is contained in every nonzero left ideal.
  have key : ∀ K : Ideal R, K ≠ ⊥ → Ring.socle R ≤ K := by
    intro K hK
    rcases hsimple.eq_bot_or_eq_top (Submodule.comap (Ring.socle R).subtype K) with h | h
    · exact absurd (by rw [← Submodule.map_comap_subtype, h, Submodule.map_bot]) (hess K hK)
    · have : Ring.socle R ⊓ K = Ring.socle R := by
        rw [← Submodule.map_comap_subtype, h, Submodule.map_subtype_top]
      exact inf_eq_left.mp this
  have hinj : Function.Injective (TwoSidedIdeal.asIdeal (R := R)) := fun a b h =>
    TwoSidedIdeal.orderIsoIsTwoSided.injective (Subtype.ext h)
  refine ⟨TwoSidedIdeal.span (Ring.socle R : Set R), ?_, ?_⟩
  · intro hc
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsocne
    have hmem : x ∈ TwoSidedIdeal.span (Ring.socle R : Set R) := TwoSidedIdeal.subset_span hx
    rw [hc, TwoSidedIdeal.mem_bot] at hmem
    exact hx0 hmem
  · intro J hJ
    rw [TwoSidedIdeal.span_le]
    have hKne : J.asIdeal ≠ ⊥ := fun hc =>
      hJ (hinj (by rw [hc, TwoSidedIdeal.bot_asIdeal]))
    exact key J.asIdeal hKne

end DartLean
