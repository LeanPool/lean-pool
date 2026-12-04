/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P63.Def
public import LeanPool.Dart.Proofs.Annihilators.Annihilator
public import LeanPool.Dart.Proofs.RingProperties.P90.Def

/-! # Database of Ring Theory logic entry 000006 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- The same-sided Artinian ⟹ DCC-annihilator rule, read on this repo's default left side:
every descending `ℕ`-chain of *left* annihilators `f n = {a | ∀ x ∈ X n, a * x = 0}` stabilizes,
given the DCC on left ideals.

Left annihilators are themselves *left ideals* (`leftAnnihilator : Set R → Ideal R`), so such a
chain is a descending chain of left ideals and `IsArtinian R R` — which is exactly the hypothesis
— finishes it directly.  `T6` below is this statement instantiated at `Rᵐᵒᵖ`. -/
theorem T6_left : P63.left R → P90.left R := by
  dsimp [P63, P90]
  intro hart f hann hmono
  have : IsArtinian R R := hart
  choose X hX using hann
  -- Each `f n` *is* the left ideal `leftAnnihilator (X n)`, on the nose.
  have hmem : ∀ (n : ℕ) (r : R), r ∈ leftAnnihilator (X n) ↔ r ∈ f n := by
    intro n r; rw [hX n]; exact Iff.rfl
  have hf : Antitone f := antitone_nat_of_succ_le hmono
  let L : ℕ →o (Submodule R R)ᵒᵈ :=
    ⟨fun n => OrderDual.toDual (leftAnnihilator (X n)), fun m n hmn r hr =>
      (hmem m r).mpr (hf hmn ((hmem n r).mp hr))⟩
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes L
  have hL : leftAnnihilator (X n) = leftAnnihilator (X (n + 1)) := hn (n + 1) (Nat.le_succ n)
  refine ⟨n, fun a ha => (hmem (n + 1) a).mp ?_⟩
  rw [← hL]
  exact (hmem n a).mpr ha

/-- DART `LOG_000006`: "ring is Artinian on the right ===> ring is DCC annihilator on the right".

Raw DART: `hyps = ring_deduced("has",3,63)`, `concs = ring_deduced("has",3,90)` — side code `3` =
"on the right" on *both* sides.  Both properties follow this repo's left-handed
convention, so DART's sides transcribe directly as `P63.right R` and `P90.right R`, and the
statement below is DART's rule verbatim.  Since the rule is same-sided, it is `T6_left`
instantiated at `Rᵐᵒᵖ` (`P.right S` is by definition `P.left Sᵐᵒᵖ`).

Both this rule and its mixed-sided companion `T7`
(`LOG_000007`, right Artinian ⟹ ACC annihilator on the left) are shallow — neither needs
**Hopkins–Levitzki**.  Here the annihilators sit on the same side as the ideal lattice supplying
the chain condition, so the argument is immediate; in `T7` the antitone map `X ↦ r.ann X` does the
side swap.  (The *same*-sided ACC variant `P63.left R → P89.left R` is the one that would need
Hopkins–Levitzki, and DART does not state it.) -/
@[dart_ring_theorem]
theorem T6 : P63.right R → P90.right R := T6_left (R := Rᵐᵒᵖ)

end DartLean
