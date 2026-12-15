/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P63.Def
public import LeanPool.Dart.Proofs.Annihilators.Annihilator
public import LeanPool.Dart.Proofs.RingProperties.P89.Def

/-! # Database of Ring Theory logic entry 000007 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000007`: "ring is Artinian on the right ===> ring is ACC annihilator on the left".

Raw DART: `hyps = ring_deduced("has",3,63)`, `concs = ring_deduced("has",2,89)` — side code `3` =
"on the right" for `PROP_000063`, side code `2` = "on the left" for `PROP_000089`. This is a
genuinely *mixed-sided* rule, so it is transcribed literally rather than normalized to one side:
both properties follow this repo's left-handed convention, so DART's sides are `P63.right R` and
`P89.left R` respectively.

Concretely `P89.left R` says: every ascending `ℕ`-chain of *left* annihilators
`f n = {a | ∀ x ∈ X n, a * x = 0}` stabilizes. The mixed sides are exactly what makes the proof
shallow: `X ↦ r.ann X` is antitone and carries left annihilators of `R` to left ideals of `Rᵐᵒᵖ`
(`leftAnnihilator (unop ⁻¹' f n)`), so an *ascending* chain of left annihilators becomes a
*descending* chain of right ideals, which the DCC on right ideals — i.e. `IsArtinian Rᵐᵒᵖ Rᵐᵒᵖ`,
which is precisely the hypothesis — forces to stabilize. The Galois connection
`f n ⊆ l.ann (r.ann (f n))` then converts the stabilized step back.

The *same-sided* variant `P63.left R → P89.left R` is
also true, but it is a strictly deeper fact — with both sides left there is no antitone step
available, so one has to produce the ACC on left ideals from Artinian-ness by
**Hopkins–Levitzki**. DART states the shallow, mixed-sided form, which is what is proved here.
The companion `T6` (`LOG_000006`) is same-sided and needs no Hopkins–Levitzki either. -/
@[dart_ring_theorem]
theorem T7 : P63.right R → P89.left R := by
  dsimp [P63, P89, RingProperty.left, RingProperty.right]
  intro hart f hann hmono
  have : IsArtinian Rᵐᵒᵖ Rᵐᵒᵖ := hart
  choose X hX using hann
  have hmemf : ∀ (n : ℕ) (a : R), a ∈ f n ↔ ∀ x ∈ X n, a * x = 0 := by
    intro n a; rw [hX n]; exact Iff.rfl
  -- `A n` is the right annihilator of `f n`, bundled as a left ideal of `Rᵐᵒᵖ`.
  set A : ℕ → Ideal Rᵐᵒᵖ := fun n => leftAnnihilator (MulOpposite.unop ⁻¹' f n) with hA
  have hmemA : ∀ (n : ℕ) (a : Rᵐᵒᵖ), a ∈ A n ↔ ∀ y ∈ f n, y * a.unop = 0 := by
    intro n a
    constructor
    · intro h y hy
      have := h (MulOpposite.op y) (by simpa using hy)
      simpa using congrArg MulOpposite.unop this
    · intro h x hx
      apply MulOpposite.unop_injective
      simpa using h x.unop (by simpa using hx)
  have hf : Monotone f := monotone_nat_of_le_succ hmono
  -- Ascending chain of left annihilators ↦ descending chain of right ideals.
  let L : ℕ →o (Ideal Rᵐᵒᵖ)ᵒᵈ :=
    ⟨fun n => OrderDual.toDual (A n), fun m n hmn =>
      leftAnnihilator_antitone (Set.preimage_mono (hf hmn))⟩
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes L
  have hAeq : A n = A (n + 1) := hn (n + 1) (Nat.le_succ n)
  refine ⟨n, fun a ha => (hmemf n a).mpr fun x hx => ?_⟩
  -- `x` right-annihilates `f n`, hence also `f (n + 1)` — and `a ∈ f (n + 1)`.
  have hopx : MulOpposite.op x ∈ A n :=
    (hmemA n _).mpr fun y hy => (hmemf n y).mp hy x hx
  rw [hAeq] at hopx
  exact (hmemA (n + 1) _).mp hopx a ha

end DartLean
