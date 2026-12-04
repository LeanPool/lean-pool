/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P9.Def
public import LeanPool.Dart.Proofs.RingProperties.P74.Def
public import LeanPool.Dart.Proofs.RingProperties.P100.Def
public import LeanPool.Dart.Proofs.Socle.Brauer

/-! # Database of Ring Theory logic entry 000249 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000249`: *"ring is nonzero socle on the right AND ring is prime ===> ring is
primitive on the left and right"*.

Per this repo's left-handed convention both `P100` ("nonzero socle") and `P74` ("primitive")
are formalized on the **left**, so the statement proved here is the mirror of DART's:
nonzero *left* socle plus prime implies *left* primitive.  The right-handed mirror
(`T249_right`, below) is the literal same-handed half of DART's rule and follows by
instantiating at `Rᵐᵒᵖ`.

Proof.  `P100.left R` says the socle `sSup {p : Submodule R R | IsSimpleModule R p}` is
nonzero, which by `sSup_eq_bot` yields a *minimal left ideal* `p` — a submodule of `R` with
`IsSimpleModule R p` — that is itself nonzero (so it contains some `b ≠ 0`).  Take `p` as the
witness module for primitivity: it is simple by hypothesis, and it is faithful because of
primeness.  Indeed, faithfulness reduces to showing `a • x = 0` for all `x ∈ p` forces
`a = 0`; since `p` is a left ideal, `r * b ∈ p` for every `r`, so `a * r * b = 0` for every
`r`, and `P9` (elementwise primeness) plus `b ≠ 0` gives `a = 0`.  This is the usual
"primeness kills the annihilator of a minimal one-sided ideal" argument.

Note that `p ≠ ⊥` is not needed as a separate hypothesis beyond what simplicity gives:
`IsSimpleModule R p` already forces `p` to contain a nonzero element (`⊥ ≠ ⊤` in
`Submodule R p`), but the `sSup ≠ ⊥` route supplies it directly.
-/
private theorem T249_left : P100.left R ∧ P9 R → P74.left R := by
  dsimp [P100, P9, P74, RingProperty.left]
  rintro ⟨hsoc, hprime⟩
  -- A nonzero socle means some simple left ideal `p` is nonzero.
  obtain ⟨p, hp, hpne⟩ : ∃ p : Submodule R R, IsSimpleModule R p ∧ p ≠ ⊥ := by
    by_contra hc
    push Not at hc
    exact hsoc (by rw [Ring.socle_def]; exact sSup_eq_bot.mpr fun p hp => hc p hp)
  obtain ⟨b, hbp, hb⟩ : ∃ b ∈ p, b ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hpne (le_bot_iff.mp fun x hx => hc x hx)
  refine ⟨p, inferInstance, inferInstance, hp, ⟨?_⟩⟩
  -- Faithfulness: `r₁ • x = r₂ • x` for all `x ∈ p` forces `r₁ = r₂`.
  intro r₁ r₂ hr
  have key : ∀ r : R, (r₁ - r₂) * r * b = 0 := by
    intro r
    have hmem : r * b ∈ p := p.smul_mem r hbp
    have := hr ⟨r * b, hmem⟩
    have : r₁ * (r * b) = r₂ * (r * b) := congrArg Subtype.val this
    rw [sub_mul, sub_mul, mul_assoc, mul_assoc, this, sub_self]
  rcases hprime _ _ key with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h hb

/-- The right-handed half of DART's `LOG_000249` — literally DART's own reading of the
hypothesis ("nonzero socle on the right") — obtained by instantiating `T249_left` at `Rᵐᵒᵖ`:
`P100.right R` and `P74.right R` unfold to `P100.left Rᵐᵒᵖ` and `P74.left Rᵐᵒᵖ`, and `P9` is
symmetric.

The remaining, *cross-handed* halves of DART's "primitive on the left and right" conclusion
are `T249_cross` below. -/
theorem T249_right : P100.right R ∧ P9 R → P74.right R := fun ⟨hsoc, hprime⟩ =>
  T249_left ⟨hsoc, P9.symmetric hprime⟩

/-- The *cross-handed* half of DART `LOG_000249`'s conclusion: a prime ring with nonzero
socle on **one** side is primitive on the **other** side too.  Stated in this repo's
left-handed reading of the hypothesis (nonzero left socle ⟹ right primitive); DART's literal
direction — nonzero right socle ⟹ left primitive — is this statement instantiated at `Rᵐᵒᵖ`.

This is the deeper half, and it is the classical argument: a prime ring is semiprime, so a
minimal left ideal is `R ∙ e` for an idempotent `e ≠ 0` (Brauer's lemma,
`exists_isIdempotentElem_of_isAtom`); the corner ring `e R e` is then a division ring
(`exists_corner_inverse`), which makes `e R` a minimal *right* ideal
(`isAtom_span_singleton_op`, i.e. `isAtom_span_singleton_of_corner` instantiated at `Rᵐᵒᵖ`); and
`e R` is faithful as a right module because `e R t = 0` with `e ≠ 0` forces `t = 0` by primeness.
So `e R` is a faithful simple right module and `R` is right primitive. -/
theorem T249_cross : P100.left R ∧ P9 R → P74.right R := by
  dsimp [P100, P9, P74, RingProperty.left, RingProperty.right]
  rintro ⟨hsoc, hprime⟩
  -- A minimal left ideal, which Brauer's lemma writes as `R ∙ e`.
  obtain ⟨p, hp, hpne⟩ : ∃ p : Submodule R R, IsSimpleModule R p ∧ p ≠ ⊥ := by
    by_contra hc
    push Not at hc
    exact hsoc (by rw [Ring.socle_def]; exact sSup_eq_bot.mpr fun p hp => hc p hp)
  have hatom : IsAtom p := isSimpleModule_iff_isAtom.mp hp
  have hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0 := fun a h => (hprime a a h).elim id id
  obtain ⟨e, he, he0, hpe⟩ := exists_isIdempotentElem_of_isAtom hsemi hatom
  have hIe : IsAtom (Ideal.span ({e} : Set R)) := hpe ▸ hatom
  -- `e * R`, i.e. `Rᵐᵒᵖ ∙ op e`, is a minimal right ideal.
  have hop : IsAtom (Ideal.span ({MulOpposite.op e} : Set Rᵐᵒᵖ)) :=
    isAtom_span_singleton_op hprime he hIe
  refine ⟨Ideal.span ({MulOpposite.op e} : Set Rᵐᵒᵖ), inferInstance, inferInstance,
    isSimpleModule_iff_isAtom.mpr hop, ⟨?_⟩⟩
  -- Faithfulness: `e * R * t = 0` and `e ≠ 0` force `t = 0`.
  intro r₁ r₂ hr
  have hkey : ∀ s : R, e * s * (r₁ - r₂).unop = 0 := by
    intro s
    have hmem : MulOpposite.op (e * s) ∈ Ideal.span ({MulOpposite.op e} : Set Rᵐᵒᵖ) :=
      mem_span_singleton_iff.mpr ⟨MulOpposite.op s, (MulOpposite.op_mul e s).symm⟩
    have h : r₁ * MulOpposite.op (e * s) = r₂ * MulOpposite.op (e * s) :=
      congrArg Subtype.val (hr ⟨MulOpposite.op (e * s), hmem⟩)
    have h'' : (r₁ - r₂) * MulOpposite.op (e * s) = 0 := by rw [sub_mul, h, sub_self]
    simpa using congrArg MulOpposite.unop h''
  rcases hprime e (r₁ - r₂).unop hkey with h | h
  · exact absurd h he0
  · exact sub_eq_zero.mp (MulOpposite.unop_injective (by simpa using h))

/-- DART `LOG_000249` in full: *nonzero socle (one side) and prime imply primitive on **both**
sides*.  `T249_left` gives the same-handed half and `T249_cross` the cross-handed one; the
mirrored form (DART's literal "nonzero socle on the right") is this statement instantiated at
`Rᵐᵒᵖ`, using that `P9` is symmetric. -/
@[dart_ring_theorem]
theorem T249 : P100.left R ∧ P9 R → P74.left R ∧ P74.right R :=
  fun h => ⟨T249_left h, T249_cross h⟩

end DartLean
