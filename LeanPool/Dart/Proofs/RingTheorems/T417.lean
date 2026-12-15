/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P63.Def
public import LeanPool.Dart.Proofs.Injectivity.PInjectiveArtinian
public import LeanPool.Dart.Proofs.RingProperties.P89.Def
public import LeanPool.Dart.Proofs.RingProperties.P95.Def

/-! # Database of Ring Theory logic entry 000417 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- **The left-handed core of `T417`** — left P-injective + ACC on left annihilators ⟹ right
artinian.  This is Rutter's theorem read at `Rᵐᵒᵖ`; `T417` below is its literal transcription of
DART's side codes and follows from it by `RingProperty.left_iff_right_op`.

Stating the core on this side is not cosmetic: both hypotheses then land on the *left*, which is
the side all of this repo's annihilator, singular-ideal and P-injectivity API is developed on
(`P95_iff`, `isNilpotent_of_wellFoundedGT_leftAnnihilator`, `singularIdeal`, …).

Following Nicholson–Yousif, *Quasi-Frobenius Rings*, Proposition 5.15, p. 100, the proof runs:

* `J(R) = Z(_R R)` (Theorem 5.14, `singularIdeal_eq_jacobson_of_pInjective`) and hence, with the
  Mewborn–Winton lemma (3.29), `J(R)` is **nilpotent**;
* the ACC on left annihilators plus `r(l a) = aR` gives the **DCC on principal right ideals**
  (`isDCCPrincipalRight_of_pInjective`);
* Bass's Theorem P upgrades that to `R ⧸ J(R)` **semisimple**
  (`IsDCCPrincipalRight.isSemisimpleRing_quotient_jacobson`), so `R` is **semiprimary**;
* finally `isArtinianRing_op_of_pInjective` (`DartLean/Slop/Injectivity/PInjectiveArtinian.lean`)
    concludes.

That last step departs from the book.  N&Y reach the conclusion through Theorem 3.35, which rests
on Lemma 3.30 and Theorem 3.24(3) ← Corollary 3.13 ← Theorem 3.12 — the minfull/Kasch/Nakayama
machinery of Chapter 3, whose entire purpose is to produce `Sr = Sl` and its finite
dimensionality.  None of that is needed:

* the socle is handled by N&Y **Theorem 2.29** (1) ⟹ (3) *mirrored and proved elementwise* — in a
  left P-injective ring the right annihilator of any **maximal left ideal** `T` is zero or simple,
  because a nonzero `b ∈ r(T)` has `l(b) = T` by maximality and so `r(T) = r(l(b)) = bR`.  Running
  this at `T = topKernel R eᵢ` over a complete orthogonal family of idempotents makes `r(J)` an
  Artinian right module, with no appeal to `Sr = Sl` and no Kasch condition;
* Lemma 3.30's induction on the nilpotency index is replaced by the annihilator filtration
  `Aᵢ = r(Jⁱ)` of `R` itself: the ACC supplies a *finite* `F ⊆ Jⁱ` with `r(F) = r(Jⁱ)`, and then
  `y ↦ (b·y)_{b ∈ F}` embeds `A_{i+1}/Aᵢ` into a finite power of `r(J)`.

**P-injectivity is used twice** — once for the DCC on principal right ideals and once for the
socle — and the second use cannot be dropped: `R = [[F, V], [0, F]]` with `dim_F V = ∞` is
semiprimary, has the DCC on principal right ideals and the ACC on left annihilators, and is *not*
right artinian.  (Its left annihilators are `0`, the lines `{(a, -aud⁻¹, 0)}`, `(0, V, F)` and `R`,
a lattice of height 3; but `(0, W, 0)` is a right ideal for every subspace `W ≤ V`.  It fails left
P-injectivity at `a = (0, v, 0)`, where `r(l(a)) = (F, V, 0) ⊋ aR = (0, vF, 0)`.) -/
theorem T417_core (hacc : P89.left R) (hpi : P95.left R) : P63.right R :=
  isArtinianRing_op_of_pInjective hacc hpi

/-- DART `LOG_000417`: *"ring is ACC annihilator on the right AND ring is principally injective
on the right `===>` ring is Artinian on the left."*

**Sidedness.** `LOG_000417` carries side code `3` ("on the right") on both hypotheses `P89`,
`P95` and side code `2` ("on the left") on the conclusion `P63`; all three are plain
`RingProperty`s, so this is a genuinely **mixed-sided** rule and the two sides must not be
collapsed onto one another.

Translating those codes into this repo's spelling **is** the identity on `.left`/`.right`:
`.right` is *defined* as `toPred Rᵐᵒᵖ`, so DART's side `3` ("on the right") is this repo's
`.right` and DART's side `2` ("on the left") is this repo's `.left` — check directly by
unfolding, e.g. `P63.left R = IsArtinianRing R` is DCC on **left** ideals (standard "left
Artinian", matching `PROP_000063`'s own text "Right Artinian … DCC on right … ideals (resp.
left)"), so `P63.right R = IsArtinianRing Rᵐᵒᵖ` is DCC on left ideals of `Rᵐᵒᵖ`, i.e. DCC on
**right** ideals of `R` — standard "right Artinian". Likewise `P89.right R` unfolds to ACC on
right annihilators and `P95.right R` to right P-injectivity: DART's own canonical (right-handed)
readings of those properties, not their mirrors. This gives

  `P89.right R ∧ P95.right R → P63.left R`,

which is exactly `T417_mirror` below (renamed from this file's former `T417_op`) and is Rutter's
sentence verbatim, matching DART's readable string word for word.

Note that `.right := toPred Rᵐᵒᵖ` mechanically, regardless of which reading happens to be
`toPred`, so `P63.right R` unfolds to right Artinian (not left Artinian), and DART's explicit side
code "on the right" lands on `.right`.

**Source.** DART's citation `CITE_000294` is E. A. Rutter, Jr., *Rings with the principal
extension property*, Comm. Algebra **3** (1975), 203–212, "Theorem p. 205" — **not**
Nicholson–Yousif.  The theorem is reproduced as
Nicholson–Yousif, *Quasi-Frobenius Rings*, Cambridge Tracts in Mathematics 158 (CUP 2003),
**Proposition 5.15, p. 100** ("Every right P-injective ring with ACC on right annihilators is
left artinian"); the Notes to Chapter 5 record "5.15 is due to Rutter [199]".  ("Right
P-injective" and "the right principal extension property" are the same condition — N&Y flag the
synonymy in a footnote on p. 96.)

**The conclusion is tight — DART is not understating it.**  It has been claimed that these
hypotheses force quasi-Frobenius, hence *two-sided* artinian.  That is false.  Björk's example
(N&Y, Example 2.5, p. 38; the same ring is Example 4, p. 984 of Nicholson–Yousif, *On perfect
simple-injective rings*, Proc. AMS **125** (1997)) is right P-injective — its only proper left
ideal is `J = Ft`, so `rl(a) = aR` holds trivially — and its only right annihilators are `0`, `J`
and `R`, so it satisfies ACC on right annihilators.  It is left artinian and, by Example 2.5(5),
right artinian **iff** `FBarF` is finite dimensional.  Taking `F = 𝔽ₚ(x₁, x₂, …)` with `w ↦ wᵖ`
gives `dim(FBarF) = ∞`, hence a ring satisfying both hypotheses that is left artinian but *not*
right artinian and *not* quasi-Frobenius.

**Status.** Proved via `T417_core`. -/
@[dart_ring_theorem]
theorem T417 : P89.right R ∧ P95.right R → P63.left R := fun ⟨hacc, hpi⟩ =>
  (RingProperty.left_iff_right_op R).mpr (T417_core (R := Rᵐᵒᵖ) hacc hpi)

/-- `T417` read at `Rᵐᵒᵖ`: the same theorem with every side flipped. This is `T417_core` with no
`Rᵐᵒᵖ` transport, kept because it's the direct statement of the left-handed core lemma. -/
theorem T417_mirror : P89.left R ∧ P95.left R → P63.right R := fun ⟨hacc, hpi⟩ =>
  T417_core hacc hpi

end DartLean
