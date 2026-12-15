/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P78.Def
public import LeanPool.Dart.Proofs.RingProperties.P91.Def
public import LeanPool.Dart.Proofs.QuasiFrobenius.PFRing
public import LeanPool.Dart.Proofs.Injectivity.IkedaNakayama
public import LeanPool.Dart.Proofs.RingTheorems.T121

/-! # Database of Ring Theory logic entry 000085 -/

@[expose] public section

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- **A left self-injective, left Kasch ring is a left dual ring**: `l(r(L)) = L` for every left
ideal `L`.

This is the unconditional core of `P91_left_of_isNoetherianRing_op_of_injective`
(`DartLean/Slop/Injectivity/FaithMixed.lean`), whose Noetherian hypothesis is used *only* to
    produce the Kasch
condition: with left Kasch in hand, `P19.mem_of_forall_mul_eq_zero` is the classical
"`_R R` is a cogenerator" argument, and the maximal left ideal avoiding a given element is
produced by Zorn's lemma rather than by a chain condition. -/
theorem p91_left_of_injective_of_kasch (inj : Module.Injective R R)
    (hk : P81.left R) : P91.left R := by
  intro L
  ext b
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  exact ⟨fun hb => P19.mem_of_forall_mul_eq_zero inj
      (fun _ hm => IkedaNakayama.exists_ne_zero_forall_mul_eq_zero_of_p81_left hk hm.ne_top) hb,
    fun hb y hy => hy b hb⟩

/-- DART `LOG_000085`: *"ring is pseudo-Frobenius on the right `<==>` ring is dual on the right
**and** ring is self-injective on the right."*

All three properties (`PROP_000078` pseudo-Frobenius, `PROP_000091` dual ring, `PROP_000080`
self-injective) are recorded `symmetric: false` by DART and carry side code `3` ("on the right"),
so each occurrence is spelled `.left` per this repo's left-handed convention: the rule is
stated uniformly on one side, so mirroring every occurrence at once is exactly DART's statement
read in a mirror.

Unfolded, the claim is

* `P78.left R` = `Module.Injective R R ∧ P103.left R` (left self-injective and left finitely
  cogenerated — this repo *defines* pseudo-Frobenius that way, following DART's own definition);
* `P91.left R` = `∀ B : Ideal R, l.ann (r.ann B) = B` (left dual ring);

so the mathematical content is: **for a left self-injective ring, finitely cogenerated `↔`
dual**.  Both directions factor through the *Kasch* condition, using `T84`'s equivalence
`p78_left_iff_injective_and_kasch` ("left PF `↔` left self-injective + left Kasch", Lam, *LMR*,
(19.25)):

* `⟹`: a left PF ring is left Kasch (`kasch_of_p78`), and left self-injective + left Kasch is
  left dual (`p91_left_of_injective_of_kasch`, the cogenerator argument of Lam (19.25) /
  Nicholson–Yousif Proposition 1.44).
* `←`: a left dual ring is left Kasch (`T121` = DART `LOG_000121`, mirrored: `l(r(m)) = m ≠ ⊤`
  forces `r(m) ≠ 0`, and any `0 ≠ a ∈ r(m)` realizes `R ⧸ m ≅ Ra` as a minimal left ideal), and
  left self-injective + left Kasch gives back left PF.

Note the *converse
without* the self-injectivity conjunct is a genuinely harder question ("is a right dual ring right
PF?") — DART does not assert that. -/
@[dart_ring_theorem]
theorem T85 : P78.left R ↔ P91.left R ∧ P80.left R := by
  constructor
  · intro h
    exact ⟨p91_left_of_injective_of_kasch h.1 (kasch_of_p78 h), h.1⟩
  · rintro ⟨hdual, hsi⟩
    exact p78_left_iff_injective_and_kasch.mpr ⟨hsi, T121 hdual⟩

end DartLean
