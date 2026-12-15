/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P63.Def
public import LeanPool.Dart.Proofs.RingProperties.P19.Def
public import LeanPool.Dart.Proofs.RingProperties.P19.Basic

/-! ### `T80` — the classical quasi-Frobenius characterization

DART `LOG_000080`: *"ring is quasi-Frobenius `<==>` ring is Artinian on the left and right
**and** ring is dual on the left and right."*

**This rule is correct as DART states it**, and it is essentially Nicholson–Yousif,
*Quasi-Frobenius Rings*, Cambridge Tracts in Mathematics 158 (2003), **Theorem 1.50**, p. 27:

> The following are equivalent for a ring `R`:
> (1) `R` is quasi-Frobenius;
> (2) `R` is left or right artinian, and `R` is left or right self-injective;
> (3) `R` is left or right noetherian, and `R` is left or right self-injective;
> (4) `R` has ACC on left or right annihilators, and `R` is left or right self-injective;
> (5) `R` is right and left noetherian, `rl(T) = T` for all right ideals `T`, and `lr(L) = L`
>     for all left ideals `L`.
> In this case `f : L ↦ r(L)` and `g : T ↦ l(T)` are mutually inverse lattice
> anti-isomorphisms between the left and right ideal lattices.

DART's "Artinian on the left and right" versus N&Y's "noetherian on the left and right" in (5)
is immaterial: Hopkins–Levitzki upgrades two-sided Artinian to two-sided Noetherian, and
conversely a QF ring is two-sided Artinian by (2).

### The two-sidedness of the *dual* hypothesis is load-bearing

Formalizing the rule left-handedly throughout, as
`P19 R ↔ P63.left R ∧ P91.left R`, would give a **false** statement; the counterexample is
explicit in the reference:

* Nicholson–Yousif, **Example 2.5** (the *Björk example*), p. 38. Let `F` be a field admitting an
  isomorphism `a ↦ ā` onto a **proper** subfield `FBar ⊊ F` — e.g. `F = 𝔽ₚ(x)` with `a ↦ aᵖ`,
  `FBar = Fᵖ`, `dim_FBar F = p`. Let `R = F ⊕ F t` be the `F`-algebra with `t² = 0` and `t a = ā t`.
  Then `R` is local, `J = Rt = Ft` is the **only** proper left ideal, `J² = 0`, `R` is right
  mininjective but **not left mininjective**, and `R` is left Artinian; `R` is right Artinian iff
  `dim_FBar F < ∞`, which holds for `F = 𝔽ₚ(x)`.
* Nicholson–Yousif, **Example 6.41(1)–(2)**, p. 153: for that ring, *"`R` is a left IN ring in
  which `lr(L) = L` for all left ideals `L`"*, and *"if the dimension of `F` over `FBar` is finite
  and greater than 1, then `R` is a right and left artinian, left IN ring that is not a right IN
  ring"*. N&Y summarize: *"Example 6.41 exhibits a left and right artinian, left IN ring that is
  not quasi-Frobenius"*, and note explicitly that *"the two-sided dual condition is essential"*.

So this ring satisfies `P63.left`, `P63.right` **and** `P91.left`, yet fails `P19` (it is not
left mininjective, hence not left self-injective; cf. the remark after N&Y Theorem 2.30, p. 50:
it is *"two-sided artinian and right mininjective, but not left mininjective (and hence not
quasi-Frobenius)"*). Adding `P63.right` does **not** repair the left-handed reading — only the
right-hand dual condition `P91.right` does. This is a concrete instance of the known caveat that
this project's left-handed convention does not transport when a DART two-sided property sits in
*hypothesis* position of an `<==>`. The statement below is therefore the two-sided one.

`lr(L) = L` for all left ideals is `P91.left` and `rl(T) = T` for all right ideals is
`P91.right`; `P63` is Artinian and `P19` (quasi-Frobenius) is a `SymmetricRingProperty`, spelled
`P19 R`, unfolding to `IsNoetherianRing R ∧ Module.Injective R R`.
-/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]



/-! The two forward-direction lemmas that used to live here — `isArtinianRing_of_P19` (Faith +
Hopkins–Levitzki) and `P91_left_of_P19` (`l(r(L)) = L` from the left Kasch condition) — are now
in `DartLean/Slop/RingProperties/P19/Def.lean`, where they are shared with `T79`
(`LOG_000079`), which needs exactly the same two facts. The backward direction is
`P19_of_isNoetherianRing_of_dual` from the same file, i.e. Lam (15.1) (3) ⟹ (1). -/

/-- DART `LOG_000080`, stated faithfully with both one-sided properties on both sides:
`R` is quasi-Frobenius iff `R` is Artinian on the left and right and dual on the left and right.
See the section docstring above for the citation (Nicholson–Yousif Theorem 1.50) and for the
counterexample showing that the left-handed reading of the `←` direction is *false*.

The `→` direction is fully derived here from the QF development in
`DartLean.Slop.RingProperties.P19.Def` (Faith's theorem plus the left Kasch route), applied to
`R` and — via `P19.symmetric` — to `Rᵐᵒᵖ`.

The `←` direction is N&Y Theorem 1.50, (5) ⟹ (1), equivalently Lam (15.1) (3) ⟹ (1): the two
double-annihilator conditions turn Baer's criterion for `_R R` into a finite induction over a
generating family of a left ideal (`P19.injective_of_dual`). Only *one* of the two Artinian
hypotheses is used, through Hopkins–Levitzki; DART's `LOG_000079` states the sharper, one-sided
form of the same fact. -/
@[dart_ring_theorem]
theorem T80 : P19 R ↔ (P63.left R ∧ P63.right R) ∧ (P91.left R ∧ P91.right R) := by
  constructor
  · intro h
    have hop : P19 Rᵐᵒᵖ := P19.symmetric h
    exact ⟨⟨isArtinianRing_of_P19 h, isArtinianRing_of_P19 hop⟩,
      ⟨P91_left_of_P19 h, P91_left_of_P19 hop⟩⟩
  · rintro ⟨⟨hartL, hartR⟩, ⟨hdualL, hdualR⟩⟩
    -- N&Y Theorem 1.50, (5) ⟹ (1): two-sided Noetherian (Hopkins–Levitzki from `hartL`) plus
    -- both double-annihilator conditions force left self-injectivity.
    have hnoeth : IsNoetherianRing R := have : IsArtinianRing R := hartL; inferInstance
    exact P19_of_isNoetherianRing_of_dual hnoeth hdualL hdualR

end DartLean
