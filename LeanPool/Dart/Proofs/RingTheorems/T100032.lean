/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P105.Def
public import LeanPool.Dart.Proofs.ChainConditions.GoldieDimension

/-! # Database of Ring Theory logic entry 100032 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- **`udim = 1` characterises uniform modules, unconditionally.**

`udim_eq_one_iff` of `DartLean/Slop/ChainConditions/GoldieDimension.lean` carries a
`HasFiniteUniformDimension R M` hypothesis, which it needs only for the `→` direction. That
hypothesis is in fact free: if `M` does *not* have finite uniform dimension then `M` contains
independent families of nonzero submodules of every finite length
(`hasIndepChain_top_of_iSupIndep`), so `udim R M = ⊤`, not `1` (`udim_eq_top_iff`); and
conversely a uniform module visibly *has* finite uniform dimension. This is what lets `T100032`
below be stated with no side condition. -/
theorem udim_eq_one_iff' {M : Type*} [AddCommGroup M] [Module R M] :
    udim R M = 1 ↔ IsUniformSubmodule (⊤ : Submodule R M) := by
  constructor
  · intro h1
    by_cases hfin : HasFiniteUniformDimension R M
    · exact (udim_eq_one_iff hfin).mp h1
    · simp [udim_eq_top_iff.mpr hfin] at h1
  · intro hU
    refine (udim_eq_one_iff ?_).mpr hU
    exact hasFiniteUniformDimension_of_isUniformSum (n := 1)
      ⟨⊤, ⊥, hU, rfl, disjoint_bot_right, (sup_bot_eq _).symm⟩ isEssential_top

/-- `PROP_000105` ("uniform") is exactly *"`R` is a uniform left module over itself"* in the
lattice spelling of `DartLean/Slop/ChainConditions/GoldieDimension.lean`. `P105.left` is
`Nontrivial R ∧ ∀ I J : Ideal R, I ≠ ⊥ → J ≠ ⊥ → I ⊓ J ≠ ⊥` and `IsUniformSubmodule ⊤` is
`⊤ ≠ ⊥ ∧ ∀ K L ≤ ⊤, K ≠ ⊥ → L ≠ ⊥ → K ⊓ L ≠ ⊥`; since `Ideal R` *is* `Submodule R R` and every
submodule is `≤ ⊤`, the only thing to check is `Nontrivial R ↔ (⊤ : Submodule R R) ≠ ⊥`. -/
theorem p_105_iff_isUniformSubmodule_top :
    P105.left R ↔ IsUniformSubmodule (⊤ : Submodule R R) := by
  constructor
  · rintro ⟨hnt, h⟩
    refine ⟨fun hc => ?_, fun K L _ _ hK hL => h K L hK hL⟩
    have h1 : (1 : R) ∈ (⊥ : Submodule R R) := hc ▸ Submodule.mem_top
    exact one_ne_zero (Submodule.mem_bot _ |>.mp h1)
  · rintro ⟨htop, h⟩
    refine ⟨?_, fun I J hI hJ => h I J le_top le_top hI hJ⟩
    rcases subsingleton_or_nontrivial R with _ | hn
    · exact absurd (Submodule.eq_bot_iff _ |>.mpr fun x _ => Subsingleton.elim x 0) htop
    · exact hn

/-- *"ring is uniform on the left `<==>` has uniform dimension `1` on the left."*



**Why it is worth adding.** 94 rings are recorded uniform on the left and only 10 have any
`DIM_000006` row at all. All 10 rings with left uniform dimension `1` are recorded uniform, and
all four rings carrying a non-`1` value (`$n$`, `$\Omega(n)$`, `4`) are recorded **not** uniform,
so the rule is consistent with the table.

**Citation.** Lam, *Lectures on Modules and Rings* (GTM 189), Definition (6.2) and the remark
immediately following it, p. 209: *"It is easy to check from the definition that `u.dim M = 0` iff
`M = 0`, and `u.dim M = 1` iff `M` is a uniform module."* (DaRT's own `PUB_000001`.) This is cited
rather than skipped even though DaRT calls it definitional on both sides: DaRT's `DIM_000006` is
*"the maximum finite number of uniform right ideals whose direct sum is an essential right ideal"*,
so `= 1` says only that `R` has an **essential uniform** left ideal, and getting from there to
"every nonzero left ideal is essential" (DaRT's wording of `PROP_000105`) is the small lemma
`IsUniformSubmodule.of_isEssentialIn`, not an unfolding.

**Sides.** `PROP_000105` and `DIM_000006` are both `symmetric: false`, so the row is
`symmetric: false` and sided `2`/`2`; the engine supplies the right-handed rule, which is this
statement for `Rᵐᵒᵖ`. Per the project's left-handed convention `P105.left R` is stated with
Mathlib's `Ideal R = Submodule R R`, the *left*-ideal lattice.

**Strengthening.** Two, both flagged rather than silent:

* DaRT's proposal is already `variety: 1`, and the equivalence really does hold in both
  directions with no extra hypothesis — in particular **no `HasFiniteUniformDimension R R` side
  condition**, which the obvious route through `udim_eq_one_iff` would have forced. See
  `udim_eq_one_iff'` above: without finite uniform dimension `udim = ⊤`, so the value `1` already
  rules the infinite case out by itself.
* `Nontrivial R` is *not* an extra hypothesis but part of `P105`, and it is genuinely needed on
  both sides: the zero ring satisfies DaRT's pairwise condition vacuously and has `udim = 0`. -/
@[dart_ring_theorem]
theorem T100032 : P105.left R ↔ udim R R = 1 :=
  p_105_iff_isUniformSubmodule_top.trans udim_eq_one_iff'.symm

end DartLean
