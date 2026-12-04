/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P85.Def
public import LeanPool.Dart.Proofs.Modules.Semihereditary
public import LeanPool.Dart.RingProperties.P71.Def

/-! # Database of Ring Theory logic entry 000263 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000263`: *"ring is finite uniform dimension on the left or right AND ring is
semihereditary on the right `===>` ring is semihereditary on the left."*

**Mixed sides — deliberately not normalized to the left.**  This repo's usual convention is to
state the `.left` reading of a uniformly one-sided rule.  That convention does **not** apply
here: the rule has a *right*-handed hypothesis (`P71` on the right) and a *left*-handed
conclusion (`P71` on the left).  Rewriting everything as `.left` would silently replace the rule
by its mirror image and, worse, turn it into the triviality `P71.left R → P71.left R`.  So the
sides are kept exactly as DART gives them: `P71.right R → P71.left R` under the finite-uniform-
dimension hypothesis.  (`P71.right R` unfolds to `P71.left Rᵐᵒᵖ`, i.e. every finitely generated
*right* ideal of `R` is projective.)  The mirrored statement is this same theorem applied to
`Rᵐᵒᵖ`.

The other hypothesis, `PROP_000085` (finite uniform dimension), carries DART side code `4`
("on the left or right"), a genuine **disjunction**, spelled `P85.left R ∨ P85.right R`
(cf. `T112`).

**Proof.**  This is **Small's theorem**, Lam, *Lectures on Modules and Rings* (7.64) — exactly the
source DART cites (`CITE_000065` = Lam, p. 268).  Lam's chain, formalized in
`DartLean/Slop/Modules/Semihereditary.lean` and `DartLean/Slop/Annihilators/Rickart.lean`:

* a (right) semihereditary ring makes every matrix ring `Mₙ(R)` (right) Rickart, Lam (7.63) —
  here proved without Morita theory, by identifying one-sided annihilators of a matrix with
  kernels of `v ↦ v ᵥ* A` on the free module `Rⁿ`;
* Small's Lam (7.55): a Rickart ring with no infinite orthogonal family of nonzero idempotents
  is Baer, hence Rickart on the *other* side;
* finite uniform dimension passes to matrix rings (Lam (6.62); here in the cheaper form
  "`Mₙ(R) ≅ R^{n²}` still has finite uniform dimension as a left `R`-module, and left ideals of
  `Mₙ(R)` are `R`-submodules"), so every `Mₙ(R)` is orthogonally finite.  This is where
  `PROP_000085` is used, and it is genuinely needed at every `n`: orthogonal finiteness by itself
  does **not** pass to matrix rings (Shepherdson's domain with `M₂(R)` not Dedekind-finite, Lam
  §6 after (6.61)).

Small's own statement (Small 1967, Theorem 3) is exactly the version
formalized here — "`R` right semihereditary and `Rₙ`, for all `n`, without an infinite set of
orthogonal idempotents ⟹ `R` left semihereditary" — with `PROP_000085` supplying the hypothesis.

**Do not weaken `PROP_000085` to `PROP_000039` (orthogonally finite) in a later pass.** The
hypothesis is needed at every `Mₙ(R)`, and orthogonal finiteness of `R` alone does not give that
(previous paragraph). Small calls Theorem 3 "best possible" (p. 658) and remarks only that "the
examples of rings which are semihereditary on the right but not on the left have infinite sets of
orthogonal idempotents" — i.e. the weakened form is *not refuted by any known example*, but it is
equally *not proved*, and Small does not pose it as a question. So the weakening is open-ended
guesswork, not a recorded open problem.

Lam's (7.64) assumes `u.dim R_R < ∞ **or** u.dim _R R < ∞` and derives the equivalence of the two
sides, which is exactly DART's side code `4` on `PROP_000085` — so the disjunctive hypothesis is
the one DART records. -/
@[dart_ring_theorem]
theorem T263 : (P85.left R ∨ P85.right R) ∧ P71.right R → P71.left R := by
  rintro ⟨h85, h71⟩
  refine isLeftSemihereditaryRing_of_op_of_orthogonallyFinite h71 fun n => ?_
  rcases h85 with h85 | h85
  · exact orthogonallyFinite_matrix_of_hasFiniteUniformDimension h85 n
  · exact OrthogonallyFinite.unop
      (OrthogonallyFinite.congr (RingEquiv.mopMatrix (m := Fin n) (α := R))
        (orthogonallyFinite_matrix_of_hasFiniteUniformDimension h85 n))

end DartLean
