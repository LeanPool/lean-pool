/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.DeligneDrinfeld.Completion

/-!
# The Deligne–Drinfeld conjecture

Source: url:https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/008.md
Authors: OpenAI
Status: verified
Main declarations: `DeligneDrinfeld.main`
Tags: grothendieck-teichmuller, free-lie-algebras, drinfeld-associator, multiple-zeta-values
MSC: 17B01, 17B70, 11M32
-/

/-!
# The statement

The rational Grothendieck–Teichmüller Lie algebra is modelled here as the space `W` of Lie
polynomials `p` in two variables over `ℚ` that satisfy antisymmetry, the three-term
equation and the four-strand pentagon in the quotient `T4` of the free Lie algebra on the
six chords by the infinitesimal braid relations. `DeligneDrinfeld.main` gives a linear
isomorphism from the free Lie algebra with one generator in each odd weight `3, 5, 7, …` onto
`W`, graded by weight, carrying the bracket to the Ihara bracket, and its continuous extension
to the completions by weight.

# Sources

OpenAI, *The Deligne–Drinfeld conjecture* (23 September 2026), in openai/math at
`25d68c071b4859f800ddbe07a3d51f37830104d2`,
`preprints/The-Deligne-Drinfeld-conjecture-September-23-2026/paper.pdf`. The scope of
the formalization is described in `lean/docs/008.md`: the regularized-transport proposition
and the graph-complex consequences are not formalized.

The Lean files are OpenAI's (Apache-2.0), `lean/OAI/Algebra/Drinfeld/` at the same commit,
ported to Lean 4.36.0 and the pool's Mathlib.
-/
