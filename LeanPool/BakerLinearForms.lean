/-
Copyright (c) 2026 Carlo Perassi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carlo Perassi
-/
module

public import LeanPool.BakerLinearForms.BakerLinearFormsInLogarithms

/-!
# Baker's theorem on linear forms in logarithms

Source: url:https://github.com/carlok/baker-linear-forms-lean
Authors: Carlo Perassi
Status: verified
Main declarations: `BakerLinearForms.baker_linear_forms_in_logarithms_theorem`,
  `BakerLinearForms.Transcendence.baker_number_field_basis`,
  `BakerLinearForms.Transcendence.schneider_lang_cartesian`
Tags: transcendence, linear-forms-in-logarithms, schneider-lang, siegel-lemma
MSC: 11J86, 11J81, 68V20
-/

/-!
Ported from `carlok/baker-linear-forms-lean` at `8b89043` (Apache-2.0), the commit registered with
Palomar as `PALOMAR-2026-12-04-000041`. That repository is a self-contained extract of the theorem
and its import closure from `carlok/diaz-modulus-lean` at `ab0da60`. Claude agents wrote the proofs
under the author's direction, and the Prove2Me platform checked them. The port builds on Lean and
Mathlib v4.36.0 with the pool's linters. It takes Thue–Siegel's lemma, the linear independence of
exponential monomials, Hermite interpolation and the `ℚ`-space of logarithms of algebraic numbers
from Tau Ceti, drops the library modules the theorem does not use (among them a port of the
Lindemann–Weierstrass development of Mathlib pull request #28013, which Baker's theorem does not
need), keeps one copy of the helpers that several modules repeated, and replaces `import Mathlib`
with the imports each file needs. The port renames the modules, and keeps the namespaces
`BakerLinearForms` and `BakerLinearForms.Transcendence` of the source.

The proof is not Baker's own: it is the route of Bertrand and Masser (1980), as Waldschmidt writes
it in Chapter 4 of *Diophantine Approximation on Linear Algebraic Groups* (2000), from the criterion
of Schneider–Lang in several variables, with no zero estimate. The closest pooled result is
`LeanPool.StrongSix.M2.waldschmidtTheorem1`. This development gives the direct Cartesian proof.
-/
