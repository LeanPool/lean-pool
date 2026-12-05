/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187TheoremOne

/-!
# Exact weak-coupling classification of fermion nodal domains

Source: url:https://github.com/VanGogh7777/c187-lean/tree/5a2d0020ad2ac6e485f2633600af6b6a7af5dc21
Authors: Mark Gladden
Status: verified
Main declarations: `C187.PassB.theoremOne_additive_or_two_domains`
Tags: spectral-theory, mathematical-physics, nodal-domains
MSC: 35P15, 35Q40, 81V70
-/

/-!
## Manuscript and proof

Mark Gladden, *Exact fermion nodal classification and explicit weak-coupling intervals
in a harmonic trap*,
CXS61-09a Pass B, 9 November 2026, §2, Theorem 1 and Eqs. (1)–(5).
Adopted PDF SHA-256: `e6aafaffe04fd72fd480920e87a682f7b4512fcf9a53450582de24c90b9e7a60`.

Mark Gladden directed the research and formalization. AI systems prepared the Lean proof
and performed an independent source-fidelity review of the exact native theorem. The
normalized Hermite basis uses Mark Gladden's C112 v0.6 formalization in
`LeanPool.HalflineCapacityBounds.C112HermiteBasis`.
-/
