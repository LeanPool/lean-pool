/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.EulerOfficers.Officers

/-!
# Euler's thirty-six officers: orthogonal Latin squares of every order

Source: url:https://scholarlycommons.pacific.edu/euler-works/530/
Authors: Google DeepMind, Michel Hua
Status: verified
Main declarations: `EulerOfficers.exists_isOfficerSquare_iff`,
  `EulerOfficers.not_exists_isOfficerSquare_six`,
  `EulerOfficers.exists_isOfficerSquare_four_mul_add_two`,
  `EulerOfficers.LatinSquare.exists_orthogonal_iff`
Tags: latin-squares, orthogonal-latin-squares, combinatorial-designs, euler-conjecture
MSC: 05B15, 01A50
-/

/-!
# The problem

Euler, in 1782, asks whether thirty-six officers, of six ranks and from six regiments, can stand in
a square so that each row and each column has every rank and every regiment. He finds no solution,
and concludes that there is none for `6`, `10`, `14` and all the numbers `4k + 2`.

# The proof

The ranks make a Latin square and so do the regiments; the two are orthogonal. For `n = 6` every
Latin square is isotopic to one of 22 squares, and none of the 22 has an orthogonal mate. For the
other orders except `2` the squares are constructed: finite fields and products when `n` is not
`4k + 2`, cyclic starters for `10` to `46`, and truncated transversal designs beyond.

# Sources

L. Euler, *Recherches sur une nouvelle espèce de quarrés magiques* (E530), Verhandelingen uitgegeven
door het Zeeuwsch Genootschap der Wetenschappen te Vlissingen 9 (1782), 85–239. R. C. Bose,
S. S. Shrikhande and E. T. Parker, *Further results on the construction of mutually orthogonal
Latin squares and the falsity of Euler's conjecture*, Canad. J. Math. 12 (1960), 189–203.

The definitions and proofs on Latin squares are Google DeepMind's: they are copied from PaperLib, in
the repository google-deepmind/formal-papers (Apache-2.0), release v4.36.0, commit
73c76b4ba5589d4214cc55baeacc7d3984d29c86. Only the declarations used are kept. The files
`Officers.lean` and this one adapt `Euler/Combinatorics/E530.lean` of EulerArchivesProofs.
-/
