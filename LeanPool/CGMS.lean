/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/

module

public import LeanPool.CGMS.Main
public import LeanPool.FiniteRamsey.RamseyLowerBoundAsymptotic

/-!
# An exponential improvement for diagonal Ramsey

Source: arxiv:2303.09521, url:https://github.com/Egly443/CGMS/tree/574314fa5fe53407e75c476139f376aa11d66716
Authors: Brian Sanders
Status: verified
Main declarations: `SimpleGraph.ramseyNumber_le_four_sub_pow`,
  `SimpleGraph.ramseyNumber_le_four_sub_pow_paulson`,
  `SimpleGraph.ramseyNumber_le_four_sub_pow_sharp`,
  `SimpleGraph.ramseyNumber_le_exp_mul_choose_of_le_tenth`,
  `SimpleGraph.ramseyNumber_le_exp_mul_choose_of_le_fifth`
Tags: Ramsey-theory, extremal-combinatorics, simple-graphs
MSC: 05C55, 05D10
-/

/-!
## Lean Pool attribution

In `CGMS.Asymptotics`, the real root-sequence and limsup formulations were added in Lean.
The two off-diagonal corollaries there use Lawrence C. Paulson's `Closer_10_1` from the
Archive of Formal Proofs. The upstream notice is reproduced below.
-/

/-
CGMS: an exponential improvement for diagonal Ramsey numbers, in Lean 4
Copyright (c) 2026 Brian Sanders

This product is licensed under the Apache License, Version 2.0 (see LICENSE).

-------------------------------------------------------------------------------
Derivative work notice
-------------------------------------------------------------------------------

The Lean proofs in this repository, except where stated below, are a
translation into Lean 4 of two Isabelle/HOL developments by Lawrence C. Paulson
in the Archive of Formal Proofs:

    Lawrence C. Paulson,
    "An Exponential Improvement for Diagonal Ramsey",
    Archive of Formal Proofs, September 2024,
    https://isa-afp.org/entries/Diagonal_Ramsey.html

    Lawrence C. Paulson,
    "Ramsey Number Bounds",
    Archive of Formal Proofs, August 2024,
    https://isa-afp.org/entries/Ramsey_Bounds.html

The first of these formalises

    Marcelo Campos, Simon Griffiths, Robert Morris and Julian Sahasrabudhe,
    "An exponential improvement for diagonal Ramsey",
    Annals of Mathematics 203 (2026), no. 3, 869-932;
    arXiv:2303.09521, https://doi.org/10.48550/arXiv.2303.09521

Both Archive of Formal Proofs entries are distributed under the following licence,
reproduced verbatim from https://isa-afp.org/LICENSE as its first condition
requires. "Contributing authors" includes
Lawrence C. Paulson, the author of both entries.

    Copyright (c) 2004, Gerwin Klein, Tobias Nipkow, Lawrence C. Paulson
    Copyright (c) 2004, contributing authors
                        (see author notice in individual files)

    All rights reserved.

    All files in the Archive of Formal Proofs that are unmarked or marked
    with 'License: BSD' are released under the following license. Files
    marked with 'License: LGPL' are released under the terms detailed in
    LICENSE.LGPL


    Redistribution and use in source and binary forms, with or without
    modification, are permitted provided that the following conditions are
    met:

    Redistributions of source code must retain the above copyright notice,
    this list of conditions and the following disclaimer.  Redistributions
    in binary form must reproduce the above copyright notice, this list of
    conditions and the following disclaimer in the documentation and/or
    other materials provided with the distribution.  Neither the name of
    the Archive of Formal Proofs nor the names of its contributors may be
    used to endorse or promote products derived from this software without
    specific prior written permission.

    THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
    "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
    LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
    A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
    OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
    SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
    LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
    DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
    THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
    (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
    OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.

Derived from the Archive of Formal Proofs: CGMS/Neighbours, CGMS/Book,
CGMS/BigBlueSteps, CGMS/RedSteps, CGMS/BoundingY, CGMS/BoundingX, CGMS/Zigzag,
CGMS/FarFromDiagonal, CGMS/CloserToDiagonal, CGMS/FromDiagonal, CGMS/Main and
CGMS/Asymptotics (the translation of Diagonal_Ramsey), and CGMS/Ramsey/Bounds,
CGMS/Ramsey/BiasedFirstMoment and
CGMS/Ramsey/BiasedLowerBound, CGMS/Ramsey/LowerBound (lemmas of Ramsey_Bounds and Red_Steps.thy;
Ramsey_number_lower_simple is credited there to Bhavik Mehta). The general
lemmas in CGMS/ForMathlib are in part derived from the same developments; each
lemma that translates an Isabelle fact names it.

Original work by Brian Sanders, not derived from the Archive of Formal Proofs:
CGMS/Basic (two-colourings, Ramsey numbers, the Erdos-Szekeres and Erdos
bounds, copied from the LeanPool project FiniteRamsey), CGMS/Ramsey/Pullback,
and the sharper-constant module CGMS/Sharp.

Neither the Archive of Formal Proofs nor Lawrence C. Paulson endorses this
work.

-------------------------------------------------------------------------------
Permission to publish under Apache-2.0
-------------------------------------------------------------------------------

On 30 November 2026 Brian Sanders asked Lawrence C. Paulson, by email, for
permission to release this Lean 4 translation under the Apache License,
Version 2.0. Lawrence C. Paulson replied the same day:

    "As long as you credit me and the AFP for the original version,
    publishing your Lean 4 version is fine with me."

The derivative portions listed above are therefore released under Apache-2.0
on that condition. Lawrence C. Paulson and the Archive of Formal Proofs are
credited for the original version in this file, in README.md, in CITATION.cff
and in the documentation of every module derived from their work. The AFP
copyright notice and licence above are retained as that licence requires.
-/
