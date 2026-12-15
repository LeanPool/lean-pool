/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module

public import LeanPool.AtMostOneCNF.LowerBound

/-!
# The asymptotic clause lower bound for AtMostOne in 2-CNF

Source: url:https://github.com/linh-math-proofs/krapivin-2cnf-at-most-one/tree/248ddbb15c9d0af7827a100b18d832f546772bf5
Authors: Linh V. H. Le
Status: verified
Main declarations: `KPS2603.atMostOne_lower_bound`
Tags: Boolean satisfiability, combinatorics, lower bounds
MSC: 68Q17, 03B05
-/

/-!
Le’s proof uses reductions from Kučera, Savický and Vorel (arXiv:1704.08934v3,
Proposition 4.5(b) and Lemma 6.5).
-/
