/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/


-- Modified for Lean Pool.

module

public import LeanPool.HilbertInvariantSubspace.Solution

/-!
# A counterexample to the invariant subspace problem on ℓ²

Source: url:https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.pdf
Authors: Claude (Anthropic)
Status: verified
Main declarations: `HilbertInvariantSubspace.exists_no_invariant_subspace`,
  `HilbertInvariantSubspace.not_ISP`, `HilbertInvariantSubspace.exists_on_separable_hilbert_space`
Tags: hilbert-spaces, operator-theory, invariant-subspaces
MSC: 47A15, 46C05
-/

/-!
## Attribution

The imported proof and the paper it quotes are Copyright 2026 Anthropic, PBC, and
released under Apache 2.0. The upstream NOTICE credits proofs from Mathlib tracked in
the block splitting, slot estimates, polynomial multipliers, and Hilbert basis arguments.
Those acknowledgments are retained at the corresponding proofs. The paper credits
the construction discussed in Y. Xie, arXiv:2610.17090, Section 9.4.3, as inspiration.

Upstream notice:
https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/NOTICE
-/
