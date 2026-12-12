/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Cert.BulkCheck

/-!
# The bulk certificate: the bisection tree and its kernel check

The shape of the branch-and-bound tree of `refs/check/programs/small_noise.py` (`l` = leaf, `n` = split),
983 nodes (492 leaves: 404 accepted by `glow > 0`, 88 excluded by the low-influence cap), depth 16; generated
by replaying the program (not trusted: the checker recomputes every box and test).

`bulk_cert`: the checker `bulkCheck` accepts the tree, by `decide +kernel` (the file imports only Lean core and
the computable checker, no Mathlib).
-/

@[expose] public section

namespace QStab.Cert.Bulk

open QStab.Cert BTree

/-- The bisection tree of `small_noise.py`. -/
def bulkTree : BTree :=
  (n (n (n l l) l) (n (n (n (n (n l (n (n l (n (n l l) (n l l))) (n l (n (n l l) (n l l))))) (n l (n (n l (n (n
    l l) (n l l))) (n l (n (n l l) (n l l)))))) (n (n (n (n (n (n l (n (n l (n (n l l) (n l l))) (n l (n (n l
    l) (n l l))))) (n l (n (n l (n (n l l) (n l l))) (n l (n (n l l) (n l l)))))) (n (n (n (n (n (n (n (n l l)
    (n l l)) l) (n (n (n l l) (n l l)) l)) l) (n (n (n (n (n l l) (n l l)) l) (n (n (n l l) (n l l)) l)) l))
    l) (n (n (n (n (n (n (n l l) (n l l)) l) (n (n (n l l) (n l l)) l)) l) (n (n (n (n (n l l) (n l l)) l) (n
    (n (n l l) (n l l)) l)) l)) l))) (n (n (n l (n (n l (n (n l l) (n l l))) (n l (n (n l l) (n l l))))) (n l
    (n (n l (n (n l l) (n l l))) (n l (n (n l l) (n l l)))))) (n (n (n (n (n (n (n (n l l) (n l l)) l) (n (n
    (n l l) (n l l)) l)) l) (n (n (n (n (n l l) (n l l)) l) (n (n (n l l) (n l l)) l)) l)) l) (n (n (n (n (n
    (n (n l l) (n l l)) l) (n (n (n l l) (n l l)) l)) l) (n (n (n (n (n l l) (n l l)) l) (n (n (n l l) (n l
    l)) l)) l)) l)))) l) (n (n (n (n (n (n (n l l) (n l l)) (n (n l (n (n l l) (n l l))) (n l (n (n l l) (n l
    l))))) (n (n (n l l) l) (n (n l (n (n l l) (n l l))) (n l (n (n l l) (n l l)))))) (n (n (n (n (n (n (n (n
    l l) (n l l)) l) (n (n (n l l) (n l l)) l)) l) (n (n (n (n (n l l) (n l l)) l) (n (n (n l l) (n l l)) l))
    l)) l) (n (n (n (n (n (n (n l l) (n l l)) l) (n (n (n l l) (n l l)) l)) l) (n (n (n (n (n l l) (n l l)) l)
    (n (n (n l l) (n l l)) l)) l)) l))) (n (n (n l (n (n l (n (n l l) (n l l))) (n l (n (n l l) (n l l))))) (n
    l (n (n l (n (n l l) (n l l))) (n l (n (n l l) (n l l)))))) (n (n (n (n (n (n (n (n l l) (n l l)) l) (n (n
    (n l l) (n l l)) l)) l) (n (n (n (n (n l l) (n l l)) l) (n (n (n l l) (n l l)) l)) l)) l) (n (n (n (n (n
    (n (n l l) (n l l)) l) (n (n (n l l) (n l l)) l)) l) (n (n (n (n (n l l) (n l l)) l) (n (n (n l l) (n l
    l)) l)) l)) l)))) l))) (n (n (n l (n (n l l) (n l l))) (n l (n (n l l) l))) (n (n (n (n (n (n l l) (n l
    l)) (n (n l (n (n l (n (n l l) (n l l))) (n l (n (n l l) (n l l))))) (n l (n (n l (n (n l l) (n l l))) (n
    l (n (n l l) (n l l))))))) (n (n (n l l) l) (n (n l (n (n l (n (n l l) l)) (n l l))) (n l (n (n l l) (n l
    l)))))) (n (n (n (n (n (n (n (n (n (n l l) (n l l)) l) (n l l)) l) (n (n (n l l) (n l l)) l)) l) (n (n (n
    (n (n l l) (n l l)) l) (n (n (n l l) (n l l)) l)) l)) l) (n (n (n (n (n (n (n l l) (n l l)) l) (n (n (n l
    l) (n l l)) l)) l) (n (n (n (n (n l l) l) (n l (n l l))) (n l (n (n l l) (n l l)))) l)) l))) (n (n (n l l)
    (n l l)) (n (n (n (n l (n (n l l) (n l l))) (n l (n (n l l) (n l l)))) (n (n (n (n (n (n l l) (n l l)) l)
    (n (n (n l l) (n l l)) l)) l) (n (n (n (n l (n (n l l) (n l l))) (n l (n (n l l) l))) l) (n (n (n l l) (n
    l l)) (n l (n l l)))))) (n (n (n (n l l) (n l l)) (n (n l (n (n l (n (n l l) l)) (n l l))) (n l (n (n l l)
    l)))) (n l (n (n l l) (n l l))))))))) (n (n (n (n l l) l) (n (n l (n (n l (n (n l l) (n (n l l) l))) (n l
    (n l l)))) (n l (n (n l l) (n l l))))) (n l (n (n l (n l l)) (n l (n l (n l l))))))))

/-- The checker accepts the bisection tree (kernel computation, about 14 s). -/
theorem bulk_cert : bulkCheck bulkTree = true := by decide +kernel

end QStab.Cert.Bulk
