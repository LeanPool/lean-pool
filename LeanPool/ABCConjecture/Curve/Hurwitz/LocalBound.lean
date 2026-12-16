/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.Curve.Hurwitz.TraceBounds
import LeanPool.ABCConjecture.Curve.Hurwitz.Semisimplicity
import LeanPool.ABCConjecture.Curve.Hurwitz.FiniteCokernel
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Local trace count
-/

namespace OAI.NumberTheory.ABC.Curve.Hurwitz.Local

open Polynomial Module

public theorem fiber_defect_bound : FiberDefectBound := by
  intro k A _ _ _ _ _ _ _ _ _ _ N h hN
  classical
  have := finite_coker k A
  let m := (LinearMap.charpoly (T k A)).roots
  have hd (a : k) : (fiber A a).ncard + m.count a = N := by
    rw [count_roots, ← LinearMap.finrank_maxGenEigenspace_eq, gen_eq h]
    exact (single_mode A a).2.trans hN
  have hc : m.card = finrank k (Coker k A) :=
    IsAlgClosed.card_roots_eq_natDegree.trans (LinearMap.charpoly_natDegree _)
  refine ⟨⟨fun a => (single_mode A a).1, fun a => Nat.le.intro (hd a), ?_⟩,
    inferInstance, m.toFinset, ?_⟩
  · exact m.toFinset.eventually_cofinite_notMem.mono fun a ha => by
      simpa [Multiset.count_eq_zero.mpr (show a ∉ m by simpa using ha)] using hd a
  · rw [← hc, ← Multiset.toFinset_sum_count_eq]
    exact Finset.sum_le_sum fun a _ => Nat.le_sub_of_add_le' (hd a).le

end OAI.NumberTheory.ABC.Curve.Hurwitz.Local
