/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Initial.Determinant
import LeanPool.KPZDirectedLandscape.TASEP.Initial.Support2
import LeanPool.KPZDirectedLandscape.TASEP.Initial.Zero
import Mathlib.Data.Finset.Max
import Mathlib.Probability.ConditionalProbability

/-! The Schütz initial condition. Outside the reachable side the support
theorem applies. On the reachable side the first changed coordinate gives
a zero diagonal factor. The product also covers the empty configuration. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem schutzDet_zero {N : ℕ} (y x : Config N) :
    schutzDet 0 y x.val = (if x = y then 1 else 0) := by
  by_cases hxy : ∀ i, y.val i ≤ x.val i
  · rw [schutzDet_zero_eq_prod_of_le y x hxy]
    by_cases heq : x = y
    · subst x
      simp only [ite_true, Finset.prod_const_one]
    · rw [ite_eq_right heq]
      let changed := Finset.univ.filter (fun i : Fin N => x.val i.rev ≠ y.val i.rev)
      have hchanged : changed.Nonempty := by
        by_contra hempty
        apply heq
        apply Subtype.ext
        funext i
        by_contra hne
        have hi : i.rev ∈ changed := by
          simp only [changed, Finset.mem_filter, Finset.mem_univ, true_and, Fin.rev_rev]
          exact hne
        exact hempty ⟨i.rev, hi⟩
      let first := changed.min' hchanged
      have hfirst : x.val first.rev ≠ y.val first.rev :=
        (Finset.mem_filter.mp (Finset.min'_mem changed hchanged)).2
      exact Finset.prod_eq_zero (Finset.mem_univ first) (ite_eq_right hfirst)
  · obtain ⟨i, hi⟩ := not_forall.mp hxy
    have hlt := lt_of_not_ge hi
    have hne : x ≠ y := by
      intro heq
      subst x
      exact (lt_irrefl _) hlt
    rw [ite_eq_right hne, schutzDet_eq_zero_of_lt 0 y x i hlt]

end KPZDirectedLandscape.TASEP
