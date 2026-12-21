/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.Indicability
public import LeanPool.WhiteheadAsphericity.CyclicTowers.Lifting

/-!
# The Euler bound at the top of a tower

The geometric input is the usual count of generators and relators in the
fundamental group presentation obtained from a maximal tree. No homology
vanishing at the top is assumed. The proof uses the exponent vectors of a
normal closure and the finite-dimensional rank inequality.
-/

@[expose] public section

namespace CyclicTowers.Topology

open _root_.Topology CyclicTowers.Presentation CyclicTowers.Indicability

noncomputable section

variable {X R : Type*}

/-- Every consequence of the presentation has exponent vector in the span
of the exponent vectors of its defining relators. -/
theorem kernelVectors_le (r : R → FreeGroup X) :
    kernelVectors (PresentedGroup.mk (Set.range r)) ⊆
      (boundary ℚ r).range := by
  let T := AddSubgroup.toSubgroup (boundary ℚ r).range.toAddSubgroup
  have hle : Subgroup.normalClosure (Set.range r) ≤ T.comap (chain ℚ) := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    change (chain ℚ (r i)).toAdd ∈ (boundary ℚ r).range
    exact ⟨Finsupp.single i 1, by simp [boundary]⟩
  rintro _ ⟨u, rfl⟩
  exact hle (PresentedGroup.mk_eq_one_iff.mp (MonoidHom.mem_ker.mp u.property))

/-- The nonexistence of an infinite cyclic quotient gives surjectivity of
the rational boundary for any presentation on finitely many generators. -/
theorem boundary_surjective_of_no_quotient [Finite X] (r : R → FreeGroup X)
    (h : ¬ MapsOntoZ (Old r)) : Function.Surjective (boundary ℚ r) := by
  have ht := span_of_not_onto (PresentedGroup.mk (Set.range r))
    (PresentedGroup.mk_surjective _) h
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← ht]
  exact Submodule.span_le.mpr (kernelVectors_le r)

/-- A finite presentation of positive deficiency always gives an infinite
cyclic quotient. This proof allows repeated and redundant relators. -/
theorem generator_bound [Finite X] [Finite R] (r : R → FreeGroup X)
    (h : ¬ MapsOntoZ (Old r)) : Nat.card X ≤ Nat.card R := by
  have hh := LinearMap.finrank_le_finrank_of_surjective
    (boundary_surjective_of_no_quotient r h)
  rw [Module.finrank_eq_nat_card_basis Finsupp.basisSingleOne,
    Module.finrank_eq_nat_card_basis Finsupp.basisSingleOne] at hh
  exact hh

/-- Presentation data with the cell counts of a connected complex after
collapsing a maximal tree. Construction of this data from the CW attaching
maps is a distinct geometric step. -/
def TreePresentation (A : Stage) : Prop :=
  ∀ x : A.carrier, ∃ (X R : Type) (_ : Finite X) (_ : Finite R) (r : R → FreeGroup X),
    Nat.card (RelCWComplex.cell A.carrier 1) + 1 =
      Nat.card (RelCWComplex.cell A.carrier 0) + Nat.card X ∧
    Nat.card R = Nat.card (RelCWComplex.cell A.carrier 2) ∧
    Nonempty (Old r ≃* FundamentalGroup A.carrier x)

theorem TreePresentation.eulerBound {A : Stage} (h : TreePresentation A) :
    EulerBound A := by
  intro x hn
  obtain ⟨X, R, hX, hR, r, h1, h2, ⟨e⟩⟩ := h x
  have hm : ¬ MapsOntoZ (Old r) := by
    rintro ⟨q, hq⟩
    exact hn ⟨q.comp e.symm.toMonoidHom, hq.comp e.symm.surjective⟩
  have hh := generator_bound r hm
  omega

end

end CyclicTowers.Topology
