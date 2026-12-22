/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.EndpointAssignments

/-! The patterns for the deleted-edge part of the objective are obtained by
partitioning the endpoint assignments by their adjacency signature. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

/-- The four possible adjacencies between the marked endpoint pairs. -/
def hasCross (adj : Fin 4 → Fin 4 → Bool) : Prop :=
  adj 0 2 = true ∨ adj 0 3 = true ∨ adj 1 2 = true ∨ adj 1 3 = true

instance (adj : Fin 4 → Fin 4 → Bool) : Decidable (hasCross adj) := by
  unfold hasCross
  infer_instance

/-- The four-active-position patterns in the deletion case, before adding
any inactive leaves. -/
def deletedMasks : Finset (ActiveMask 2) :=
  Finset.univ.filter fun m =>
    let adj := maskAdj m
    adj 0 1 = true ∧ adj 2 3 = true ∧ hasCross adj

/-- A cut without crossing adjacencies puts the endpoints of each edge
on the same side. -/
theorem mem_cut_iff {n : Fin 6} (m : ActiveMask n) (S : Finset (Fin (n.val + 2)))
    (sep : ∀ i ∈ S, ∀ j ∉ S, maskAdj m i j ≠ true)
    (i j : Fin (n.val + 2)) (h : maskAdj m i j = true) :
    i ∈ S ↔ j ∈ S := by
  constructor
  · intro hi
    by_contra hj
    exact sep i hi j hj h
  · intro hj
    by_contra hi
    exact sep j hj i hi ((maskAdj_comm m j i).trans h)

/-- The two marked edges and a cross edge connect all four active positions
in every deleted-edge objective term. -/
theorem deletedMasks_connected (m : ActiveMask 2) (hm : m ∈ deletedMasks) :
    Stability.ConnectedAdj (maskAdj m) := by
  have hh := (Finset.mem_filter.mp hm).2
  obtain ⟨h01, h23, hcross⟩ := hh
  intro S hS hProper
  by_contra hsep
  push Not at hsep
  have hm (i j : Fin 4) (h : maskAdj m i j = true) : i ∈ S ↔ j ∈ S :=
    mem_cut_iff m S hsep i j h
  have hleft := hm 0 1 h01
  have hright := hm 2 3 h23
  have h02 : (0 : Fin 4) ∈ S ↔ (2 : Fin 4) ∈ S := by
    rcases hcross with h | h | h | h
    · exact hm 0 2 h
    · exact (hm 0 3 h).trans hright.symm
    · exact hleft.trans (hm 1 2 h)
    · exact hleft.trans ((hm 1 3 h).trans hright.symm)
  have hall (j : Fin 4) : (0 : Fin 4) ∈ S ↔ j ∈ S := by
    fin_cases j
    · exact Iff.rfl
    · exact hleft
    · exact h02
    · exact h02.trans hright
  obtain ⟨j, hj⟩ := hS
  exact hProper (Finset.eq_univ_of_forall (fun i => (hall i).mp ((hall j).mpr hj)))

variable {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
  (w : Edge H → ℝ) (D : ℕ)

/-- The normalized deleted-edge moment for the given deficit exponents. -/
noncomputable def deletedMoment (leaves : Fin 4 → ℕ) : ℝ :=
  ∑ m ∈ deletedMasks, density H w D (maskAdj m) (0, 1) (2, 3) leaves

/-- Each deleted marked edge pair appears for exactly its own adjacency
signature, even when labels of nonadjacent positions coincide. -/
theorem deletedMoment_eq (leaves : Fin 4 → ℕ) :
    deletedMoment H w D leaves =
      (∑ π : Fin 4 → V,
        if (H.Adj (π 0) (π 1) ∧ H.Adj (π 2) (π 3)) ∧ pairDeleted H π then
          mapWeight H w D (0, 1) (2, 3) leaves π
        else 0) / (2 * (D : ℝ) ^ 2 * W₂ H w) := by
  unfold deletedMoment
  simp only [density, Fintype.card_fin, ← Finset.sum_div]
  congr 1
  unfold numerator
  rw [sum_by_mask H deletedMasks (fun _ π => mapWeight H w D (0, 1) (2, 3) leaves π)]
  refine Finset.sum_congr rfl fun π _ => ?_
  refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
  rw [deletedMasks, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, hasCross, maskAdj_mapMask H π, decide_eq_true_eq,
    pairDeleted,
    and_assoc]

end EN.Certificate
