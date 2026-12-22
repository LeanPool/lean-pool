/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Reach.Reserve

/-! Exact native symmetric unordered pair representation and finite
Mayer edge-subset expansion. All graphs occur here, not just connected
graphs; in particular this file is not an identity for the logarithm. -/

@[expose] public section

namespace C183Reach
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183Color C183Compat C183X in
open C183Dipole in
theorem double_ordered_to_one_pair {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (rank : I → Fin n) (inj : Function.Injective rank) (A : I → I → ℝ) :
    (∏ i : I,∏ j : I,if i≠j then A i j else 1)=
      ∏ i : I,∏ j : I,if rank i<rank j then A i j*A j i else 1 := by
  let lo i j := if rank i<rank j then A i j else 1
  let hi i j := if rank j<rank i then A i j else 1
  have each (i j : I) : (if i≠j then A i j else 1)=lo i j*hi i j := by
    rcases lt_trichotomy (rank i) (rank j) with h|h|h
    · have ne : i≠j := fun e=> (ne_of_lt h) (congrArg rank e)
      simp [lo,hi,h,not_lt_of_gt h,ne]
    · have eq := inj h
      subst j
      simp [lo,hi]
    · have ne : i≠j := fun e=> (ne_of_gt h) (congrArg rank e)
      simp [lo,hi,h,not_lt_of_gt h,ne]
  have rev : (∏ i : I,∏ j : I,hi i j)=∏ i : I,∏ j : I,hi j i :=
    Finset.prod_comm
  calc
    _=∏ i : I,∏ j : I,lo i j*hi i j := by simp_rw [each]
    _=(∏ i : I,∏ j : I,lo i j)*(∏ i : I,∏ j : I,hi i j) := by simp only [prod_mul_distrib]
    _=(∏ i : I,∏ j : I,lo i j)*(∏ i : I,∏ j : I,hi j i) := congrArg (fun q=>_ *q) rev
    _=∏ i : I,∏ j : I,lo i j*hi j i := by simp only [prod_mul_distrib]
    _=_ := by
      apply prod_congr rfl
      intro i _
      apply prod_congr rfl
      intro j _
      by_cases h : rank i<rank j <;> simp [lo,hi,h]

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183Color C183Compat C183X in
open C183Dipole in
theorem ordered_occurrence_factor (β J t : ℝ) (a B : Mark L)
    (F : Finset (Grid L)) (sig : ↥F → Bool) (u : ↥F) :
    pocketColored β J t a B F u.val (sig u)=
      nativeOneActivity β J t a B u.val (sig u) *
        ∏ v : ↥F,if u≠v then orderedColorFactor v.val u.val (sig u) else 1 := by
  cases h : sig u
  · simp [pocketColored,nativeOneActivity,orderedColorFactor]
  · simp only [pocketColored,nativeOneActivity,orderedColorFactor,ite_true]
    congr 1
    have erase : F.erase u.val=F.filter (fun v=>u.val≠v) := by
      ext v
      simp [and_comm,ne_comm]
    rw [erase,prod_filter]
    rw [Finset.prod_subtype F (fun _=>Iff.rfl)
      (fun v=>if u.val≠v then orderedNesting v u.val else 1)]
    apply prod_congr rfl
    intro v _
    by_cases q : u=v
    · subst v
      simp
    · have qv : u.val≠v.val := fun eq=>q (Subtype.ext eq)
      simp [q,qv]

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183Color C183Compat C183X in
open C183Dipole in
/-- An enumeration of the members of a finite pocket family by consecutive indices. -/
def unorderedFamiliesRank (F : Finset (Grid L)) : ↥F ≃ Fin (Fintype.card ↥F) :=
  Fintype.equivFin ↥F

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183Color C183Compat C183X in
open C183Dipole in
/-- One representative of each distinct unordered pair, ordered by the chosen enumeration. -/
def unorderedPairs (F : Finset (Grid L)) : Finset (↥F×↥F) :=
  univ.filter (fun z=>unorderedFamiliesRank F z.1<unorderedFamiliesRank F z.2)

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183Color C183Compat C183X in
open C183Dipole in
/-- The physical pair factor for two family members with their assigned colors. -/
def nativePairOnFamily {F : Finset (Grid L)} (sig : ↥F → Bool) (z : ↥F × ↥F) : ℝ :=
  physicalPairFactor z.1.val z.2.val (sig z.1) (sig z.2)

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183Color C183Compat C183X in
open C183Dipole in
theorem native_unordered_assignment_weight (β J t : ℝ) (a B : Mark L)
    {R : ℕ} {r : R ≤ L} {F : Finset (Grid L)} (h : Compatible B r F) (sig : ↥F → Bool) :
    (∏ u : ↥F,pocketColored β J t a B F u.val (sig u))=
      (∏ u : ↥F,nativeOneActivity β J t a B u.val (sig u))*
        ∏ e∈unorderedPairs F,nativePairOnFamily sig e := by
  simp_rw [ordered_occurrence_factor β J t a B F sig,prod_mul_distrib]
  congr 1
  have q := double_ordered_to_one_pair (unorderedFamiliesRank F) (unorderedFamiliesRank F).injective
    (fun u v : ↥F=>orderedColorFactor v.val u.val (sig u))
  rw [q]
  unfold unorderedPairs
  rw [prod_filter,←univ_product_univ,Finset.prod_product]
  apply prod_congr rfl
  intro u _
  apply prod_congr rfl
  intro v _
  by_cases hu : unorderedFamiliesRank F u<unorderedFamiliesRank F v
  · have ne : u.val≠v.val :=
      fun e=>(ne_of_lt hu) (congrArg (unorderedFamiliesRank F) (Subtype.ext e))
    have s := h.separatedPair u.val u.property v.val v.property ne
    simp [hu,nativePairOnFamily,physicalPairFactor,s,mul_comm]
  · simp [hu]

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183Color C183Compat C183X in
open C183Dipole in
theorem exact_native_unordered_mayer_graph_sum {F : Finset (Grid L)} (sig : ↥F → Bool) :
    (∏ e∈unorderedPairs F,nativePairOnFamily sig e)=
      ∑ E∈(unorderedPairs F).powerset,∏ e∈E,(nativePairOnFamily sig e-1) := by
  have mul (e : ↥F×↥F) : nativePairOnFamily sig e=1+(nativePairOnFamily sig e-1) := by ring
  calc
    _=∏ e∈unorderedPairs F,(1+(nativePairOnFamily sig e-1)) := prod_congr rfl (fun e _=>mul e)
    _=_ := Finset.prod_one_add _

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183Color C183Compat C183X in
open C183Dipole in
theorem original_finite_mixed_mayer_edge_expansion (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R ≤ L) (long : longOnly R B) :
    nativeMixedShortΞ β J t a B r =
      ∑ F∈compatibleFamilies B r,∑ sig : ↥F→Bool,
        (∏ u : ↥F,nativeOneActivity β J t a B u.val (sig u))*
          ∑ E∈(unorderedPairs F).powerset,∏ e∈E,(nativePairOnFamily sig e-1) := by
  rw [native_mixed_partition_exact_colored_compatible_gas β J t a B r long]
  apply sum_congr rfl
  intro F h
  unfold compatibleColorPolynomial
  apply sum_congr rfl
  intro sig _
  rw [native_unordered_assignment_weight β J t a B ((mem_filter.mp h).2) sig,
      exact_native_unordered_mayer_graph_sum]

end
end C183Reach
