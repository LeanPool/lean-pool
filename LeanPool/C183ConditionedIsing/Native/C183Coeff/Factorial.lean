/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Coeff.Atoms

/-! Exact unrestricted finite ordered sequence partition coefficients.
Every actual admissible colored family of size n contributes n!
enumerations. Any bad ordered sequence contributes exactly zero. -/

@[expose] public section

namespace C183Coeff
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183Reach C183X in
open C183Dipole in
theorem ordered_enumeration_keeps_weight (β J t : ℝ) (a : Mark L)
    {B : Mark L} {R : ℕ} {r : R ≤ L} {n : ℕ} (c : OrderedCode B r n) :
    sequenceWeight β J t a (sequenceOfCode c)=
      ∏ u : ↥c.1.val,pocketColored β J t a B c.1.val u.val (c.2.2 u) := by
  rcases c with ⟨F,e,σ⟩
  have canon := F.property.1
  symm
  simp_rw [ordered_occurrence_factor β J t a B F.val σ,prod_mul_distrib]
  change (∏ u : ↥F.val,nativeOneActivity β J t a B u.val (σ u))*
    (∏ u : ↥F.val,∏ v : ↥F.val,if u≠v then orderedColorFactor v.val u.val (σ u) else 1)=
    (∏ i : Fin n,nativeOneActivity β J t a B (e i).val (σ (e i)))*
      (∏ i : Fin n,∏ j : Fin n,if i<j then
        physicalPairFactor (e i).val (e j).val (σ (e i)) (σ (e j)) else 1)
  rw [←e.prod_comp (fun u=>nativeOneActivity β J t a B u.val (σ u))]
  congr 1
  calc
    _=∏ i : Fin n,∏ v : ↥F.val,if e i≠v then orderedColorFactor v.val (e i).val (σ (e i)) else 1 :=
      (e.prod_comp _).symm
    _=∏ i : Fin n,∏ j : Fin n,if i≠j then orderedColorFactor (e j).val (e i).val (σ (e i)) else
      1 := by
      apply prod_congr rfl
      intro i _
      rw [←e.prod_comp (fun v=>if e i≠v then orderedColorFactor v.val (e i).val (σ (e i)) else 1)]
      apply prod_congr rfl
      intro j _
      by_cases ne : i=j
      · subst j
        simp
      · have en : e i≠e j := fun q=>ne (e.injective q)
        simp [en,ne]
    _=∏ i : Fin n,∏ j : Fin n,if i<j then
        orderedColorFactor (e j).val (e i).val (σ (e i))*
          orderedColorFactor (e i).val (e j).val (σ (e j)) else 1 :=
      double_ordered_to_one_pair id Function.injective_id _
    _=_ := by
      apply prod_congr rfl
      intro i _
      apply prod_congr rfl
      intro j _
      by_cases lt : i<j
      · have ne : (e i).val≠(e j).val := fun q=> (ne_of_lt lt) (e.injective (Subtype.ext q))
        have sep := canon.separatedPair _ (e i).property _ (e j).property ne
        simp [lt,physicalPairFactor,sep,mul_comm]
      · simp [lt]

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183Reach C183X in
open C183Dipole in
theorem total_sequence_restricts_to_nonzero_label_domain (β J t : ℝ) (a : Mark L)
    (B : Mark L) {R : ℕ} (r : R ≤ L) (n : ℕ) :
    (∑ xs : AtomSequence B r n,sequenceWeight β J t a xs)=
      ∑ xs : {xs : AtomSequence B r n // sequenceGood xs},sequenceWeight β J t a xs.val := by
  rw [←sum_subtype (univ.filter sequenceGood) (fun _=>by simp)
    (fun xs : AtomSequence B r n=>sequenceWeight β J t a xs),sum_filter]
  apply sum_congr rfl
  intro xs _
  by_cases q : sequenceGood xs
  · simp [q]
  · simp [q,sequence_bad_weight_zero β J t a q]

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183Reach C183X in
open C183Dipole in
theorem ordered_family_factor (B : Mark L) {R : ℕ} {r : R ≤ L} {n : ℕ} (F : FamilyAtLength B r n) :
    Fintype.card (Fin n≃↥F.val)=Nat.factorial n := by
  let e : Fin n≃↥F.val := Fintype.equivOfCardEq (by simp [F.property.2])
  rw [Fintype.card_equiv e,Fintype.card_fin]

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183Reach C183X in
open C183Dipole in
/-- Sum of native sequence weights divided by the sequence length factorial. -/
def nativeSequenceCoefficient (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R ≤ L) (n : ℕ) : ℝ :=
  (∑ xs : AtomSequence B r n,sequenceWeight β J t a xs)/(Nat.factorial n:ℝ)

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183Reach C183X in
open C183Dipole in
theorem native_factorial_coefficient_exact (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R ≤ L) (n : ℕ) :
    nativeSequenceCoefficient β J t a B r n =
      ∑ F∈(compatibleFamilies B r).filter
        (fun F=>F.card=n),compatibleColorPolynomial β J t a B F := by
  unfold nativeSequenceCoefficient
  rw [total_sequence_restricts_to_nonzero_label_domain β J t a B r n]
  rw [←(orderedCodeEquiv (B:=B) r n).sum_comp (fun xs=>sequenceWeight β J t a xs.val)]
  change (∑ c : OrderedCode B r n,sequenceWeight β J t a (sequenceOfCode c))/(Nat.factorial n:ℝ)=_
  simp_rw [ordered_enumeration_keeps_weight]
  rw [Fintype.sum_sigma]
  have fiber (F : FamilyAtLength B r n) :
      (∑ xy : (Fin n≃↥F.val)×(↥F.val→Bool),
        ∏ u : ↥F.val,pocketColored β J t a B F.val u.val (xy.2 u))=
        (Nat.factorial n:ℝ)*compatibleColorPolynomial β J t a B F.val := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,ordered_family_factor,nsmul_eq_mul,compatibleColorPolynomial]
  simp_rw [fiber,←mul_sum]
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast (Nat.factorial_pos n).ne')]
  symm
  apply sum_subtype
  intro F
  simp [compatibleFamilies]

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183Reach C183X in
open C183Dipole in
theorem original_partition_as_unrestricted_factorial_labels (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R ≤ L) (long : longOnly R B) :
    nativeMixedShortΞ β J t a B r =
      ∑ n∈range (Fintype.card (Grid L)+1),nativeSequenceCoefficient β J t a B r n := by
  rw [native_mixed_partition_exact_colored_compatible_gas β J t a B r long]
  simp_rw [native_factorial_coefficient_exact]
  symm
  apply sum_fiberwise_of_maps_to
  intro F _
  apply mem_range.mpr
  have le : F.card≤Fintype.card (Grid L) := by simpa using (card_le_card (Finset.subset_univ F))
  omega

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183Reach C183X in
open C183Dipole in
/-- All pairs of distinct indices with the smaller index first. -/
def indexEdges (n : ℕ) : Finset (Fin n×Fin n) := univ.filter (fun e=>e.1<e.2)

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183Reach C183X in
open C183Dipole in
/-- The pair factor of the atoms at the edge endpoints, minus one. -/
def nativeEdgeMayer {B : Mark L} {R : ℕ} {r : R ≤ L} {n : ℕ}
    (xs : AtomSequence B r n) (e : Fin n × Fin n) : ℝ :=
  atomPair (xs e.1) (xs e.2)-1

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183Reach C183X in
open C183Dipole in
theorem atom_label_graph_expansion (β J t : ℝ) (a : Mark L) {B : Mark L}
    {R : ℕ} {r : R ≤ L} {n : ℕ} (xs : AtomSequence B r n) :
    sequenceWeight β J t a xs=
      (∏ i,nativeOneActivity β J t a B (xs i).val.1 (xs i).val.2)*
        ∑ E∈(indexEdges n).powerset,∏ e∈E,nativeEdgeMayer xs e := by
  unfold sequenceWeight
  congr 1
  have product : (∏ e∈indexEdges n,atomPair (xs e.1) (xs e.2))=
      ∑ E∈(indexEdges n).powerset,∏ e∈E,nativeEdgeMayer xs e := by
    rw [←Finset.prod_one_add]
    apply prod_congr rfl
    intro e _
    unfold nativeEdgeMayer
    ring
  rw [←product]
  unfold indexEdges
  rw [prod_filter,←univ_product_univ,Finset.prod_product]

end
end C183Coeff
