/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
import Mathlib.Algebra.BigOperators.Field
public import LeanPool.C183ConditionedIsing.Native.C183Exp.Pointed

/-! The finite pointed-partition recurrence with its exact binomial
label factor and native n! normalization. No formal or analytic
exponential identity is used in this file. -/

@[expose] public section

namespace C183Exp

attribute [local instance] quotientPartitionFintype finiteSetoidOfFiniteVertices
  setoidFintypeOfFiniteVertices
attribute [local instance 1100] outsideFintype rootBlockFintype
noncomputable section
universe u v

variable {V : Type u} {W : Type v} [Fintype V] [Fintype W]

open Classical Finset C183Dipole C183Coeff C183Rooted in
/-- Transport a partition of `V` to a partition of `W` along the bijection `e`. -/
def renameSetoid (e : V ≃ W) (P : Setoid V) : Setoid W :=
  Setoid.comap e.symm P

open Classical Finset C183Dipole C183Coeff C183Rooted in
/-- The equivalence of partition types induced by relabeling vertices with `e`. -/
def renamePartitionEquiv (e : V ≃ W) : Setoid V≃Setoid W where
  toFun := renameSetoid e
  invFun := renameSetoid e.symm
  left_inv P := by
    ext i j
    change P.r (e.symm (e i)) (e.symm (e j)) ↔ _
    rw [e.symm_apply_apply,e.symm_apply_apply]
  right_inv P := by
    ext i j
    change P.r (e (e.symm i)) (e (e.symm j)) ↔ _
    rw [e.apply_symm_apply,e.apply_symm_apply]

open Classical Finset C183Dipole C183Coeff C183Rooted in
/-- The bijection of blocks induced by relabeling the vertices of a partition. -/
def renameQuotientEquiv (e : V ≃ W) (P : Setoid V) : Quotient P≃Quotient (renameSetoid e P) :=
  Quotient.congr e (fun i j=>by
    change P.r i j ↔ P.r (e.symm (e i)) (e.symm (e j))
    rw [e.symm_apply_apply,e.symm_apply_apply])

open Classical Finset C183Dipole C183Coeff C183Rooted in
theorem rename_class_equiv_card (e : V ≃ W) (P : Setoid V) (c : Quotient P) :
    (classSites (renameSetoid e P) (renameQuotientEquiv e P c)).card=(classSites P c).card := by
  have h (x : V) :
      e x∈classSites (renameSetoid e P) (renameQuotientEquiv e P c) ↔ x∈classSites P c := by
    rw [in_class_sites_iff,in_class_sites_iff]
    change renameQuotientEquiv e P (Quotient.mk P x)=renameQuotientEquiv e P c ↔ _
    exact (renameQuotientEquiv e P).injective.eq_iff
  have img : (classSites P c).image e=
    classSites (renameSetoid e P) (renameQuotientEquiv e P c) := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [h]
    constructor
    · intro hy
      obtain ⟨z,hz,eq⟩ := mem_image.mp hy
      exact (e.injective eq) ▸ hz
    · intro hx
      exact mem_image.mpr ⟨x,hx,rfl⟩
  rw [←img,card_image_of_injOn e.injective.injOn]

open Classical Finset C183Dipole C183Coeff C183Rooted in
theorem renamed_weight_has_same_cardinal_factors (w : ℕ → ℝ) (e : V ≃ W) (P : Setoid V) :
    partitionWeight w (renameSetoid e P)=partitionWeight w P := by
  unfold partitionWeight
  rw [←(renameQuotientEquiv e P).prod_comp]
  apply prod_congr rfl
  intro c _
  rw [rename_class_equiv_card]

open Classical Finset C183Dipole C183Coeff C183Rooted in
theorem partition_total_invariant_under_renaming (w : ℕ → ℝ) (e : V ≃ W) :
    partitionTotal W w=partitionTotal V w := by
  unfold partitionTotal
  rw [←(renamePartitionEquiv e).sum_comp]
  apply sum_congr rfl
  intro P _
  exact renamed_weight_has_same_cardinal_factors w e P

open Classical Finset C183Dipole C183Coeff C183Rooted in
theorem outside_partition_cardinality (S : Finset V) :
    Fintype.card (Outside S)=Fintype.card V-S.card := by
  unfold Outside
  rw [Fintype.card_subtype_compl]
  simp

open Classical Finset C183Dipole C183Coeff C183Rooted in
/-- The labels in `Fin (n + 1)` available besides the distinguished label zero. -/
def nonrootBlockSubsets (n : ℕ) : Finset (Fin (n+1)) := univ.erase 0

open Classical Finset C183Dipole C183Coeff C183Rooted in
theorem nonroot_block_subsets_size (n : ℕ) : (nonrootBlockSubsets n).card=n := by
  unfold nonrootBlockSubsets
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  omega

open Classical Finset C183Dipole C183Coeff C183Rooted in
/-- Identify root blocks with subsets of the remaining labels by omitting or inserting zero. -/
def rootBlockEraseEquiv (n : ℕ) :
    ↥((nonrootBlockSubsets n).powerset)≃RootBlocks (0:Fin (n+1)) where
  toFun H := ⟨insert 0 H.val,mem_insert_self _ _⟩
  invFun S := ⟨S.val.erase 0,mem_powerset.mpr (by
    intro x hx
    exact mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_univ _⟩)⟩
  left_inv H := by
    apply Subtype.ext
    change (insert 0 H.val).erase 0=H.val
    rw [erase_insert (fun z=>(notMem_erase 0 univ) (mem_powerset.mp H.property z))]
  right_inv S := by
    apply Subtype.ext
    exact insert_erase S.property

open Classical Finset C183Dipole C183Coeff C183Rooted in
/-- The total weight of partitions on the `n` labeled vertices of `Fin n`. -/
def partitionCardinalTotal (w : ℕ → ℝ) (n : ℕ) : ℝ := partitionTotal (Fin n) w

open Classical Finset C183Dipole C183Coeff C183Rooted in
theorem exact_pointed_cardinal_recurrence (w : ℕ → ℝ) (n : ℕ) :
    partitionCardinalTotal w (n+1)=
      ∑ k∈range (n+1),(Nat.choose n k:ℝ)*w (k+1)*partitionCardinalTotal w (n-k) := by
  unfold partitionCardinalTotal
  rw [pointed_partition_total w (0:Fin (n+1))]
  rw [←(rootBlockEraseEquiv n).sum_comp
    (fun S=>w S.val.card*partitionTotal (Outside S.val) w)]
  let rem := nonrootBlockSubsets n
  have exactEach (T : ↥rem.powerset) :
      w (insert 0 T.val).card * partitionTotal (Outside (insert 0 T.val)) w =
        w (T.val.card+1)*partitionTotal (Fin (n-T.val.card)) w := by
    have no : (0:Fin (n+1))∉T.val :=
      fun h=>(notMem_erase 0 univ) (mem_powerset.mp T.property h)
    have e : Outside (insert 0 T.val)≃Fin (n-T.val.card) :=
      Fintype.equivOfCardEq (by
        rw [outside_partition_cardinality,Fintype.card_fin,Fintype.card_fin,
          card_insert_of_notMem no]
        omega)
    rw [card_insert_of_notMem no,←partition_total_invariant_under_renaming w e]
  change (∑ T : ↥rem.powerset,w (insert 0 T.val).card*partitionTotal (Outside (insert 0 T.val)) w)=_
  simp_rw [exactEach]
  rw [←sum_subtype rem.powerset (fun _=>Iff.rfl)
    (fun T=>w (T.card+1)*partitionTotal (Fin (n-T.card)) w)]
  symm
  have sz (T : Finset (Fin (n+1))) (h : T∈rem.powerset) : T.card∈range (n+1) := by
    have le := card_le_card (mem_powerset.mp h)
    rw [nonroot_block_subsets_size] at le
    exact mem_range.mpr (by omega)
  rw [←sum_fiberwise_of_maps_to (g:=Finset.card) sz
    (fun T=>w (T.card+1)*partitionTotal (Fin (n-T.card)) w)]
  apply sum_congr rfl
  intro k _
  have member (T : Finset (Fin (n+1))) (h : T∈rem.powerset.filter (fun S=>S.card=k)) :
      w (T.card+1)*partitionTotal (Fin (n-T.card)) w=w (k+1)*partitionTotal (Fin (n-k)) w :=
    congrArg (fun j=>w (j+1)*partitionTotal (Fin (n-j)) w) (mem_filter.mp h).2
  rw [sum_congr rfl member,←powersetCard_eq_filter, sum_const,card_powersetCard,
    nonroot_block_subsets_size,nsmul_eq_mul]
  ring

open Classical Finset C183Dipole C183Coeff C183Rooted in
/-- The total weight on `n` labeled vertices divided by `n!` for the exponential series. -/
def normalizedPartition (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  partitionCardinalTotal w n/(Nat.factorial n:ℝ)

open Classical Finset C183Dipole C183Coeff C183Rooted in
theorem exact_normalized_exponential_recurrence (w : ℕ → ℝ) (n : ℕ) :
    ((n+1:ℕ):ℝ)*normalizedPartition w (n+1)=
      ∑ k∈range (n+1), (w (k+1)/(Nat.factorial k:ℝ))*normalizedPartition w (n-k) := by
  unfold normalizedPartition
  have hN : (((n+1:ℕ):ℝ))≠0 := by positivity
  have hF (m : ℕ) : (Nat.factorial m:ℝ)≠0 := by positivity
  calc
    _=partitionCardinalTotal w (n+1)/(Nat.factorial n:ℝ) := by
      rw [Nat.factorial_succ,Nat.cast_mul]
      field_simp
    _=(∑ k∈range (n+1),
      (Nat.choose n k:ℝ)*w (k+1)*partitionCardinalTotal w (n-k))/(Nat.factorial n:ℝ) := by
      rw [exact_pointed_cardinal_recurrence]
    _=_ := by
      rw [sum_div]
      apply sum_congr rfl
      intro k hk
      have kn : k≤n := Nat.le_of_lt_succ (mem_range.mp hk)
      have h : (Nat.choose n k:ℝ)*(Nat.factorial k:ℝ)*(Nat.factorial (n-k):ℝ)=
        (Nat.factorial n:ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial kn
      have eq : (Nat.choose n k:ℝ)/(Nat.factorial n:ℝ)=
          1/(Nat.factorial k:ℝ)/(Nat.factorial (n-k):ℝ) := by
        field_simp
        exact h
      calc
        _=((Nat.choose n k:ℝ)/(Nat.factorial n:ℝ))*w (k+1)*partitionCardinalTotal w (n-k) := by ring
        _=_ := by rw [eq]; ring

variable {L : ℕ} [NeZero L]

open Classical Finset C183Dipole C183Coeff C183Rooted in
theorem native_exact_formal_derivative_coefficient (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R ≤ L) (n : ℕ) :
    ((n+1:ℕ):ℝ)*nativeSequenceCoefficient β J t a B r (n+1)=
      ∑ k∈range (n+1),
        (standardConnectedMass β J t a B r (k+1)/(Nat.factorial k:ℝ))*
          nativeSequenceCoefficient β J t a B r (n-k) := by
  let w := standardConnectedMass β J t a B r
  have exactn (k : ℕ) : nativeSequenceCoefficient β J t a B r k=normalizedPartition w k :=
    native_exact_partition_connected_cardinal_coefficient β J t a B r k
  simp_rw [exactn]
  exact exact_normalized_exponential_recurrence w n

open Classical Finset C183Dipole C183Coeff C183Rooted in
theorem native_Z_coefficient_finite_support (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R ≤ L) {n : ℕ} (high : Fintype.card (C183Walls.Grid L) < n) :
    nativeSequenceCoefficient β J t a B r n=0 := by
  rw [native_factorial_coefficient_exact]
  apply sum_eq_zero
  intro F h
  have e := (mem_filter.mp h).2
  have card : F.card≤Fintype.card (C183Walls.Grid L) := by
    simpa using card_le_card (subset_univ F)
  omega

end
end C183Exp
