/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Rooted.Reach
public import Mathlib.Order.Setoid.Basic

/-! The actual finite setoid partition split at one distinguished
index. Root blocks and complement partitions are independent, with
their literal block cardinalities preserved. -/

@[expose] public section

namespace C183Exp
noncomputable section
universe u

variable {V : Type u} [Fintype V]

open Classical Finset C183Coeff in
/-- Enumerate the equivalence classes of a partition of the finite vertex set. -/
@[instance_reducible] def quotientPartitionFintype (P : Setoid V) : Fintype (Quotient P) :=
  Fintype.ofFinite _

open Classical Finset C183Coeff in
omit [Fintype V] in
theorem finiteSetoidOfFiniteVertices [Finite V] : Finite (Setoid V) :=
  Finite.of_injective (fun P : Setoid V=>fun i j : V=>if P.r i j then true else false) (by
    intro P Q e
    ext i j
    have q := congrFun (congrFun e i) j
    constructor
    · intro p
      by_contra h
      simp [p,h] at q
    · intro p
      by_contra h
      simp [p,h] at q)

attribute [local instance] quotientPartitionFintype finiteSetoidOfFiniteVertices

open Classical Finset C183Coeff in
/-- Enumerate the setoids on a finite vertex set. -/
@[instance_reducible] def setoidFintypeOfFiniteVertices : Fintype (Setoid V) := Fintype.ofFinite _

open Classical Finset C183Coeff in
/-- The finite set of vertices in the equivalence class `c` of the partition `P`. -/
def classSites (P : Setoid V) (c : Quotient P) : Finset V :=
  univ.filter (fun v=>Quotient.mk P v=c)

open Classical Finset C183Coeff in
theorem in_class_sites_iff (P : Setoid V) (c : Quotient P) (v : V) :
    v∈classSites P c ↔ Quotient.mk P v=c := by
  simp [classSites]

open Classical Finset C183Coeff in
/-- The subtype of vertices outside the finite set `S`. -/
abbrev Outside (S : Finset V) := {v : V // v∉S}

open Classical Finset C183Coeff in
/-- Enumerate the vertices outside the finite set `S`. -/
@[instance_reducible] def outsideFintype (S : Finset V) : Fintype (Outside S) :=
  Fintype.ofFinite _

open Classical Finset C183Coeff in
/-- The finite subsets of vertices containing the distinguished vertex `root`. -/
abbrev RootBlocks (root : V) := {S : Finset V // root∈S}

open Classical Finset C183Coeff in
/-- Enumerate the finite subsets that contain the distinguished vertex `root`. -/
@[instance_reducible] def rootBlockFintype (root : V) : Fintype (RootBlocks root) :=
  Fintype.ofFinite _

attribute [local instance] setoidFintypeOfFiniteVertices
attribute [local instance 1100] outsideFintype rootBlockFintype

open Classical Finset C183Coeff in
/-- Tag every vertex in `S` by `none` and each other vertex by its class in `Q`. -/
def blockTag (S : Finset V) (Q : Setoid (Outside S)) (v : V) : Option (Quotient Q) :=
  if h : v∈S then none else some (Quotient.mk Q ⟨v,h⟩)

open Classical Finset C183Coeff in
/-- Form the partition with `S` as one block and the classes of `Q` as its other blocks. -/
def assemble (S : Finset V) (Q : Setoid (Outside S)) : Setoid V := Setoid.ker (blockTag S Q)

open Classical Finset C183Coeff in
omit [Fintype V] in
theorem tag_inside_iff (S : Finset V) (Q : Setoid (Outside S)) (v : V) :
    blockTag S Q v=none ↔ v∈S := by
  by_cases h : v∈S <;> simp [blockTag,h]

open Classical Finset C183Coeff in
theorem assembled_root_block (S : Finset V) (Q : Setoid (Outside S)) {root : V} (hr : root ∈ S) :
    classSites (assemble S Q) (Quotient.mk _ root)=S := by
  ext v
  rw [in_class_sites_iff]
  constructor
  · intro h
    have eq : blockTag S Q v=blockTag S Q root := Quotient.exact h
    rw [(tag_inside_iff _ _ _).mpr hr] at eq
    exact (tag_inside_iff _ _ _).mp eq
  · intro hv
    apply Quotient.sound
    change blockTag S Q v=blockTag S Q root
    rw [(tag_inside_iff _ _ _).mpr hr,(tag_inside_iff _ _ _).mpr hv]

open Classical Finset C183Coeff in
omit [Fintype V] in
theorem assembled_relation_outside (S : Finset V) (Q : Setoid (Outside S))
    (a b : Outside S) : (assemble S Q).r a.val b.val ↔ Q.r a b := by
  change (blockTag S Q a.val=blockTag S Q b.val) ↔ _
  simp only [blockTag,dite_eq_right a.property,dite_eq_right b.property,Option.some.injEq]
  exact ⟨Quotient.exact,Quotient.sound⟩

open Classical Finset C183Coeff in
/-- A root block together with a partition of the vertices outside that block. -/
abbrev PointedPartition (root : V) := Σ S : RootBlocks root,Setoid (Outside S.val)

open Classical Finset C183Coeff in
/-- Assemble a vertex partition from the data of its root block and complementary partition. -/
def pointedAssemble (root : V) (code : PointedPartition root) : Setoid V :=
  assemble code.1.val code.2

open Classical Finset C183Coeff in
omit [Fintype V] in
theorem pointed_assemble_bijective [Finite V] (root : V) :
    Function.Bijective (pointedAssemble root) := by
  let : Fintype V := Fintype.ofFinite V
  constructor
  · rintro ⟨S,Q⟩ ⟨T,P⟩ eq
    have same : S=T := by
      apply Subtype.ext
      exact (assembled_root_block S.val Q S.property).symm.trans
        ((congrArg (fun U : Setoid V=>classSites U (Quotient.mk U root)) eq).trans
          (assembled_root_block T.val P T.property))
    subst T
    have e : Q=P := by
      ext i j
      have rel := congrArg (fun U : Setoid V=>U.r i.val j.val) eq
      change (assemble S.val Q).r i.val j.val=(assemble S.val P).r i.val j.val at rel
      rw [propext (assembled_relation_outside S.val Q i j),
          propext (assembled_relation_outside S.val P i j)] at rel
      exact Iff.of_eq rel
    subst P
    rfl
  · intro P
    let S := classSites P (Quotient.mk P root)
    have rootS : root∈S := (in_class_sites_iff _ _ _).mpr rfl
    let Q : Setoid (Outside S) := Setoid.comap Subtype.val P
    refine ⟨⟨⟨S,rootS⟩,Q⟩,?_⟩
    ext i j
    change (assemble S Q).r i j ↔ P.r i j
    by_cases hi : i∈S
    · by_cases hj : j∈S
      · have e := ((in_class_sites_iff _ _ _).mp hi).trans
          ((in_class_sites_iff _ _ _).mp hj).symm
        have r : P.r i j := Quotient.exact e
        change (blockTag S Q i=blockTag S Q j) ↔ _
        rw [(tag_inside_iff _ _ _).mpr hi,(tag_inside_iff _ _ _).mpr hj]
        exact ⟨fun _=>r,fun _=>rfl⟩
      · change (blockTag S Q i=blockTag S Q j) ↔ _
        rw [(tag_inside_iff _ _ _).mpr hi]
        constructor
        · intro e
          exact (hj ((tag_inside_iff _ _ _).mp e.symm)).elim
        · intro p
          exact (hj ((in_class_sites_iff _ _ _).mpr
            ((Quotient.sound p).symm.trans ((in_class_sites_iff _ _ _).mp hi)))).elim
    · by_cases hj : j∈S
      · change (blockTag S Q i=blockTag S Q j) ↔ _
        rw [(tag_inside_iff _ _ _).mpr hj]
        constructor
        · intro e
          exact (hi ((tag_inside_iff _ _ _).mp e)).elim
        · intro p
          exact (hi ((in_class_sites_iff _ _ _).mpr
            ((Quotient.sound p).trans ((in_class_sites_iff _ _ _).mp hj)))).elim
      · exact assembled_relation_outside S Q ⟨i,hi⟩ ⟨j,hj⟩

open Classical Finset C183Coeff in
/-- The equivalence between partitions and their decomposition at the distinguished vertex. -/
def pointedPartitionEquiv (root : V) : PointedPartition root ≃ Setoid V :=
  Equiv.ofBijective (pointedAssemble root) (pointed_assemble_bijective root)

open Classical Finset C183Coeff in
omit [Fintype V] in
theorem blockTag_surjective {S : Finset V} (Q : Setoid (Outside S))
    (root : V) (hr : root ∈ S) : Function.Surjective (blockTag S Q) := by
  intro v
  cases v with
  | none => exact ⟨root,(tag_inside_iff _ _ _).mpr hr⟩
  | some q =>
    obtain ⟨u,eq⟩ := Quotient.exists_rep q
    refine ⟨u.val,?_⟩
    rw [blockTag,dite_eq_right u.property]
    exact congrArg some eq

open Classical Finset C183Coeff in
/-- Identify the assembled blocks with the blocks of `Q` and one extra root block. -/
def assembledQuotientEquiv {S : Finset V} (Q : Setoid (Outside S)) (root : V) (hr : root ∈ S) :
    Quotient (assemble S Q)≃Option (Quotient Q) :=
  Setoid.quotientKerEquivOfSurjective (blockTag S Q) (blockTag_surjective Q root hr)

open Classical Finset C183Coeff in
omit [Fintype V] in
theorem assembled_quotient_map_mk {S : Finset V} (Q : Setoid (Outside S)) (root : V) (hr : root ∈ S)
    (v : V) :
    assembledQuotientEquiv Q root hr (Quotient.mk _ v)=blockTag S Q v := rfl

open Classical Finset C183Coeff in
theorem assembled_outside_class_card {S : Finset V} (Q : Setoid (Outside S))
    (root : V) (hr : root ∈ S) (c : Quotient Q) :
    (classSites (assemble S Q) ((assembledQuotientEquiv Q root hr).symm (some c))).card =
      (classSites Q c).card := by
  let T := classSites (assemble S Q) ((assembledQuotientEquiv Q root hr).symm (some c))
  let U := classSites Q c
  have trace (v : V) : v∈T ↔ blockTag S Q v=some c := by
    change v∈classSites _ _ ↔ _
    rw [in_class_sites_iff]
    constructor
    · intro eq
      have h := congrArg (assembledQuotientEquiv Q root hr) eq
      rwa [assembled_quotient_map_mk,Equiv.apply_symm_apply] at h
    · intro eq
      apply (assembledQuotientEquiv Q root hr).injective
      rw [assembled_quotient_map_mk,Equiv.apply_symm_apply,eq]
  have out (v : ↥T) : v.val∉S := by
    intro h
    have e := (trace _).mp v.property
    rw [(tag_inside_iff _ _ _).mpr h] at e
    nomatch e
  have eqv : ↥T≃↥U := by
    refine ⟨fun v=>⟨⟨v.val,out v⟩,?_⟩,fun u=>⟨u.val.val,?_⟩,?_,?_⟩
    · have e := (trace _).mp v.property
      rw [blockTag,dite_eq_right (out v)] at e
      exact (in_class_sites_iff _ _ _).mpr (Option.some.inj e)
    · apply (trace _).mpr
      rw [blockTag,dite_eq_right u.val.property]
      exact congrArg some ((in_class_sites_iff _ _ _).mp u.property)
    · intro v
      exact Subtype.ext rfl
    · intro u
      exact Subtype.ext (Subtype.ext rfl)
  simpa only [Fintype.card_coe] using Fintype.card_congr eqv

open Classical Finset C183Coeff in
/-- The weight of a partition obtained by applying `w` to each block size and multiplying. -/
def partitionWeight (w : ℕ → ℝ) (P : Setoid V) : ℝ :=
  ∏ c : Quotient P,w (classSites P c).card

open Classical Finset C183Coeff in
/-- The sum of block-size weights over all partitions of the finite vertex type `V`. -/
def partitionTotal (V : Type u) [Fintype V] (w : ℕ → ℝ) : ℝ :=
  ∑ P : Setoid V,partitionWeight w P

open Classical Finset C183Coeff in
theorem assembled_partition_weight (w : ℕ → ℝ) {S : Finset V} (Q : Setoid (Outside S))
    (root : V) (hr : root ∈ S) :
    partitionWeight w (assemble S Q)=w S.card*partitionWeight w Q := by
  let e := (assembledQuotientEquiv Q root hr).symm
  unfold partitionWeight
  rw [←e.prod_comp (fun c=>w (classSites (assemble S Q) c).card),Fintype.prod_option]
  have rootq : e none=Quotient.mk _ root := by
    apply (assembledQuotientEquiv Q root hr).injective
    change (assembledQuotientEquiv Q root hr) ((assembledQuotientEquiv Q root hr).symm none)=_
    rw [Equiv.apply_symm_apply,assembled_quotient_map_mk,(tag_inside_iff _ _ _).mpr hr]
  rw [rootq,assembled_root_block _ _ hr]
  congr 1
  apply prod_congr rfl
  intro c _
  exact congrArg w (assembled_outside_class_card Q root hr c)

open Classical Finset C183Coeff in
theorem pointed_partition_total (w : ℕ → ℝ) (root : V) :
    partitionTotal V w=
      ∑ S : RootBlocks root,w S.val.card*partitionTotal (Outside S.val) w := by
  unfold partitionTotal
  rw [←(pointedPartitionEquiv root).sum_comp (partitionWeight w)]
  change (∑ c : PointedPartition root,partitionWeight w (assemble c.1.val c.2))=_
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro S _
  simp_rw [assembled_partition_weight w _ root S.property,mul_sum]

end
end C183Exp
