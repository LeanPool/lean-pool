/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Tauto
public import LeanPool.RelationalDependencies.Armstrong

/-!
# Functional and multivalued dependencies together

Over a finite type of attributes `U`, a relation satisfies the multivalued dependency `X ↠ Y` when
two of its tuples that agree on `X` can be recombined: the relation contains the tuple equal to the
first on `Y` and to the second elsewhere (`SatMulti`). `Entails` uses a presentation of the
rules of Beeri, Fagin and Howard with same-set functional augmentation and multivalued
complementation relative to the whole attribute universe. Multivalued reflexivity follows
from functional reflexivity and replication.

## Main statements

* `satMulti_iff_lossless`: `X ↠ Y` holds exactly when the relation is recovered from its
  projections on `X ∪ Y` and `X ∪ Yᶜ` (Fagin).
* `lossless_of_sat`: in particular when `X → Y` holds (Heath).
* `satisfies_of_entails`: the rules are sound.
* `entails_of_satisfies`: they are complete.
* `entails_iff_satisfies`: the two together.

## The proof of completeness

Fix `X`. The sets `Y` with `X ↠ Y` derived form a Boolean algebra of subsets of `U`. Two attributes
are linked when no set of this algebra separates them (`Linked`); the classes are the dependency
basis of `X`. The counterexample `model D X` consists of all the tuples with values in `Prop` that
are true on the closure of `X` and constant on every class.

## References

* C. Beeri, R. Fagin, J. H. Howard, *A complete axiomatization for functional and multivalued
  dependencies in database relations*, Proc. 1977 ACM SIGMOD, 47–61, doi:10.1145/509404.509414.
* R. Fagin, *Multivalued dependencies and a new normal form for relational databases*, ACM TODS
  2 (1977), 262–278, doi:10.1145/320557.320571.
-/

@[expose] public section

namespace LeanPool.RelationalDependencies

variable {U V : Type*} [Fintype U] [DecidableEq U]

/-- A relation satisfies `X ↠ Y` when, for two of its tuples that agree on `X`, it contains the
tuple equal to the first on `Y` and to the second outside `Y`. -/
def SatMulti (T : Set (U → V)) (X Y : Finset U) : Prop :=
  ∀ t ∈ T, ∀ s ∈ T, Agree X t s → ∃ w ∈ T, Agree Y w t ∧ Agree Yᶜ w s

/-- **Fagin's theorem** for any finite set of attributes: `X ↠ Y` holds exactly when the relation is
recovered from its projections on `X ∪ Y` and `X ∪ Yᶜ`. -/
theorem satMulti_iff_lossless {T : Set (U → V)} {X Y : Finset U} :
    SatMulti T X Y ↔ Lossless T Finset.univ [X ∪ Y, X ∪ Yᶜ] := by
  constructor
  · intro h t ht
    obtain ⟨u, hu, htu⟩ := ht (X ∪ Y) (by simp)
    obtain ⟨v, hv, htv⟩ := ht (X ∪ Yᶜ) (by simp)
    obtain ⟨w, hw, hwu, hwv⟩ := h u hu v hv fun a ha ↦
      (htu a (Finset.mem_union_left _ ha)).symm.trans (htv a (Finset.mem_union_left _ ha))
    refine ⟨w, hw, fun a _ ↦ ?_⟩
    by_cases ha : a ∈ Y
    · exact (htu a (Finset.mem_union_right _ ha)).trans (hwu a ha).symm
    · have ha' : a ∈ Yᶜ := Finset.mem_compl.2 ha
      exact (htv a (Finset.mem_union_right _ ha')).trans (hwv a ha').symm
  · intro h t ht s hs hts
    obtain ⟨w, hw, hmix⟩ := h (fun a ↦ if a ∈ Y then t a else s a) (by
      intro A hA
      rcases List.mem_pair.1 hA with rfl | rfl
      · refine ⟨t, ht, fun a ha ↦ ?_⟩
        by_cases haY : a ∈ Y
        · simp [haY]
        · simpa [haY] using (hts a ((Finset.mem_union.1 ha).resolve_right haY)).symm
      · refine ⟨s, hs, fun a ha ↦ ?_⟩
        by_cases haY : a ∈ Y
        · simpa [haY] using hts a ((Finset.mem_union.1 ha).resolve_right (by simpa using haY))
        · simp [haY])
    refine ⟨w, hw, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · simpa [ha] using (hmix a (Finset.mem_univ a)).symm
    · simpa [Finset.mem_compl.1 ha] using (hmix a (Finset.mem_univ a)).symm

/-- A functional dependency `X → Y` or a multivalued dependency `X ↠ Y`. -/
inductive Dependency (U : Type*)
  | functional (X Y : Finset U)
  | multivalued (X Y : Finset U)

/-- A relation satisfies a dependency of either kind. -/
def Satisfies (T : Set (U → V)) : Dependency U → Prop
  | .functional X Y => Sat T X Y
  | .multivalued X Y => SatMulti T X Y

open Dependency

/-- A presentation of the Beeri–Fagin–Howard rules with same-set functional augmentation and
whole-universe multivalued complementation. Functional reflexivity followed by replication
gives multivalued reflexivity. -/
inductive Entails (D : Set (Dependency U)) : Dependency U → Prop
  | mem {d : Dependency U} : d ∈ D → Entails D d
  | refl {X Y : Finset U} : Y ⊆ X → Entails D (functional X Y)
  | augment {X Y : Finset U} (Z : Finset U) :
      Entails D (functional X Y) → Entails D (functional (X ∪ Z) (Y ∪ Z))
  | trans {X Y Z : Finset U} :
      Entails D (functional X Y) → Entails D (functional Y Z) → Entails D (functional X Z)
  | compl {X Y : Finset U} : Entails D (multivalued X Y) → Entails D (multivalued X Yᶜ)
  | multiAugment {X Y Z W : Finset U} :
      Z ⊆ W → Entails D (multivalued X Y) → Entails D (multivalued (X ∪ W) (Y ∪ Z))
  | multiTrans {X Y Z : Finset U} :
      Entails D (multivalued X Y) → Entails D (multivalued Y Z) → Entails D (multivalued X (Z \ Y))
  | ofFunctional {X Y : Finset U} : Entails D (functional X Y) → Entails D (multivalued X Y)
  | coalesce {X Y Z W : Finset U} :
      Entails D (multivalued X Z) → Entails D (functional Y W) → W ⊆ Z → Disjoint Y Z →
        Entails D (functional X W)

/-! ## Soundness -/

theorem SatMulti.compl {T : Set (U → V)} {X Y : Finset U} (h : SatMulti T X Y) :
    SatMulti T X Yᶜ := by
  intro t ht s hs hts
  obtain ⟨w, hw, hws, hwt⟩ := h s hs t ht fun a ha ↦ (hts a ha).symm
  exact ⟨w, hw, hwt, by rwa [compl_compl]⟩

theorem SatMulti.augment {T : Set (U → V)} {X Y Z W : Finset U} (hZW : Z ⊆ W)
    (h : SatMulti T X Y) : SatMulti T (X ∪ W) (Y ∪ Z) := by
  intro t ht s hs hts
  obtain ⟨w, hw, hwt, hws⟩ := h t ht s hs fun a ha ↦ hts a (Finset.mem_union_left _ ha)
  refine ⟨w, hw, fun a ha ↦ ?_, fun a ha ↦ hws a ?_⟩
  · by_cases haY : a ∈ Y
    · exact hwt a haY
    · have haZ : a ∈ Z := (Finset.mem_union.1 ha).resolve_left haY
      exact (hws a (Finset.mem_compl.2 haY)).trans
        (hts a (Finset.mem_union_right _ (hZW haZ))).symm
  · exact Finset.mem_compl.2 fun haY ↦
      Finset.mem_compl.1 ha (Finset.mem_union_left _ haY)

theorem SatMulti.trans {T : Set (U → V)} {X Y Z : Finset U} (h₁ : SatMulti T X Y)
    (h₂ : SatMulti T Y Z) : SatMulti T X (Z \ Y) := by
  intro t ht s hs hts
  -- `v` is `s` on `Y` and `t` elsewhere; recombining `v` and `s` along `Z` gives the tuple.
  obtain ⟨v, hv, hvs, hvt⟩ := h₁ s hs t ht fun a ha ↦ (hts a ha).symm
  obtain ⟨w, hw, hwv, hws⟩ := h₂ v hv s hs hvs
  refine ⟨w, hw, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨haZ, haY⟩ := Finset.mem_sdiff.1 ha
    exact (hwv a haZ).trans (hvt a (Finset.mem_compl.2 haY))
  · by_cases haZ : a ∈ Z
    · have haY : a ∈ Y := by
        by_contra haY
        exact Finset.mem_compl.1 ha (Finset.mem_sdiff.2 ⟨haZ, haY⟩)
      exact (hwv a haZ).trans (hvs a haY)
    · exact hws a (Finset.mem_compl.2 haZ)

theorem Sat.satMulti {T : Set (U → V)} {X Y : Finset U} (h : Sat T X Y) : SatMulti T X Y :=
  fun t ht s hs hts ↦ ⟨s, hs, fun a ha ↦ (h t ht s hs hts a ha).symm, fun _ _ ↦ rfl⟩

/-- **Heath's theorem** for any finite set of attributes: if `X → Y` holds, the relation is
recovered from its projections on `X ∪ Y` and `X ∪ Yᶜ`. -/
theorem lossless_of_sat {T : Set (U → V)} {X Y : Finset U} (h : Sat T X Y) :
    Lossless T Finset.univ [X ∪ Y, X ∪ Yᶜ] :=
  satMulti_iff_lossless.1 h.satMulti

/-- The relation of all tuples satisfies every multivalued dependency. -/
theorem satMulti_univ (X Y : Finset U) : SatMulti (Set.univ : Set (U → V)) X Y := by
  intro t _ s _ _
  exact ⟨fun a ↦ if a ∈ Y then t a else s a, Set.mem_univ _, fun a ha ↦ by simp [ha],
    fun a ha ↦ by simp [Finset.mem_compl.1 ha]⟩

/-- A multivalued dependency does not imply the functional one: with two attributes and all tuples
of truth values, `∅ ↠ {true}` holds and `∅ → {true}` does not. -/
theorem exists_satMulti_not_sat :
    ∃ T : Set (Bool → Bool), SatMulti T ∅ {true} ∧ ¬ Sat T ∅ {true} := by
  refine ⟨Set.univ, satMulti_univ _ _, fun h ↦ ?_⟩
  have h' := h (fun _ ↦ true) (Set.mem_univ _) (fun _ ↦ false) (Set.mem_univ _)
    (fun a ha ↦ absurd ha (Finset.notMem_empty a)) true (Finset.mem_singleton_self true)
  exact Bool.false_ne_true h'.symm

theorem SatMulti.coalesce {T : Set (U → V)} {X Y Z W : Finset U} (h₁ : SatMulti T X Z)
    (h₂ : Sat T Y W) (hWZ : W ⊆ Z) (hYZ : Disjoint Y Z) : Sat T X W := by
  intro t ht s hs hts a ha
  obtain ⟨w, hw, hwt, hws⟩ := h₁ t ht s hs hts
  have hagree : Agree Y w s := fun b hb ↦
    hws b (Finset.mem_compl.2 (Finset.disjoint_left.1 hYZ hb))
  exact (hwt a (hWZ ha)).symm.trans (h₂ w hw s hs hagree a ha)

/-- **Soundness.** A relation that satisfies `D` satisfies everything the rules derive from `D`. -/
theorem satisfies_of_entails {D : Set (Dependency U)} {T : Set (U → V)}
    (hT : ∀ d ∈ D, Satisfies T d) {d : Dependency U} (h : Entails D d) : Satisfies T d := by
  induction h with
  | mem hd => exact hT _ hd
  | refl hYX => exact sat_refl T hYX
  | augment Z _ ih => exact Sat.augment Z ih
  | trans _ _ ih₁ ih₂ => exact Sat.trans ih₁ ih₂
  | compl _ ih => exact SatMulti.compl ih
  | multiAugment hZW _ ih => exact SatMulti.augment hZW ih
  | multiTrans _ _ ih₁ ih₂ => exact SatMulti.trans ih₁ ih₂
  | ofFunctional _ ih => exact Sat.satMulti ih
  | coalesce _ _ hWZ hYZ ih₁ ih₂ => exact SatMulti.coalesce ih₁ ih₂ hWZ hYZ

/-! ## Derived rules -/

variable {D : Set (Dependency U)} {X Y Z : Finset U}

private theorem entails_of_derives_of_premises {F : Set (Finset U × Finset U)}
    (premises : ∀ p ∈ F, Entails D (functional p.1 p.2)) (h : Derives F X Y) :
    Entails D (functional X Y) := by
  induction h with
  | mem hp => exact premises _ hp
  | refl hYX => exact .refl hYX
  | augment Z _ ih => exact .augment Z ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Armstrong's rules are among the rules: what they derive from the functional dependencies of `D`
is derived here. -/
theorem Entails.of_derives (h : Derives {p | functional p.1 p.2 ∈ D} X Y) :
    Entails D (functional X Y) :=
  entails_of_derives_of_premises (fun _ hp ↦ .mem hp) h

/-- Functional dependencies derived by the rules are closed under Armstrong's rules. -/
theorem derives_iff_entails :
    Derives {p | Entails D (functional p.1 p.2)} X Y ↔ Entails D (functional X Y) :=
  ⟨entails_of_derives_of_premises (fun _ hp ↦ hp), fun h ↦ .mem h⟩

theorem Entails.multi_union (hY : Entails D (multivalued X Y)) (hZ : Entails D (multivalued X Z)) :
    Entails D (multivalued X (Y ∪ Z)) := by
  have h₁ : Entails D (multivalued X (Y ∪ X)) := by
    simpa using hY.multiAugment (Finset.Subset.refl X)
  have h₂ : Entails D (multivalued (Y ∪ X) (Z ∪ Y)ᶜ) := by
    have h := (hZ.multiAugment (W := Y ∪ X) (Z := Y) Finset.subset_union_left).compl
    rwa [Finset.union_eq_right.2 Finset.subset_union_right] at h
  have h₃ := ((h₁.multiTrans h₂).multiAugment (W := X) (Z := X \ (Y ∪ Z))
    Finset.sdiff_subset).compl
  rw [Finset.union_self] at h₃
  convert h₃ using 2
  ext a
  simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_sdiff]
  tauto

theorem Entails.multi_inter (hY : Entails D (multivalued X Y)) (hZ : Entails D (multivalued X Z)) :
    Entails D (multivalued X (Y ∩ Z)) := by
  have h := (hY.compl.multi_union hZ.compl).compl
  rwa [Finset.compl_union, compl_compl, compl_compl] at h

theorem Entails.multi_empty : Entails D (multivalued X ∅) :=
  .ofFunctional (.refl (Finset.empty_subset X))

theorem Entails.multi_of_forall (h : ∀ a ∈ Y, ∃ A ⊆ Y, a ∈ A ∧ Entails D (multivalued X A)) :
    Entails D (multivalued X Y) := by
  choose! A hAY haA hA using h
  have hbig : ∀ S ⊆ Y, Entails D (multivalued X (S.biUnion A)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun _ ↦ by simpa using Entails.multi_empty
    | insert a S _ ih =>
      intro hS
      rw [Finset.biUnion_insert]
      exact (hA a (hS (Finset.mem_insert_self a S))).multi_union
        (ih ((Finset.subset_insert a S).trans hS))
  have hY : Y.biUnion A = Y :=
    Finset.Subset.antisymm (Finset.biUnion_subset.2 hAY)
      fun a ha ↦ Finset.mem_biUnion.2 ⟨a, ha, haA a ha⟩
  exact hY ▸ hbig Y (Finset.Subset.refl Y)

/-! ## The dependency basis -/

/-- Two attributes are linked when no `Y` with `X ↠ Y` derived separates them. -/
def Linked (D : Set (Dependency U)) (X : Finset U) (a b : U) : Prop :=
  ∀ Y, Entails D (multivalued X Y) → (a ∈ Y ↔ b ∈ Y)

theorem Linked.symm {a b : U} (h : Linked D X a b) : Linked D X b a :=
  fun Y hY ↦ (h Y hY).symm

theorem Linked.trans {a b c : U} (h₁ : Linked D X a b) (h₂ : Linked D X b c) : Linked D X a c :=
  fun Y hY ↦ (h₁ Y hY).trans (h₂ Y hY)

open Classical in
/-- The class of `a` in the dependency basis of `X`. -/
noncomputable def basisBlock (D : Set (Dependency U)) (X : Finset U) (a : U) : Finset U :=
  Finset.univ.filter fun b ↦ Linked D X a b

theorem mem_basisBlock {a b : U} : b ∈ basisBlock D X a ↔ Linked D X a b := by
  simp [basisBlock]

theorem self_mem_basisBlock (a : U) : a ∈ basisBlock D X a :=
  mem_basisBlock.2 fun _ _ ↦ Iff.rfl

/-- Every class of the dependency basis is itself a right side: `X ↠ basisBlock D X a`. -/
theorem entails_basisBlock (D : Set (Dependency U)) (X : Finset U) (a : U) :
    Entails D (multivalued X (basisBlock D X a)) := by
  -- The complement is a union of sets that avoid `a`, one for each attribute not linked to `a`.
  have h : Entails D (multivalued X (basisBlock D X a)ᶜ) := by
    refine Entails.multi_of_forall fun b hb ↦ ?_
    have hab : ¬ Linked D X a b := fun h ↦ Finset.mem_compl.1 hb (mem_basisBlock.2 h)
    have hsep : ∃ Y, Entails D (multivalued X Y) ∧ b ∈ Y ∧ a ∉ Y := by
      unfold Linked at hab
      push Not at hab
      obtain ⟨Y, hY, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := hab
      · exact ⟨Yᶜ, hY.compl, Finset.mem_compl.2 hb, fun h ↦ Finset.mem_compl.1 h ha⟩
      · exact ⟨Y, hY, hb, ha⟩
    obtain ⟨Y, hY, hbY, haY⟩ := hsep
    exact ⟨Y, fun c hc ↦ Finset.mem_compl.2 fun hc' ↦
      haY ((mem_basisBlock.1 hc' Y hY).2 hc), hbY, hY⟩
  have h' := h.compl
  rwa [compl_compl] at h'

/-- An attribute that `X` determines is alone in its class. -/
theorem Linked.eq_of_entails {a b : U} (h : Linked D X a b)
    (ha : Entails D (functional X {a})) : b = a :=
  Finset.mem_singleton.1 ((h {a} (.ofFunctional ha)).1 (Finset.mem_singleton_self a))

/-! ## Completeness -/

/-- The counterexample: the tuples true on the closure of `X` and constant on every class of the
dependency basis. -/
def model (D : Set (Dependency U)) (X : Finset U) : Set (U → Prop) :=
  {t | (∀ a, Entails D (functional X {a}) → t a) ∧ ∀ a b, Linked D X a b → (t a ↔ t b)}

theorem sat_model {W : Finset U} (h : Entails D (functional W Z)) : Sat (model D X) W Z := by
  intro t ht s hs hts a ha
  by_cases hmeet : ∃ b ∈ W, Linked D X a b
  · obtain ⟨b, hb, hab⟩ := hmeet
    exact propext ((ht.2 a b hab).trans ((Iff.of_eq (hts b hb)).trans (hs.2 a b hab).symm))
  · have hdisj : Disjoint W (basisBlock D X a) :=
      Finset.disjoint_left.2 fun b hb hb' ↦ hmeet ⟨b, hb, mem_basisBlock.1 hb'⟩
    have hXa : Entails D (functional X {a}) :=
      (entails_basisBlock D X a).coalesce
        (h.trans (.refl (Finset.singleton_subset_iff.2 ha)))
        (Finset.singleton_subset_iff.2 (self_mem_basisBlock a)) hdisj
    exact propext (iff_of_true (ht.1 a hXa) (hs.1 a hXa))

/-- If `W ↠ Z` is derived and the class of `a` avoids `W`, then `Z` does not cut that class. -/
theorem mem_iff_of_linked {W : Finset U} (h : Entails D (multivalued W Z)) {a b : U}
    (hab : Linked D X a b) (hW : ∀ c ∈ W, ¬ Linked D X a c) : a ∈ Z ↔ b ∈ Z := by
  have hsub : W ⊆ (basisBlock D X a)ᶜ :=
    fun c hc ↦ Finset.mem_compl.2 fun hc' ↦ hW c hc (mem_basisBlock.1 hc')
  have h₁ : Entails D (multivalued (basisBlock D X a)ᶜ Z) := by
    have h' := h.multiAugment (Finset.empty_subset (basisBlock D X a)ᶜ)
    rwa [Finset.union_eq_right.2 hsub, Finset.union_empty] at h'
  have h₂ := hab _ ((entails_basisBlock D X a).compl.multiTrans h₁)
  simpa [self_mem_basisBlock, mem_basisBlock.2 hab] using h₂

theorem satMulti_model {W : Finset U} (h : Entails D (multivalued W Z)) :
    SatMulti (model D X) W Z := by
  intro t ht s hs hts
  refine ⟨fun a ↦ if a ∈ Z then t a else s a, ⟨fun a ha ↦ ?_, fun a b hab ↦ ?_⟩,
    fun a ha ↦ by simp [ha], fun a ha ↦ by simp [Finset.mem_compl.1 ha]⟩
  · by_cases haZ : a ∈ Z
    · simpa [haZ] using ht.1 a ha
    · simpa [haZ] using hs.1 a ha
  · by_cases hmeet : ∃ c ∈ W, Linked D X a c
    · -- The two tuples agree on the whole class, so the choice does not matter.
      obtain ⟨c, hc, hac⟩ := hmeet
      have hta : t a ↔ s a :=
        (ht.2 a c hac).trans ((Iff.of_eq (hts c hc)).trans (hs.2 a c hac).symm)
      have hsb : s a ↔ s b := hs.2 a b hab
      have htb : t a ↔ t b := ht.2 a b hab
      by_cases haZ : a ∈ Z <;> by_cases hbZ : b ∈ Z <;> simp only [haZ, hbZ, ite_true, ite_false]
      · exact htb
      · exact hta.trans hsb
      · exact hta.symm.trans htb
      · exact hsb
    · have hZ := mem_iff_of_linked h hab fun c hc hac ↦ hmeet ⟨c, hc, hac⟩
      by_cases haZ : a ∈ Z
      · simpa [haZ, hZ.1 haZ] using ht.2 a b hab
      · have hbZ : b ∉ Z := fun hb ↦ haZ (hZ.2 hb)
        simpa [haZ, hbZ] using hs.2 a b hab

theorem satisfies_model (D : Set (Dependency U)) (X : Finset U) :
    ∀ d ∈ D, Satisfies (model D X) d
  | .functional _ _, hd => sat_model (.mem hd)
  | .multivalued _ _, hd => satMulti_model (.mem hd)

theorem true_mem_model : (fun _ ↦ True) ∈ model D X :=
  ⟨fun _ _ ↦ trivial, fun _ _ _ ↦ Iff.rfl⟩

theorem entails_functional_of_sat_model (h : Sat (model D X) X Y) :
    Entails D (functional X Y) := by
  have hs : (fun a ↦ Entails D (functional X {a})) ∈ model D X := by
    refine ⟨fun _ ha ↦ ha, fun a b hab ↦ ⟨fun ha ↦ ?_, fun hb ↦ ?_⟩⟩
    · exact (hab.eq_of_entails ha).symm ▸ ha
    · exact (hab.symm.eq_of_entails hb).symm ▸ hb
  have hY := h _ true_mem_model _ hs fun a ha ↦
    (eq_true (Entails.refl (Finset.singleton_subset_iff.2 ha))).symm
  exact derives_iff_entails.1 (derives_of_forall fun a ha ↦ .mem (of_eq_true (hY a ha).symm))

theorem entails_multivalued_of_satMulti_model (h : SatMulti (model D X) X Y) :
    Entails D (multivalued X Y) := by
  refine Entails.multi_of_forall fun a ha ↦
    ⟨basisBlock D X a, fun b hb ↦ ?_, self_mem_basisBlock a, entails_basisBlock D X a⟩
  have hab : Linked D X a b := mem_basisBlock.1 hb
  by_cases hXa : Entails D (functional X {a})
  · exact (hab.eq_of_entails hXa).symm ▸ ha
  · -- The tuple false exactly on the class of `a`, recombined with the constant tuple.
    have hdet : ∀ c, Entails D (functional X {c}) → ¬ Linked D X a c := fun c hc hac ↦
      hXa ((hac.symm.eq_of_entails hc).symm ▸ hc)
    have hs : (fun c ↦ ¬ Linked D X a c) ∈ model D X :=
      ⟨hdet, fun c d hcd ↦ not_congr ⟨fun h ↦ h.trans hcd, fun h ↦ h.trans hcd.symm⟩⟩
    obtain ⟨w, hw, hwt, hws⟩ := h _ true_mem_model _ hs fun c hc ↦
      (eq_true (hdet c (.refl (Finset.singleton_subset_iff.2 hc)))).symm
    by_contra hbY
    have hwb : w b := (hw.2 a b hab).1 (of_eq_true (hwt a ha))
    exact (hws b (Finset.mem_compl.2 hbY)).mp hwb hab

/-- **Completeness** (Beeri, Fagin and Howard). A functional or multivalued dependency satisfied by
every relation that satisfies `D` is derived from `D` by the rules. -/
theorem entails_of_satisfies {d : Dependency U}
    (h : ∀ T : Set (U → Prop), (∀ e ∈ D, Satisfies T e) → Satisfies T d) : Entails D d := by
  cases d with
  | functional X Y => exact entails_functional_of_sat_model (h _ (satisfies_model D X))
  | multivalued X Y => exact entails_multivalued_of_satMulti_model (h _ (satisfies_model D X))

/-- The rules derive exactly the dependencies that hold in every relation satisfying `D`. -/
theorem entails_iff_satisfies {d : Dependency U} :
    Entails D d ↔ ∀ T : Set (U → Prop), (∀ e ∈ D, Satisfies T e) → Satisfies T d :=
  ⟨fun h _ hT ↦ satisfies_of_entails hT h, entails_of_satisfies⟩

/-- Multivalued dependencies add no functional consequence to functional ones: from a set of
functional dependencies, the full system derives the same `X → Y` as Armstrong's rules. -/
theorem entails_functional_iff_derives {F : Set (Finset U × Finset U)} :
    Entails {d | ∃ p ∈ F, d = functional p.1 p.2} (functional X Y) ↔ Derives F X Y := by
  constructor
  · intro h
    refine derives_of_sat fun T hT ↦ ?_
    have hD : ∀ d ∈ {d | ∃ p ∈ F, d = functional p.1 p.2}, Satisfies T d := by
      rintro _ ⟨p, hp, rfl⟩
      exact hT p hp
    exact satisfies_of_entails hD h
  · exact entails_of_derives_of_premises (fun p hp ↦ .mem ⟨p, hp, rfl⟩)

end LeanPool.RelationalDependencies
