/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Finset.Lattice.Lemmas
public import Mathlib.Data.Set.Insert
public import Mathlib.Tactic.Common

/-!
# Armstrong's axioms

A relation over a type of attributes `U` is a set of tuples `U → V`. It satisfies the functional
dependency `X → Y`, for finite sets of attributes `X` and `Y`, when two of its tuples that agree
on `X` agree on `Y` (`Sat`). The standard three-rule presentation of Armstrong's axioms
derives dependencies from a set `F` of them
(`Derives`):

* reflexivity: `X → Y` whenever `Y ⊆ X`;
* augmentation: from `X → Y`, infer `X ∪ Z → Y ∪ Z`;
* transitivity: from `X → Y` and `Y → Z`, infer `X → Z`.

## Main statements

* `sat_of_derives`: the rules are sound: a relation satisfying `F` satisfies every dependency
  derived from `F`.
* `derives_of_sat`: they are complete for individual dependencies. The proof tests the
  implication on two tuples that agree exactly on the closure of `X`.
* `derives_iff_subset_closure`: `X → Y` is derived exactly when `Y` lies in the closure of `X`.

Armstrong's original theorem characterizes closed families on a finite schema by a relation
realizing the whole family. Here the attribute type `U` may be infinite and the two sides of
each dependency are finite. The individual-implication statement corresponds to Fagin's
Dependency Completeness Theorem, using the three rules presented in Benzaken, Contejean and
Dumbrava, §5.1.

## References

* W. W. Armstrong, *Dependency structures of data base relationships*, Information Processing 74,
  North-Holland, 1974, 580–583, Theorem 5.
* R. Fagin, *Functional dependencies in a relational database and propositional logic*,
  IBM Journal of Research and Development 21 (1977), 534–544, §3,
  doi:10.1147/rd.216.0534.
* V. Benzaken, É. Contejean and S. Dumbrava, *A Coq formalization of the relational data model*,
  ESOP 2014, §5.1, doi:10.1007/978-3-642-54833-8_11.
-/

@[expose] public section

namespace LeanPool.RelationalDependencies

variable {U V : Type*}

/-- Two tuples agree on a set of attributes. -/
def Agree (X : Finset U) (t s : U → V) : Prop :=
  ∀ a ∈ X, t a = s a

/-- The parts `D` lose nothing of the table `T` on `S`: a tuple that agrees on each part with
some tuple of `T` agrees on `S` with a single tuple of `T`. -/
def Lossless (T : Set (U → V)) (S : Finset U) (D : List (Finset U)) : Prop :=
  ∀ t : U → V, (∀ A ∈ D, ∃ u ∈ T, Agree A t u) → ∃ u ∈ T, Agree S t u

/-- A relation satisfies `X → Y` when two of its tuples that agree on `X` agree on `Y`. -/
def Sat (T : Set (U → V)) (X Y : Finset U) : Prop :=
  ∀ t ∈ T, ∀ s ∈ T, Agree X t s → Agree Y t s

variable [DecidableEq U]

omit [DecidableEq U] in
theorem sat_refl (T : Set (U → V)) {X Y : Finset U} (h : Y ⊆ X) : Sat T X Y :=
  fun _ _ _ _ hts a ha ↦ hts a (h ha)

theorem Sat.augment {T : Set (U → V)} {X Y : Finset U} (Z : Finset U) (h : Sat T X Y) :
    Sat T (X ∪ Z) (Y ∪ Z) := by
  intro t ht s hs hts a ha
  rcases Finset.mem_union.1 ha with ha | ha
  · exact h t ht s hs (fun b hb ↦ hts b (Finset.mem_union_left _ hb)) a ha
  · exact hts a (Finset.mem_union_right _ ha)

omit [DecidableEq U] in
theorem Sat.trans {T : Set (U → V)} {X Y Z : Finset U} (h₁ : Sat T X Y) (h₂ : Sat T Y Z) :
    Sat T X Z :=
  fun t ht s hs hts ↦ h₂ t ht s hs (h₁ t ht s hs hts)

/-- The dependencies derived from `F` by Armstrong's three rules. -/
inductive Derives (F : Set (Finset U × Finset U)) : Finset U → Finset U → Prop
  | mem {X Y : Finset U} : (X, Y) ∈ F → Derives F X Y
  | refl {X Y : Finset U} : Y ⊆ X → Derives F X Y
  | augment {X Y : Finset U} (Z : Finset U) : Derives F X Y → Derives F (X ∪ Z) (Y ∪ Z)
  | trans {X Y Z : Finset U} : Derives F X Y → Derives F Y Z → Derives F X Z

variable {F : Set (Finset U × Finset U)}

/-- **Soundness.** A relation that satisfies `F` satisfies every dependency derived from `F`. -/
theorem sat_of_derives {T : Set (U → V)} (hT : ∀ p ∈ F, Sat T p.1 p.2) {X Y : Finset U}
    (h : Derives F X Y) : Sat T X Y := by
  induction h with
  | mem hp => exact hT _ hp
  | refl hYX => exact sat_refl T hYX
  | augment Z _ ih => exact ih.augment Z
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The union rule, derived from the three. -/
theorem Derives.union {X Y Z : Finset U} (h₁ : Derives F X Y) (h₂ : Derives F X Z) :
    Derives F X (Y ∪ Z) := by
  have hXY : Derives F X (X ∪ Y) := by
    have h := h₁.augment X
    rw [Finset.union_self, Finset.union_comm] at h
    exact h
  have hYZ : Derives F (X ∪ Y) (Y ∪ Z) := by
    have h := h₂.augment Y
    rw [Finset.union_comm Z Y] at h
    exact h
  exact hXY.trans hYZ

/-- The decomposition rule, derived from the three. -/
theorem Derives.mono {X Y Z : Finset U} (h : Derives F X Y) (hZ : Z ⊆ Y) : Derives F X Z :=
  h.trans (Derives.refl hZ)

theorem derives_of_forall {X Y : Finset U} (h : ∀ a ∈ Y, Derives F X {a}) : Derives F X Y := by
  induction Y using Finset.induction_on with
  | empty => exact Derives.refl (Finset.empty_subset _)
  | insert a s _ ih =>
    rw [Finset.insert_eq]
    exact (h a (Finset.mem_insert_self a s)).union
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

/-- The closure of `X` under `F`: the attributes that `X` determines by derivation. -/
def closure (F : Set (Finset U × Finset U)) (X : Finset U) : Set U :=
  {a | Derives F X {a}}

theorem derives_iff_subset_closure {X Y : Finset U} :
    Derives F X Y ↔ ∀ a ∈ Y, a ∈ closure F X :=
  ⟨fun h a ha ↦ show Derives F X {a} from h.mono (Finset.singleton_subset_iff.2 ha),
    fun h ↦ derives_of_forall h⟩

private theorem true_eq_iff (P : Prop) : (True = P) ↔ P :=
  ⟨fun h ↦ h ▸ trivial, fun h ↦ (eq_true h).symm⟩

/-- **Completeness.** A dependency satisfied by every relation that satisfies `F` is derived
from `F`. The countermodel for a non-derivable dependency consists of two tuples that agree
exactly on the closure of `X`. -/
theorem derives_of_sat {X Y : Finset U}
    (h : ∀ T : Set (U → Prop), (∀ p ∈ F, Sat T p.1 p.2) → Sat T X Y) : Derives F X Y := by
  let t : U → Prop := fun _ ↦ True
  let s : U → Prop := fun a ↦ a ∈ closure F X
  have hagree : ∀ W : Finset U, Agree W t s ↔ ∀ a ∈ W, a ∈ closure F X := by
    intro W
    unfold Agree
    exact forall₂_congr fun a _ ↦ true_eq_iff _
  have key : ∀ p ∈ F, Agree p.1 t s → Agree p.2 t s := by
    rintro ⟨W, Z⟩ hp hW
    rw [hagree] at hW ⊢
    exact derives_iff_subset_closure.1 ((derives_of_forall hW).trans (Derives.mem hp))
  have hT : ∀ p ∈ F, Sat ({t, s} : Set (U → Prop)) p.1 p.2 := by
    intro p hp u hu v hv huv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact fun _ _ ↦ rfl
    · exact key p hp huv
    · exact fun a ha ↦ (key p hp (fun b hb ↦ (huv b hb).symm) a ha).symm
    · exact fun _ _ ↦ rfl
  have hXY : Agree Y t s := h _ hT t (Set.mem_insert _ _) s
    (Set.mem_insert_of_mem _ (Set.mem_singleton s))
    ((hagree X).2 fun a ha ↦ show Derives F X {a} from
      Derives.refl (Finset.singleton_subset_iff.2 ha))
  exact derives_iff_subset_closure.2 ((hagree Y).1 hXY)

/-- **Soundness and completeness for individual functional dependencies.** The three rules derive
a dependency with finite sides exactly when every truth-valued relation satisfying `F` satisfies
it. The attribute type may be infinite. -/
theorem derives_iff_sat {X Y : Finset U} :
    Derives F X Y ↔ ∀ T : Set (U → Prop), (∀ p ∈ F, Sat T p.1 p.2) → Sat T X Y :=
  ⟨fun h _ hT ↦ sat_of_derives hT h, derives_of_sat⟩

end LeanPool.RelationalDependencies
