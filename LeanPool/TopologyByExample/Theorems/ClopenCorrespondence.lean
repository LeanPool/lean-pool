/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CountableClopenExtension
public import Mathlib.Data.Finset.Image

/-!
# Partial correspondences of clopen sets

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Topology TopologicalSpace
namespace TopologyByExample.ClopenPatterns

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Remove the added coordinate from a finite pattern. -/
def oldPart (s : Finset (Option ι × Bool)) : Finset (ι × Bool) :=
  s.filterMap (fun i ↦ i.1.map (fun j ↦ (j, i.2))) (by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, v⟩ h₁ h₂
    cases a <;> cases c <;> simp_all)

/-- Old literals occur in the reduced pattern exactly when their lifted literals occur. -/
theorem mem_oldPart (s : Finset (Option ι × Bool)) (i : ι × Bool) :
    i ∈ oldPart s ↔ (some i.1, i.2) ∈ s := by
  simp only [oldPart, Finset.mem_filterMap]
  constructor
  · rintro ⟨⟨j, b⟩, hj, he⟩
    cases j with
    | none => simp at he
    | some j => cases i; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
                rcases he with ⟨rfl, rfl⟩; exact hj
  · intro hi
    exact ⟨(some i.1, i.2), hi, by simp⟩

/-- Add one clopen coordinate to a family. -/
def append (U : Clopens X) (A : ι → Clopens X) : Option ι → Clopens X :=
  fun i ↦ i.elim U A

/-- Appending one coordinate adds just its two possible literal constraints. -/
theorem cell_option (A : ι → Clopens X) (U : Clopens X)
    (s : Finset (Option ι × Bool)) (x : X) :
    x ∈ cell (append U A) s ↔ x ∈ cell A (oldPart s) ∧
      ((none, true) ∈ s → x ∈ U) ∧ ((none, false) ∈ s → x ∉ U) := by
  classical
  simp only [mem_cell_iff]
  constructor
  · intro hx
    refine ⟨fun i hi ↦ hx (some i.1, i.2) ((mem_oldPart s i).mp hi), ?_, ?_⟩
    · intro hi
      exact of_decide_eq_true (hx (none, true) hi)
    · intro hi
      exact of_decide_eq_false (hx (none, false) hi)
  · rintro ⟨hx, hp, hn⟩ ⟨i, b⟩ hi
    cases i with
    | none =>
      cases b with
      | false => exact decide_eq_false (hn hi)
      | true => exact decide_eq_true (hp hi)
    | some i => exact hx (i, b) ((mem_oldPart s (i, b)).mpr hi)

/-- A matched split transports any finite pattern using the added coordinate. -/
theorem option_nonempty {A : ι → Clopens X} {B : ι → Clopens Y}
    (h : SamePatterns A B) {U : Clopens X} {V : Clopens Y}
    (hv : ∀ s : Finset (ι × Bool),
      ((cell A s ∩ (U : Set X)).Nonempty ↔ (cell B s ∩ (V : Set Y)).Nonempty) ∧
      ((cell A s ∩ (U : Set X)ᶜ).Nonempty ↔ (cell B s ∩ (V : Set Y)ᶜ).Nonempty))
    (s : Finset (Option ι × Bool)) :
    (cell (append U A) s).Nonempty → (cell (append V B) s).Nonempty := by
  classical
  rintro ⟨x, hx⟩
  obtain ⟨hx, hp, hn⟩ := (cell_option A U s x).mp hx
  by_cases ht : (none, true) ∈ s
  · obtain ⟨y, hy, hyV⟩ := (hv _).1.mp ⟨x, hx, hp ht⟩
    exact ⟨y, (cell_option B V s y).mpr ⟨hy, fun _ ↦ hyV,
      fun hf ↦ (hn hf (hp ht)).elim⟩⟩
  by_cases hf : (none, false) ∈ s
  · obtain ⟨y, hy, hyV⟩ := (hv _).2.mp ⟨x, hx, hn hf⟩
    exact ⟨y, (cell_option B V s y).mpr ⟨hy, fun hh ↦ (ht hh).elim, fun _ ↦ hyV⟩⟩
  · obtain ⟨y, hy⟩ := (h _).mp ⟨x, hx⟩
    exact ⟨y, (cell_option B V s y).mpr
      ⟨hy, fun hh ↦ (ht hh).elim, fun hh ↦ (hf hh).elim⟩⟩

/-- Matching both sides of a new clopen extends finite-pattern equivalence. -/
theorem SamePatterns.option {A : ι → Clopens X} {B : ι → Clopens Y}
    (h : SamePatterns A B) {U : Clopens X} {V : Clopens Y}
    (hv : ∀ s : Finset (ι × Bool),
      ((cell A s ∩ (U : Set X)).Nonempty ↔ (cell B s ∩ (V : Set Y)).Nonempty) ∧
      ((cell A s ∩ (U : Set X)ᶜ).Nonempty ↔ (cell B s ∩ (V : Set Y)ᶜ).Nonempty)) :
    SamePatterns (append U A) (append V B) := fun s ↦
  ⟨option_nonempty h hv s, option_nonempty h.symm
    (fun t ↦ ⟨(hv t).1.symm, (hv t).2.symm⟩) s⟩

/-- A relation between clopens respects every finite signed intersection of its pairs. -/
def Corresponds (R : Set (Clopens X × Clopens Y)) : Prop :=
  ∀ s : Finset ((Clopens X × Clopens Y) × Bool), (∀ i ∈ s, i.1 ∈ R) →
    ((cell (fun i : Clopens X × Clopens Y ↦ i.1) s).Nonempty ↔
      (cell (fun i : Clopens X × Clopens Y ↦ i.2) s).Nonempty)

/-- A correspondence has equivalent patterns when indexed by its members. -/
theorem Corresponds.samePatterns {R : Set (Clopens X × Clopens Y)} (hR : Corresponds R) :
    SamePatterns (fun i : R ↦ i.val.1) (fun i : R ↦ i.val.2) := by
  classical
  intro s
  have ha := cell_reindex (fun i : Clopens X × Clopens Y ↦ i.1) Subtype.val s
  have hb := cell_reindex (fun i : Clopens X × Clopens Y ↦ i.2) Subtype.val s
  change (cell ((fun i : Clopens X × Clopens Y ↦ i.1) ∘ Subtype.val) s).Nonempty ↔
    (cell ((fun i : Clopens X × Clopens Y ↦ i.2) ∘ Subtype.val) s).Nonempty
  rw [ha, hb]
  apply hR
  rintro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
  exact j.1.property

/-- A surjective indexing with matching patterns defines a correspondence. -/
theorem corresponds_range {A : ι → Clopens X} {B : ι → Clopens Y}
    (h : SamePatterns A B) : Corresponds (range fun i ↦ (A i, B i)) := by
  classical
  intro s hs
  rcases isEmpty_or_nonempty ι with hi | hn
  · have he : s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨k, _⟩ := hs j hj
      exact isEmptyElim k
    subst s
    simpa [cell] using h ∅
  let pick (i : Clopens X × Clopens Y) : ι :=
    if hi : i ∈ range (fun j ↦ (A j, B j)) then hi.choose else Classical.choice hn
  have hp (i) (hi : i ∈ range (fun j ↦ (A j, B j))) : (A (pick i), B (pick i)) = i := by
    simp only [pick, dite_eq_left hi]
    exact hi.choose_spec
  let t := s.image (fun i ↦ (pick i.1, i.2))
  have ha : cell A t = cell (fun i : Clopens X × Clopens Y ↦ i.1) s := by
    rw [← cell_reindex A pick s]
    exact cell_congr_on s (fun i hi ↦ congrArg Prod.fst (hp _ (hs i hi)))
  have hb : cell B t = cell (fun i : Clopens X × Clopens Y ↦ i.2) s := by
    rw [← cell_reindex B pick s]
    exact cell_congr_on s (fun i hi ↦ congrArg Prod.snd (hp _ (hs i hi)))
  rw [← ha, ← hb]
  exact h t

/-- Restricting a correspondence preserves all its pattern information. -/
theorem Corresponds.mono {R S : Set (Clopens X × Clopens Y)} (hR : Corresponds R)
    (hSR : S ⊆ R) : Corresponds S := fun s hs ↦ hR s (fun i hi ↦ hSR (hs i hi))

/-- The empty relation is a correspondence between two nonempty spaces. -/
theorem corresponds_empty [Nonempty X] [Nonempty Y] :
    Corresponds (∅ : Set (Clopens X × Clopens Y)) := by
  intro s hs
  have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ hs i hi
  subst s
  simp [cell]

/-- Directed unions preserve the finite-pattern invariant. -/
theorem Corresponds.iUnion {κ : Type*} [Nonempty κ]
    {R : κ → Set (Clopens X × Clopens Y)} (hR : ∀ i, Corresponds (R i))
    (hd : Directed (· ⊆ ·) R) : Corresponds (⋃ i, R i) := by
  classical
  intro s hs
  have bound (s : Finset ((Clopens X × Clopens Y) × Bool))
      (hs : ∀ i ∈ s, i.1 ∈ ⋃ j, R j) : ∃ j, ∀ i ∈ s, i.1 ∈ R j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Classical.choice inferInstance, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hs i (Finset.mem_insert_self _ _))
      obtain ⟨k, hk⟩ := ih (fun r hr ↦ hs r (Finset.mem_insert_of_mem hr))
      obtain ⟨l, hjl, hkl⟩ := hd j k
      refine ⟨l, ?_⟩
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact hjl hj
      · exact hkl (hk r hr)
  obtain ⟨j, hj⟩ := bound s hs
  exact hR j s hj

/-- A matched cut extends the underlying clopen correspondence by one pair. -/
theorem Corresponds.insert_of_matching {R : Set (Clopens X × Clopens Y)}
    (hR : Corresponds R) {U : Clopens X} {V : Clopens Y}
    (hV : ∀ s : Finset (R × Bool),
      ((cell (fun i : R ↦ i.val.1) s ∩ (U : Set X)).Nonempty ↔
        (cell (fun i : R ↦ i.val.2) s ∩ (V : Set Y)).Nonempty) ∧
      ((cell (fun i : R ↦ i.val.1) s ∩ (U : Set X)ᶜ).Nonempty ↔
        (cell (fun i : R ↦ i.val.2) s ∩ (V : Set Y)ᶜ).Nonempty)) :
    Corresponds (insert (U, V) R) := by
  have hv := corresponds_range (hR.samePatterns.option hV)
  have he : (range fun i : Option R ↦
      ((append U (fun r : R ↦ r.val.1)) i,
       (append V (fun r : R ↦ r.val.2)) i)) = insert (U, V) R := by
    have hf : (fun i : Option R ↦
        ((append U (fun r : R ↦ r.val.1)) i,
         (append V (fun r : R ↦ r.val.2)) i)) =
        (fun i : Option R ↦ i.elim (U, V) Subtype.val) := by
      funext i
      cases i <;> rfl
    rw [hf, Option.range_elim, Subtype.range_coe]
  exact he ▸ hv

/-- Countable correspondences extend to include any prescribed clopen on the left. -/
theorem Corresponds.extend_left [CompactSpace Y] [ZeroDimensionalSpace Y] [T1Space Y]
    (hS : CountableSeparation Y) (hG : InfiniteGdeltaInterior Y)
    {R : Set (Clopens X × Clopens Y)} (hR : Corresponds R) (hc : R.Countable)
    (U : Clopens X) : ∃ V : Clopens Y, Corresponds (insert (U, V) R) := by
  let := hc.to_subtype
  obtain ⟨V, hV⟩ := exists_matching_clopen hS hG hR.samePatterns U
  exact ⟨V, hR.insert_of_matching hV⟩

/-- Swapping the sides of a correspondence preserves its invariant. -/
theorem Corresponds.swap {R : Set (Clopens X × Clopens Y)} (hR : Corresponds R) :
    Corresponds (Prod.swap '' R) := by
  have h := corresponds_range hR.samePatterns.symm
  have he : (range fun i : R ↦ (i.val.2, i.val.1)) = Prod.swap '' R := by
    change range (Prod.swap ∘ (Subtype.val : R → _)) = _
    rw [Set.range_comp, Subtype.range_coe]
  rwa [he] at h

/-- Countable correspondences extend to include any prescribed clopen on the right. -/
theorem Corresponds.extend_right [CompactSpace X] [ZeroDimensionalSpace X] [T1Space X]
    (hS : CountableSeparation X) (hG : InfiniteGdeltaInterior X)
    {R : Set (Clopens X × Clopens Y)} (hR : Corresponds R) (hc : R.Countable)
    (V : Clopens Y) : ∃ U : Clopens X, Corresponds (insert (U, V) R) := by
  obtain ⟨U, hU⟩ := hR.swap.extend_left hS hG (hc.image Prod.swap) V
  refine ⟨U, ?_⟩
  have hu := hU.swap
  simpa only [image_insert_eq, Prod.swap_prod_mk, image_image, Prod.swap_swap,
    image_id'] using hu

end TopologyByExample.ClopenPatterns
