/-
Copyright (c) 2026 Kuber Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kuber Mehta
-/
module

-- Modified for Lean Pool.

import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Volume Pad
-/

@[expose] public section

open scoped BigOperators

namespace VolumePad

/-- The two rows of each original fractional bin. -/
abbrev Row (B : ℕ) := Fin B × Bool
/-- The eight small padding tokens associated with a row. -/
abbrev Token (B : ℕ) := Row B × Fin 4 × Bool
/-- The four complementary ballast items associated with a row. -/
abbrev Ballast (B : ℕ) := Row B × Fin 4
/-- The labels of items introduced by volume padding. -/
abbrev Added (B : ℕ) := Token B ⊕ Ballast B
/-- The disjoint union of original and padding item labels. -/
abbrev Job (α : Type*) (B : ℕ) := α ⊕ Added B
/-- The original rows together with one extra row per padding token. -/
abbrev PadRow (B : ℕ) := Row B ⊕ Token B

/-- The positions in a padded row, using original and token positions or two complementary item
slots. -/
abbrev Pos {B : ℕ} (lengths : Row B → ℕ) : PadRow B → Type
  | .inl r => Fin (lengths r) ⊕ (Fin 4 × Bool)
  | .inr _ => Bool

instance {B : ℕ} (lengths : Row B → ℕ) (r : PadRow B) : Fintype (Pos lengths r) := by
  cases r <;> exact inferInstance

/-- The original occurrences, indexed by row and position. -/
abbrev OldOcc {B : ℕ} (lengths : Row B → ℕ) := Σ r, Fin (lengths r)
/-- The occurrences after padding, indexed by padded row and position. -/
abbrev NewOcc {B : ℕ} (lengths : Row B → ℕ) := Σ r, Pos lengths r

variable {α : Type*} {B : ℕ} {lengths : Row B → ℕ}

/-- Each added token has one occurrence in its original row and one in a reserve row.
Each ballast has one occurrence in each of its two reserve rows. -/
def occEquiv (lengths : Row B → ℕ) :
    NewOcc lengths ≃ OldOcc lengths ⊕ (Added B × Bool) where
  toFun
    | ⟨.inl r, .inl i⟩ => .inl ⟨r, i⟩
    | ⟨.inl r, .inr (k, side)⟩ => .inr (.inl (r, k, side), false)
    | ⟨.inr (r, k, side), false⟩ => .inr (.inl (r, k, side), true)
    | ⟨.inr (r, k, side), true⟩ => .inr (.inr (r, k), side)
  invFun
    | .inl ⟨r, i⟩ => ⟨.inl r, .inl i⟩
    | .inr (.inl (r, k, side), false) => ⟨.inl r, .inr (k, side)⟩
    | .inr (.inl (r, k, side), true) => ⟨.inr (r, k, side), false⟩
    | .inr (.inr (r, k), side) => ⟨.inr (r, k, side), true⟩
  left_inv := by
    rintro ⟨r, i⟩
    cases r with
    | inl r =>
      rcases i with i | ⟨k, side⟩ <;> rfl
    | inr r =>
      rcases r with ⟨r, k, side⟩
      cases i <;> rfl
  right_inv := by
    rintro (⟨r, i⟩ | ⟨a, b⟩)
    · rfl
    · rcases a with ⟨r, k, side⟩ | ⟨r, k⟩
      · cases b <;> rfl
      · rfl

/-- The difference between unit capacity and the total original size in a row. -/
def slack (size : α → ℚ) (item : (r : Row B) → Fin (lengths r) → α) (r : Row B) : ℚ :=
  1 - ∑ i, size (item r i)

/-- Extends original sizes by dividing each row's slack among tokens and giving ballast the
complementary size. -/
def padSize (size : α → ℚ) (item : (r : Row B) → Fin (lengths r) → α) : Job α B → ℚ
  | .inl a => size a
  | .inr (.inl (r, _, _)) => slack size item r / 8
  | .inr (.inr (r, _)) => 1 - slack size item r / 8

/-- Reads the label of an old occurrence or one of the two copies of an added label. -/
def valueAt (item : (r : Row B) → Fin (lengths r) → α) :
    OldOcc lengths ⊕ (Added B × Bool) → Job α B
  | .inl ⟨r, i⟩ => .inl (item r i)
  | .inr (a, _) => .inr a

/-- The item label at a position in the padded rows. -/
def padItem (item : (r : Row B) → Fin (lengths r) → α)
    (r : PadRow B) (i : Pos lengths r) : Job α B :=
  valueAt item (occEquiv lengths ⟨r, i⟩)

theorem full (size : α → ℚ) (item : (r : Row B) → Fin (lengths r) → α)
    (r : PadRow B) : ∑ i, padSize size item (padItem item r i) = 1 := by
  cases r with
  | inl r =>
    change (∑ i : Fin (lengths r) ⊕ (Fin 4 × Bool),
      padSize size item (padItem item (.inl r) i)) = 1
    rw [Fintype.sum_sum_type]
    have e₁ : ∀ i : Fin (lengths r), padSize size item
        (padItem item (.inl r) (.inl i)) = size (item r i) := fun i => rfl
    have e₂ : ∀ i : Fin 4 × Bool, padSize size item
        (padItem item (.inl r) (.inr i)) = slack size item r / 8 := by
      rintro ⟨k, b⟩
      rfl
    simp_rw [e₁, e₂]
    simp [Fintype.card_prod, slack]
    ring
  | inr r =>
    rcases r with ⟨r, k, side⟩
    change (∑ i : Bool, padSize size item (padItem item (.inr (r, k, side)) i)) = 1
    rw [Fintype.sum_bool]
    change (1 - slack size item r / 8) + slack size item r / 8 = 1
    ring

private def oldFiber (item : (r : Row B) → Fin (lengths r) → α) (a : α) :
    {o : OldOcc lengths ⊕ (Added B × Bool) // valueAt item o = Sum.inl a} ≃
      {o : OldOcc lengths // item o.1 o.2 = a} where
  toFun o := by
    rcases o with ⟨o, h⟩
    rcases o with ⟨r, i⟩ | ⟨b, s⟩
    · exact ⟨⟨r, i⟩, Sum.inl.inj h⟩
    · cases h
  invFun o := ⟨.inl o.val, congrArg Sum.inl o.property⟩
  left_inv := by
    rintro ⟨o, h⟩
    rcases o with ⟨r, i⟩ | ⟨b, s⟩
    · rfl
    · cases h
  right_inv := fun o => by rcases o with ⟨⟨r, i⟩, hi⟩; rfl

private def addedFiber (item : (r : Row B) → Fin (lengths r) → α) (a : Added B) :
    {o : OldOcc lengths ⊕ (Added B × Bool) // valueAt item o = Sum.inr a} ≃ Bool where
  toFun o := by
    rcases o with ⟨o, h⟩
    rcases o with ⟨r, i⟩ | ⟨b, s⟩
    · cases h
    · exact s
  invFun s := ⟨.inr (a, s), rfl⟩
  left_inv := by
    rintro ⟨o, h⟩
    rcases o with ⟨r, i⟩ | ⟨b, s⟩
    · cases h
    · change Sum.inr b = Sum.inr a at h
      cases Sum.inr.inj h
      rfl
  right_inv := fun _ => rfl

theorem twice (item : (r : Row B) → Fin (lengths r) → α)
    (hold : ∀ a, Nat.card {o : OldOcc lengths // item o.1 o.2 = a} = 2)
    (a : Job α B) :
    Nat.card {o : NewOcc lengths // padItem item o.1 o.2 = a} = 2 := by
  have e : {o : NewOcc lengths // padItem item o.1 o.2 = a} ≃
      {o : OldOcc lengths ⊕ (Added B × Bool) // valueAt item o = a} :=
    (occEquiv lengths).subtypeEquiv (fun _ => Iff.rfl)
  rw [Nat.card_congr e]
  rcases a with a | a
  · rw [Nat.card_congr (oldFiber item a), hold a]
  · rw [Nat.card_congr (addedFiber item a)]
    simp

theorem sizes_nonneg (size : α → ℚ) (item : (r : Row B) → Fin (lengths r) → α)
    (hsize : ∀ a, 0 ≤ size a) (hfit : ∀ r, ∑ i, size (item r i) ≤ 1)
    (a : Job α B) : 0 ≤ padSize size item a := by
  rcases a with a | (⟨r, k, s⟩ | ⟨r, k⟩)
  · exact hsize a
  · change 0 ≤ (1 - ∑ i, size (item r i)) / 8
    linarith [hfit r]
  · change 0 ≤ 1 - (1 - ∑ i, size (item r i)) / 8
    linarith [show 0 ≤ ∑ i, size (item r i) from Finset.sum_nonneg (fun _ _ => hsize _)]

theorem sizes_le_one (size : α → ℚ) (item : (r : Row B) → Fin (lengths r) → α)
    (hsize : ∀ a, 0 ≤ size a) (hcap : ∀ a, size a ≤ 1)
    (hfit : ∀ r, ∑ i, size (item r i) ≤ 1) (a : Job α B) : padSize size item a ≤ 1 := by
  rcases a with a | (⟨r, k, s⟩ | ⟨r, k⟩)
  · exact hcap a
  · change (1 - ∑ i, size (item r i)) / 8 ≤ 1
    linarith [show 0 ≤ ∑ i, size (item r i) from Finset.sum_nonneg (fun _ _ => hsize _)]
  · change 1 - (1 - ∑ i, size (item r i)) / 8 ≤ 1
    linarith [hfit r]

theorem ballast_large (size : α → ℚ) (item : (r : Row B) → Fin (lengths r) → α)
    (hsize : ∀ a, 0 ≤ size a) (a : Ballast B) :
    (7 : ℚ) / 8 ≤ padSize size item (.inr (.inr a)) := by
  rcases a with ⟨r, k⟩
  change (7 : ℚ) / 8 ≤ 1 - (1 - ∑ i, size (item r i)) / 8
  linarith [show 0 ≤ ∑ i, size (item r i) from Finset.sum_nonneg (fun _ _ => hsize _)]

/-- Row labels are freely relabelled; their witnesses are indexed in pairs. -/
noncomputable def rowEquiv (B : ℕ) : Row (9 * B) ≃ PadRow B :=
  Fintype.equivOfCardEq (by simp [Fintype.card_prod, Fintype.card_sum]; omega)

/-- The number of positions after flattening padded rows into indexed bin rows. -/
noncomputable def padLengths (lengths : Row B → ℕ) (r : Row (9 * B)) : ℕ :=
  Fintype.card (Pos lengths (rowEquiv B r))

/-- The item at a position in the flattened padded packing. -/
noncomputable def flatItem (item : (r : Row B) → Fin (lengths r) → α)
    (r : Row (9 * B)) (j : Fin (padLengths lengths r)) : Job α B :=
  padItem item (rowEquiv B r) ((Fintype.equivFin _).symm j)

theorem flat_full (size : α → ℚ) (item : (r : Row B) → Fin (lengths r) → α)
    (r : Row (9 * B)) : ∑ i, padSize size item (flatItem item r i) = 1 := by
  rw [← full size item (rowEquiv B r)]
  exact Equiv.sum_comp (Fintype.equivFin (Pos lengths (rowEquiv B r))).symm
    (fun i => padSize size item (padItem item (rowEquiv B r) i))

private noncomputable def flatEquiv (lengths : Row B → ℕ) :
    OldOcc (padLengths lengths) ≃ NewOcc lengths :=
  Equiv.sigmaCongr (rowEquiv B) (fun r => (Fintype.equivFin (Pos lengths (rowEquiv B r))).symm)

theorem flat_twice (item : (r : Row B) → Fin (lengths r) → α)
    (hold : ∀ a, Nat.card {o : OldOcc lengths // item o.1 o.2 = a} = 2)
    (a : Job α B) :
    Nat.card {o : OldOcc (padLengths lengths) // flatItem item o.1 o.2 = a} = 2 := by
  have e : {o : OldOcc (padLengths lengths) // flatItem item o.1 o.2 = a} ≃
      {o : NewOcc lengths // padItem item o.1 o.2 = a} :=
    (flatEquiv lengths).subtypeEquiv (fun _ => Iff.rfl)
  rw [Nat.card_congr e, twice item hold a]

/-- Large ballast items occupy distinct bins, none of which contains an old item. -/
theorem strip [Fintype α] (size : α → ℚ) (item : (r : Row B) → Fin (lengths r) → α)
    (hsize : ∀ a, (1 : ℚ) / 6 < size a)
    (hfit : ∀ r, ∑ i, size (item r i) ≤ 1)
    (t : ℕ) (place : Job α B → Fin (9 * B + t))
    (hplace : ∀ b, ∑ a ∈ Finset.univ.filter (fun a => place a = b), padSize size item a ≤ 1) :
    ∃ oldPlace : α → Fin (B + t),
      ∀ b, ∑ a ∈ Finset.univ.filter (fun a => oldPlace a = b), size a ≤ 1 := by
  classical
  have hnonneg : ∀ a, 0 ≤ size a := fun a => by linarith [hsize a]
  let load := padSize size item
  let ballast : Ballast B → Job α B := fun b => .inr (.inr b)
  have ballast_inj : Function.Injective ballast := fun _ _ h => Sum.inr.inj (Sum.inr.inj h)
  have lower (b : Ballast B) : (7 : ℚ) / 8 ≤ load (ballast b) :=
    ballast_large size item hnonneg b
  have pair (x y : Job α B) (hxy : x ≠ y) (hbin : place x = place y) :
      load x + load y ≤ 1 := by
    have hsub : ({x, y} : Finset (Job α B)) ⊆
        Finset.univ.filter (fun a => place a = place y) := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · simp [hbin]
      · simpa using congrArg place (Finset.mem_singleton.mp ha)
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun a _ _ => sizes_nonneg size item hnonneg hfit a)
    rw [Finset.sum_pair hxy] at hsum
    exact hsum.trans (hplace (place y))
  have ballast_bin_inj : Function.Injective (fun b => place (ballast b)) := by
    intro b c h
    by_contra hbc
    have hpair := pair _ _ (fun e => hbc (ballast_inj e)) h
    linarith [lower b, lower c]
  have old_not_ballast (a : α) (b : Ballast B) :
      place (Sum.inl a) ≠ place (ballast b) := by
    intro h
    have hpair := pair (Sum.inl a) (ballast b) (by simp [ballast]) h
    change size a + load (ballast b) ≤ 1 at hpair
    linarith [hsize a, lower b]
  let used : Finset (Fin (9 * B + t)) := Finset.univ.image (fun b => place (ballast b))
  have hused : used.card = 8 * B := by
    simp [used, Finset.card_image_of_injective _ ballast_bin_inj, Fintype.card_prod]
    omega
  let good := Finset.univ \ used
  have hgood : good.card = B + t := by
    simp [good, Finset.card_sdiff_of_subset (Finset.subset_univ used), hused]
    omega
  let equivalence : ↥good ≃ Fin (B + t) :=
    Fintype.equivOfCardEq (by simpa using hgood)
  let put (a : α) : ↥good := ⟨place (Sum.inl a), by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hmem
    obtain ⟨b, _hb, e⟩ := Finset.mem_image.mp hmem
    exact old_not_ballast a b e.symm⟩
  refine ⟨fun a => equivalence (put a), ?_⟩
  intro b
  let bin := (equivalence.symm b).val
  have same (a : α) : equivalence (put a) = b ↔ place (Sum.inl a) = bin := by
    rw [← equivalence.apply_symm_apply b, equivalence.apply_eq_iff_eq]
    exact Subtype.ext_iff
  rw [Finset.sum_filter]
  convert_to (∑ a : α, if place (Sum.inl a) = bin then size a else 0) ≤ 1
  · simp_rw [same]
  have htotal := hplace bin
  rw [Finset.sum_filter, Fintype.sum_sum_type] at htotal
  refine le_trans ?_ htotal
  have hn : 0 ≤ ∑ j : Added B, if place (Sum.inr j) = bin then load (Sum.inr j) else 0 := by
    apply Finset.sum_nonneg
    intro j _
    split
    · exact sizes_nonneg size item hnonneg hfit _
    · exact le_rfl
  exact le_add_of_nonneg_right hn

/-- It suffices to place the strictly positive jobs; zero tokens carry no load. -/
theorem stripPositive [Fintype α] (size : α → ℚ) (item : (r : Row B) → Fin (lengths r) → α)
    (hsize : ∀ a, (1 : ℚ) / 6 < size a)
    (hfit : ∀ r, ∑ i, size (item r i) ≤ 1)
    (t : ℕ) (place : {j : Job α B // 0 < padSize size item j} → Fin (9 * B + t))
    (hplace : ∀ b, ∑ a ∈ Finset.univ.filter (fun a => place a = b), padSize size item a.val ≤ 1) :
    ∃ oldPlace : α → Fin (B + t),
      ∀ b, ∑ a ∈ Finset.univ.filter (fun a => oldPlace a = b), size a ≤ 1 := by
  classical
  have hnonneg : ∀ a, 0 ≤ size a := fun a => by linarith [hsize a]
  by_cases h : 0 < 9 * B + t
  · let allPlace (a : Job α B) : Fin (9 * B + t) :=
      if ha : 0 < padSize size item a then place ⟨a, ha⟩ else ⟨0, h⟩
    apply strip size item hsize hfit t allPlace
    intro b
    have hbin := hplace b
    rw [Finset.sum_filter] at hbin ⊢
    have heq :
        (∑ a : {j : Job α B // 0 < padSize size item j},
          if place a = b then padSize size item a.val else 0) =
        ∑ a : {j : Job α B // 0 < padSize size item j},
          if allPlace a.val = b then padSize size item a.val else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      simp [allPlace, a.property]
    have hsub := Finset.sum_subtype (p := fun j : Job α B => 0 < padSize size item j)
      (F := inferInstance)
      (Finset.univ.filter (fun j : Job α B => 0 < padSize size item j))
      (fun j => by simp)
      (fun j => if allPlace j = b then padSize size item j else 0)
    rw [heq, ← hsub, Finset.sum_filter] at hbin
    convert hbin using 1
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : 0 < padSize size item a
    · simp [ha]
    · have hz := le_antisymm (le_of_not_gt ha) (sizes_nonneg size item hnonneg hfit a)
      simp [hz]
  · have empty (a : α) : False := by
      have p : 0 < padSize size item (Sum.inl a) := lt_of_lt_of_le (by norm_num) (hsize a).le
      exact h (Nat.zero_lt_of_lt (place ⟨Sum.inl a, p⟩).isLt)
    refine ⟨fun a => (empty a).elim, ?_⟩
    have hb : B + t = 0 := by omega
    intro b
    exact False.elim (by have := b.isLt; omega)


end VolumePad
