/-
Copyright (c) 2026 Yi Taifeng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Taifeng
-/

-- Modified for Lean Pool.

module

public import LeanPool.BolMoufangDistance.Common

/-!
# Discrepancies between loop translations
-/

@[expose] public section

namespace BolDistance

/-- The two products disagree in at least one entry of the given row. -/
def DirtyRow {α : Type} (f g : α → α → α) (r : α) : Prop :=
  ∃ c, f r c ≠ g r c

/-- The two products disagree in at least one entry of the given column. -/
def DirtyCol {α : Type} (f g : α → α → α) (c : α) : Prop :=
  ∃ r, f r c ≠ g r c

theorem left_injective {α : Type} {f : α → α → α} (hf : IsLoop f)
    (a : α) {s t : α} (h : f a s = f a t) : s = t := by
  obtain ⟨_, _, unique⟩ := hf.2.1 a (f a t)
  exact (unique s h).trans (unique t rfl).symm

theorem right_injective {α : Type} {f : α → α → α} (hf : IsLoop f)
    (b : α) {s t : α} (h : f s b = f t b) : s = t := by
  obtain ⟨_, _, unique⟩ := hf.2.2 b (f t b)
  exact (unique s h).trans (unique t rfl).symm

theorem left_surjective {α : Type} {f : α → α → α} (hf : IsLoop f)
    (a b : α) : ∃ t, f a t = b := by
  obtain ⟨t, ht, _⟩ := hf.2.1 a b
  exact ⟨t, ht⟩

theorem right_surjective {α : Type} {f : α → α → α} (hf : IsLoop f)
    (b c : α) : ∃ r, f r b = c := by
  obtain ⟨r, hr, _⟩ := hf.2.2 b c
  exact ⟨r, hr⟩

/-- Each changed entry has another changed entry in the same row. -/
theorem second_row_discrepancy {α : Type} {f g : α → α → α}
    (hf : IsLoop f) (hg : IsLoop g) {a b : α} (hab : f a b ≠ g a b) :
    ∃ c, c ≠ b ∧ f a c ≠ g a c := by
  obtain ⟨c, hc⟩ := left_surjective hf a (g a b)
  have ne : c ≠ b := fun h => hab (h ▸ hc)
  exact ⟨c, ne, fun h => ne (left_injective hg a (h.symm.trans hc))⟩

/-- Each changed entry has another changed entry in the same column. -/
theorem second_col_discrepancy {α : Type} {f g : α → α → α}
    (hf : IsLoop f) (hg : IsLoop g) {a b : α} (hab : f a b ≠ g a b) :
    ∃ r, r ≠ a ∧ f r b ≠ g r b := by
  obtain ⟨r, hr⟩ := right_surjective hf b (g a b)
  have ne : r ≠ a := fun h => hab (h ▸ hr)
  exact ⟨r, ne, fun h => ne (right_injective hg b (h.symm.trans hr))⟩

private theorem row_agrees {α : Type} {f g : α → α → α} {r : α} (h : ¬ DirtyRow f g r)
    (z : α) : f r z = g r z :=
  Classical.byContradiction (fun hn => h ⟨z, hn⟩)

private theorem col_agrees {α : Type} {f g : α → α → α} {c : α} (h : ¬ DirtyCol f g c)
    (z : α) : f z c = g z c :=
  Classical.byContradiction (fun hn => h ⟨z, hn⟩)

/-- If row a agrees, and the columns at c and at a*c both agree for some c, pulling a
changed column back along left translation by a gives another changed column. -/
theorem preimage_dirty_of_clean_anchor {α : Type} {f g : α → α → α}
    (hf : IsLeftBol f) (hg : IsLeftBol g) {a t : α} (ha : ¬ DirtyRow f g a)
    (anchor : ∃ c, ¬ DirtyCol f g c ∧ ¬ DirtyCol f g (f a c))
    (ht : DirtyCol f g (f a t)) : DirtyCol f g t := by
  obtain ⟨c, hc, hpc⟩ := anchor
  obtain ⟨x, hx⟩ := ht
  let u := f a (f x a)
  let v := g a (g x a)
  -- The two sandwiches agree at c, so column cancellation identifies their row labels.
  have hu : u = v := right_injective hf.1 c (calc
    f u c = f a (f x (f a c)) := (hf.2 a x c).symm
    _ = g a (g x (g a c)) := by rw [row_agrees ha (f x (f a c)), col_agrees hpc x, row_agrees ha c]
    _ = g v c := hg.2 a x c
    _ = f v c := (col_agrees hc v).symm)
  refine ⟨u, fun eq => hx (left_injective hf.1 a ?_)⟩
  calc
    f a (f x (f a t)) = f u t := hf.2 a x t
    _ = g v t := eq.trans (congrArg (fun s => g s t) hu)
    _ = g a (g x (g a t)) := (hg.2 a x t).symm
    _ = f a (g x (f a t)) := by rw [row_agrees ha (g x (f a t)), row_agrees ha t]

end BolDistance
