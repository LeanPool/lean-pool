/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ColumnData
import Mathlib.Data.Finset.Sort

/-! # Ordering removed cells by column -/

public section

namespace Lieb.Tableau
namespace Columns

open Finset Durfee

variable {γ : YoungDiagram} {S : Finset (ℕ × ℕ)} {e : ℕ → ℕ × ℕ}

/-- A cell in the removal is the last cell in its column. -/
theorem last (hr : IsLegalRemoval γ S) {x : ℕ × ℕ} (hx : x ∈ S) :
    x.1+1 = γ.colLen x.2 ∧ x.2 < γ.rowLen 0 := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (subset_fullStrip_of_isLegalRemoval hr hx)
  have h := mem_range.mp hj
  have hp : 0 < γ.colLen j :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h)
  exact ⟨Nat.sub_add_cancel hp, h⟩

theorem sorted (hr : IsLegalRemoval γ S) : ∃ e : ℕ → ℕ × ℕ,
    Set.BijOn e ↑(range S.card) ↑S ∧ StrictMonoOn (fun s => (e s).2) (Set.Iio S.card) := by
  have inj : Set.InjOn Prod.snd (↑S : Set (ℕ × ℕ)) := by
    intro x hx y hy he
    exact Prod.ext (Nat.succ.inj ((last hr hx).1.trans
      ((congrArg γ.colLen he).trans (last hr hy).1.symm))) he
  let T := S.image Prod.snd
  have hT : T.card = S.card := card_image_of_injOn inj
  let J (i : ℕ) := if h : i < S.card then T.orderEmbOfFin hT ⟨i,h⟩ else 0
  have hj (i : ℕ) (hi : i < S.card) : J i = T.orderEmbOfFin hT ⟨i,hi⟩ := dite_eq_left hi
  have hmono : StrictMonoOn J (Set.Iio S.card) := by
    intro i hi j hj' h
    rw [hj _ hi, hj _ hj']
    exact (T.orderEmbOfFin hT).strictMono h
  let e := fun i => (γ.colLen (J i)-1,J i)
  have he (i : ℕ) (hi : i < S.card) : e i ∈ S := by
    have hmem : J i ∈ T := by rw [hj _ hi]; exact orderEmbOfFin_mem _ _ _
    obtain ⟨x,hx,hx'⟩ := mem_image.mp hmem
    have : e i = x := by
      unfold e
      rw [← hx', ← (last hr hx).1, Nat.add_sub_cancel, Prod.mk.eta]
    rwa [this]
  refine ⟨e, ⟨fun i hi => he i (mem_range.mp hi), ?_, ?_⟩, hmono⟩
  · intro i hi j hj' h
    exact hmono.injOn (mem_range.mp hi) (mem_range.mp hj') (congrArg Prod.snd h)
  · intro x hx
    have ht : x.2 ∈ T := mem_image_of_mem Prod.snd hx
    obtain ⟨i,hi⟩ := (show x.2 ∈ Set.range (T.orderEmbOfFin hT) by
      rw [Finset.range_orderEmbOfFin]; exact ht)
    refine ⟨i.val, mem_range.mpr i.isLt, inj (he _ i.isLt) hx ?_⟩
    exact (hj _ i.isLt).trans hi

variable {i j k : ℕ} {f : ℕ → ℕ}

theorem gap (h : StrictMonoOn f (Set.Iio k)) (hj : j < k) (hij : i ≤ j) :
    f i + j ≤ f j + i := by
  induction j, hij using Nat.le_induction with
  | base => omega
  | succ j h₁ ih =>
    have h₂ := ih (by omega)
    have h₃ : f j < f (j+1) := h (show j < k by omega) hj (Nat.lt_succ_self _)
    omega

theorem bounds {q : ℕ} (h : StrictMonoOn f (Set.Iio k)) (hf : ∀ j < k, f j < q)
    (hi : i < k) : i ≤ f i ∧ f i ≤ q-k+i := by
  have h₁ := gap h hi (Nat.zero_le _)
  have h₂ := gap h (show k-1 < k by omega) (show i ≤ k-1 by omega)
  have h₃ := hf (k-1) (by omega)
  omega

end Columns

end Lieb.Tableau
