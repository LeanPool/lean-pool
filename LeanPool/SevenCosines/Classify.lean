/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.Rebase

/-! # Classification of configurations with seven points -/

@[expose] public section

namespace Sept
noncomputable section
open Finset Binary
variable {K E ι : Type} [Field K] [CharZero K] [Field E] [CharP E 2]
variable {m : ℕ} {f : Ints K →+* E} {σ : K ≃ₐ[ℚ] K}
variable {x y : ι → K} {u v : ι → E} {a b : K} {A B k l p q : E}
variable [Fintype ι]

theorem UnitData.TT (h : UnitData f σ m x y a b u v false false A B k l p q)
    (hc : Fintype.card ι = 7) (hor : (∃ i, x i = 0) → (∃ i, y i = 0)) :
    OrderedGold a b := by
  classical
  let T := {i : ι // x i ≠ 0 ∧ y i ≠ 0}
  let z (i : T) := (B * A⁻¹) * u i.val
  have H (i : T) := (h.left i.val).axis i.prop.1
  have G (i : T) := (h.right i.val).axis i.prop.2
  have hz : Function.Injective z := fun i j he ↦ Subtype.ext (h.toPrepared.injOn
    (H i) (H j) (G i) (G j) (mul_left_cancel₀ h.fw.nz he))
  let r := (B * A⁻¹) ^ 2
  let s := A⁻¹ ^ 2
  have rows (i : T) : ∃ t j : Bool,
      TraceRow (z i) r s (k + bit t) (l + bit j) (p + bit t * (k ^ 2 + k)) (q + bit j *
        (l ^ 2 + l)) := by
    obtain ⟨t, ht⟩ := h.fw.trace ((H i).jetT h.sq)
    obtain ⟨j, hj⟩ := h.fz.trace ((G i).jetT h.sq)
    rw [h.exact_eq, h.red_eq] at hj
    exact ⟨t, j, ht.norm hj⟩
  choose F J hF using rows
  have hgr : Groups univ z r s k l p q F J := fun i _ ↦ hF i
  have no7 := hgr.noZero hz
  let I := univ.filter (fun i ↦ x i ≠ 0)
  have he : (univ : Finset T).card = (I.filter fun i ↦ y i ≠ 0).card := by
    rw [card_univ]
    unfold I
    rw [filter_filter]
    exact Fintype.card_subtype _
  have hx0 (h0 : ¬∃ i, x i = 0) : I.card = 7 := by
    rw [show I = univ by exact filter_true_of_mem fun i _ h ↦ h0 ⟨i, h⟩, card_univ, hc]
  have hy : ∃ i, y i = 0 := by
    by_contra hn
    rw [he, show (I.filter fun i ↦ y i ≠ 0) = I by exact filter_true_of_mem fun i _ h ↦ hn ⟨i, h⟩,
      hx0 (mt hor hn)] at no7
    omega
  obtain ⟨F', hL⟩ := hgr.rebaseL (h.zeroL hy)
  have hr : r ≠ 0 := pow_ne_zero _ h.fw.nz
  have hs : s ≠ 0 := pow_ne_zero _ h.fz.nz
  obtain ⟨i, hi⟩ := hy
  have hi' : x i ≠ 0 := by
    intro hh
    rw [h.eq, hh, mul_zero, add_zero] at hi
    exact h.nz hi
  have hY : (I.filter (fun i ↦ y i = 0)).card = 1 := by
    apply le_antisymm
    · exact card_le_one.mpr fun k hk j hj ↦
        h.toLine.injY ((mem_filter.mp hk).2.trans (mem_filter.mp hj).2.symm)
    · exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hi'⟩, hi⟩⟩
  have Hc : 1 + (univ : Finset T).card = I.card := by
    rw [he, ← hY]
    exact split_card I (fun i ↦ y i = 0)
  have hx : ∃ i, x i = 0 := by
    by_contra hn
    have H := hx0 hn
    exact hL.six hz hr hs (by omega)
  obtain ⟨J', hR⟩ := hL.rebaseR (h.zeroR hx)
  obtain ⟨j, hj⟩ := hx
  have hX : (univ.filter (fun i ↦ x i = 0)).card = 1 := by
    apply le_antisymm
    · exact card_le_one.mpr fun k hk j hj ↦
        h.inj ((mem_filter.mp hk).2.trans (mem_filter.mp hj).2.symm)
    · exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  have HC : 1 + I.card = 7 := by
    rw [← hX, ← hc, ← card_univ]
    exact split_card univ (fun i ↦ x i = 0)
  have h5 : (univ : Finset T).card = 5 := by omega
  obtain ⟨hr4, hs4, hpair⟩ := hR.five hz hr hs h5
  have hne : ¬(r = 1 ∧ s = 1) := by
    rintro ⟨h1, h2⟩
    rw [h1, h2] at hR
    have hh := hR.small hz (by grind only)
    omega
  have he1 : x i = -a / b := by
    apply (eq_div_iff h.slope).mpr
    rw [h.eq] at hi
    linear_combination hi
  have he2 : y j = a := by rw [h.eq, hj, mul_zero, add_zero]
  have he3 : u i = (B * A⁻¹)⁻¹ := by
    have Hv := (h.right i).red
    rw [hi] at Hv
    have H0 := h.red_eq i
    rw [Hv.unique (atTwo.zero f), mul_zero] at H0
    apply mul_left_cancel₀ h.fw.nz
    rw [mul_inv_cancel₀ h.fw.nz]
    grind only
  have he4 : v j = (A⁻¹)⁻¹ := by
    have Hu := (h.left j).red
    rw [hj] at Hu
    rw [h.rel, Hu.unique (atTwo.zero f), mul_zero, add_zero, inv_inv]
  have ax := (h.left i).axis hi'
  have ay := (h.right j).axis (he2.symm ▸ h.nz)
  rw [he1, he3] at ax
  rw [he2, he4] at ay
  obtain ⟨hx1, hx2⟩ := lift_scaled h.odd h.fw.nz ax hr4
  obtain ⟨hy1, hy2⟩ := lift_scaled h.odd h.fz.nz ay hs4
  rcases mul_eq_zero.mp hpair with e|e
  · have hh : r = 1 := by grind only
    exact Or.inr ⟨hx1 hh, hy2 (fun hh' ↦ hne ⟨hh, hh'⟩)⟩
  · have hh : s = 1 := by grind only
    exact Or.inl ⟨hy1 hh, hx2 (fun hh' ↦ hne ⟨hh', hh⟩)⟩

end
end Sept
