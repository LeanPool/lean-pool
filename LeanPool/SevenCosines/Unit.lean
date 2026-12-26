/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.Prepare
public import LeanPool.SevenCosines.Groups
public import LeanPool.SevenCosines.MixedBound

/-! # Normalization at a unit intercept -/

@[expose] public section

namespace Sept
noncomputable section
open Finset
variable {K E ι : Type} [Field K] [CharZero K] [Field E] [CharP E 2]
variable {m : ℕ} {f : Ints K →+* E} {σ : K ≃ₐ[ℚ] K}
variable {x y : ι → K} {u v : ι → E} {e d : Bool} {a b : K} {A B : E}

/-- The prepared affine configuration after division by the unit intercept. -/
structure UnitData (f : Ints K →+* E) (σ : K ≃ₐ[ℚ] K) (m : ℕ)
    (x y : ι → K) (a b : K) (u v : ι → E) (e d : Bool) (A B : E)
    (k l p q : E) : Prop extends Prepared f σ m x y a b u v e d A B where
  unitA : A ≠ 0
  fw : Factor f σ (b * a⁻¹) (B * A⁻¹) k p
  fz : Factor f σ a⁻¹ A⁻¹ l q
  exact_eq : ∀ i, a⁻¹ * y i = 1 + (b * a⁻¹) * x i
  red_eq : ∀ i, A⁻¹ * v i = 1 + (B * A⁻¹) * u i

theorem Prepared.unit (h : Prepared f σ m x y a b u v e d A B) (ha : A ≠ 0) :
    ∃ k l p q, UnitData f σ m x y a b u v e d A B k l p q := by
  obtain ⟨_, _, hj⟩ := h.origJ
  obtain ⟨_, _, hb⟩ := h.slopeJ
  obtain ⟨_, _, hi⟩ := hj.inv ha
  obtain ⟨k, p, hk⟩ := (hb.mul hi).factor (mul_ne_zero h.unitB (inv_ne_zero ha))
  obtain ⟨l, q, hl⟩ := hi.factor (inv_ne_zero ha)
  refine ⟨k, l, p, q, h, ha, hk, hl, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [h.eq, mul_add, inv_mul_cancel₀ h.nz]; ring
  · rw [h.rel, mul_add, inv_mul_cancel₀ ha]; ring

variable {k l p q : E} [Fintype ι]

theorem UnitData.HH (h : UnitData f σ m x y a b u v true true A B k l p q) :
    Fintype.card ι ≤ 6 := by
  let z (i) := (B * A⁻¹) * u i
  have H (i) := (h.left i).sine
  have G (i) := (h.right i).sine
  have hz : Function.Injective z := fun i j he ↦ h.toPrepared.injOn (H i) (H j) (G i) (G j)
    (mul_left_cancel₀ h.fw.nz he)
  rw [← card_univ]
  apply Binary.hh_bound _ hz k l p q ((B * A⁻¹) ^ 2) (A⁻¹ ^ 2)
  intro i _
  obtain ⟨g, hg, hg'⟩ := h.fw.sine ((H i).jetH h.sq)
  obtain ⟨t, ht, ht'⟩ := h.fz.sine ((G i).jetH h.sq)
  rw [h.exact_eq, h.red_eq] at ht
  rw [h.red_eq] at ht'
  exact ⟨g, t, hg.norm ht, hg', ht'⟩

theorem UnitData.HT (h : UnitData f σ m x y a b u v true false A B k l p q) :
    Fintype.card ι ≤ 6 := by
  classical
  let T := {i : ι // y i ≠ 0}
  let z (i : T) := (B * A⁻¹) * u i.val
  have H (i) := (h.left i).sine
  have G (i : T) := (h.right i.val).axis i.prop
  have hz : Function.Injective z := fun i j he ↦ Subtype.ext (h.toPrepared.injOn
    (H i.val) (H j.val) (G i) (G j) (mul_left_cancel₀ h.fw.nz he))
  let r := (B * A⁻¹) ^ 2
  let s := A⁻¹ ^ 2
  have rows (i : T) : ∃ j : Bool, ∃ g,
      Binary.Normalized (z i) k (l + Binary.bit j) p (q + Binary.bit j * (l ^ 2 + l)) r s g s r 0 ∧
        g ^ 2 = z i ^ 2 * (g + r) := by
    obtain ⟨g, hg, hg'⟩ := h.fw.sine ((H i.val).jetH h.sq)
    obtain ⟨j, hj⟩ := h.fz.trace ((G i).jetT h.sq)
    rw [h.exact_eq, h.red_eq] at hj
    exact ⟨j, g, hg.norm hj, hg'⟩
  choose j hj using rows
  let I := univ.filter (fun i : T ↦ j i = false)
  let J := univ.filter (fun i : T ↦ ¬j i = false)
  have HI : Binary.MGroup z I r s k p l q := by
    intro i hi; simpa [Binary.bit, (mem_filter.mp hi).2] using hj i
  have HJ : Binary.MGroup z J r s k p (l + 1) (q + (l ^ 2 + l)) := by
    intro i hi
    have he : j i = true := by simpa using (mem_filter.mp hi).2
    simpa [Binary.bit, he] using hj i
  obtain ⟨h6, h5⟩ := Binary.mixed_bound I J hz (pow_ne_zero _ h.fw.nz) HI HJ
  have hd : I.card + J.card = Fintype.card T :=
    (split_card _ (fun i : T ↦ j i = false)).trans card_univ
  have hc : Fintype.card T = (univ.filter fun i ↦ y i ≠ 0).card := by
    exact Fintype.card_subtype _
  by_cases hh : ∃ i, y i = 0
  · obtain ⟨i, hi⟩ := hh
    have he : (b * a⁻¹) * x i = -1 := by
      have hh := h.exact_eq i; rw [hi, mul_zero] at hh
      linear_combination -hh
    have hr : (B * A⁻¹) * u i = 1 := by
      have hh := h.red_eq i
      have hv := (h.right i).red
      rw [hi] at hv
      rw [hv.unique (atTwo.zero f)] at hh
      grind only
    obtain ⟨g, hg, hg'⟩ := h.fw.sine ((H i).jetH h.sq)
    rw [he, hr] at hg
    rw [hr] at hg'
    have hJ := (Jet.one f σ).neg
    have hh1 := (Jet.first hg).unique hJ.first
    have hh2 := (Jet.second hg).unique hJ.second
    change g ^ 2 = 1 ^ 2 * (g + r) at hg'
    unfold Binary.D at hh2
    have hKr : r = k ^ 2 + k := by grind only
    have hpr : p = k ^ 2 * r := by
      change p * 1 ^ 4 + k ^ 2 * g ^ 2 + k * 1 ^ 2 * g + r * g = _ at hh2
      grind only
    have Hu := h5 hKr hpr
    have ha := away univ h.toLine.injY
    rw [card_univ] at ha
    omega
  · push Not at hh
    rw [show (univ.filter fun i ↦ y i ≠ 0) = univ by exact filter_true_of_mem fun i _ ↦ hh i,
      card_univ] at hc
    omega
end
end Sept
