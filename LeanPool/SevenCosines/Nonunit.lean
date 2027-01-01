/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.Prepare
public import LeanPool.SevenCosines.Groups

/-! # Excluding a nonunit intercept -/

@[expose] public section

namespace Sept
noncomputable section
open Finset
variable {K E ι : Type} [Field K] [CharZero K] [Field E] [CharP E 2]
variable {m : ℕ} {f : Ints K →+* E} {σ : K ≃ₐ[ℚ] K}
variable {x y : ι → K} {u v : ι → E} {e d : Bool} {a b : K} {B : E}
variable [Fintype ι]

omit [Fintype ι] in
theorem Prepared.nonunitData (h : Prepared f σ m x y a b u v e d 0 B) :
    ∃ k q t, Factor f σ b⁻¹ B⁻¹ k q ∧
      (∀ i, B⁻¹ * v i = u i) ∧
      ∀ (i : ι) (D G : E), atTwo f (delta σ (x i)) D →
        atTwo f (delta σ (b⁻¹ * y i)) G → G = D + t := by
  obtain ⟨_, _, hj⟩ := h.origJ
  obtain ⟨_, _, hb⟩ := h.slopeJ
  obtain ⟨_, _, hi⟩ := hb.inv h.unitB
  obtain ⟨k, q, hk⟩ := hi.factor (inv_ne_zero h.unitB)
  have he := hi.mul hj
  rw [mul_zero] at he
  have HH : ∃ t c, Jet f σ (b⁻¹ * a) 0 t c := ⟨_, _, he⟩
  obtain ⟨t, c, he⟩ := HH
  refine ⟨k, q, t, hk, fun i ↦ ?_, fun i D G hx hy ↦ ?_⟩
  · rw [h.rel, zero_add, inv_mul_cancel_left₀ h.unitB]
  · have H := (hx.add he.first).add ((h.left i).red.mul he.val)
    rw [mul_zero, add_zero, ← delta_add] at H
    rw [h.eq, mul_add, inv_mul_cancel_left₀ h.slope, add_comm] at hy
    exact hy.unique H

theorem Prepared.nonunitHH (h : Prepared f σ m x y a b u v true true 0 B) :
    Fintype.card ι ≤ 2 := by
  classical
  by_contra! h3
  obtain ⟨k, q, t, hk, hr, he⟩ := h.nonunitData
  have H (i) := (h.left i).sine
  have G (i) := (h.right i).sine
  have hu : Function.Injective u := fun i j he ↦ h.injOn (H i) (H j) (G i) (G j) he
  have hz : Function.Injective (fun i ↦ u i ^ 2) := by
    intro i j hh
    apply hu
    change u i ^ 2 = u j ^ 2 at hh
    grind only
  have hh (i) :
      (k ^ 2 + k) * (u i ^ 2) ^ 2 + (t + 1 + B⁻¹ ^ 2) * u i ^ 2 + t ^ 2 = 0 := by
    obtain ⟨g, hg, hg'⟩ := (H i).jetH h.sq
    obtain ⟨z, hz, hz'⟩ := hk.sine ((G i).jetH h.sq)
    rw [hr] at hz hz'
    have h1 := he i _ _ hg.first (Jet.first hz)
    have h2 : z = g + t + k * u i ^ 2 := by linear_combination (norm := (clear * -; grind only)) h1
    rw [h2] at hz'
    linear_combination (norm := (clear * -; grind only)) hg'+ hz'
  obtain ⟨-, h1,
    h2⟩ := quad univ hz (k ^ 2 + k) (t + 1 + B⁻¹ ^ 2) (t ^ 2) (by simpa) (fun i _ ↦ hh i)
  have hB : B = 1 := by
    have H0 : B⁻¹ = 1 := by grind only
    simpa using H0
  have hy (i) : y i = x i ∨ y i = -x i := by
    have HV := G i
    rw [h.rel, hB, one_mul, zero_add] at HV
    exact HV.same h.odd (H i)
  have Hcard (I : Finset ι) (c : K) (hi : ∀ i ∈ I, y i = c * x i) : I.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi' j hj'
    have h1 := hi i hi'
    have h2 := hi j hj'
    rw [h.eq] at h1 h2
    apply h.inj
    apply mul_left_cancel₀ h.nz
    linear_combination x i * h2 - x j * h1
  let P (i) := y i = x i
  have H1 := Hcard (univ.filter P) 1 (by intro i hi; rw [one_mul]; exact (mem_filter.mp hi).2)
  have H2 := Hcard (univ.filter fun i ↦ ¬P i) (-1) (by
    intro i hi; rw [neg_one_mul]; exact (hy i).resolve_left (mem_filter.mp hi).2)
  have H3 := split_card univ P
  rw [card_univ] at H3
  omega

theorem Prepared.nonunitHT (h : Prepared f σ m x y a b u v true false 0 B) :
    Fintype.card ι ≤ 3 := by
  classical
  by_contra! h4
  obtain ⟨k, q, t, hk, hr, he⟩ := h.nonunitData
  let T := {i : ι // y i ≠ 0}
  have H (i) := (h.left i).sine
  have G (i : T) := (h.right i.val).axis i.prop
  have hu : Function.Injective (fun i : T ↦ u i.val) := fun i j he ↦ Subtype.ext
    (h.injOn (H i.val) (H j.val) (G i) (G j) he)
  have hz : Function.Injective (fun i : T ↦ u i.val ^ 2) := by
    intro i j hh
    apply hu
    change u i.val ^ 2 = u j.val ^ 2 at hh
    change u i.val = u j.val
    grind only
  have hh (i : T) :
      (k ^ 2 + k) * (u i.val ^ 2) ^ 2 + (t + 1 + B⁻¹ ^ 2) *
        u i.val ^ 2 + (t ^ 2 + (B⁻¹ ^ 2) ^ 2) = 0 := by
    obtain ⟨g, hg, hg'⟩ := (H i.val).jetH h.sq
    obtain ⟨z, hz⟩ := hk.trace ((G i).jetT h.sq)
    rw [hr] at hz
    have h1 := he i.val _ _ hg.first (Jet.first hz)
    have h2 : g = t + (k + (if z then 1 else 0)) * u i.val ^ 2 + B⁻¹ ^ 2 := by
      linear_combination (norm := (clear * -; grind only)) h1
    rw [h2] at hg'
    cases z <;> simp only [Bool.false_eq_true, ite_true, ite_false] at hg' <;>
      linear_combination (norm := (clear * -; grind only)) hg'
  have hc : Fintype.card T = (univ.filter fun i ↦ y i ≠ 0).card := Fintype.card_subtype _
  have ht := away univ h.toLine.injY
  rw [card_univ] at ht
  obtain ⟨-, h1, h2⟩ := quad univ hz (k ^ 2 + k) (t + 1 + B⁻¹ ^ 2) (t ^ 2 + (B⁻¹ ^ 2) ^ 2)
    (by rw [card_univ]; omega) (fun i _ ↦ hh i)
  grind only
end
end Sept
