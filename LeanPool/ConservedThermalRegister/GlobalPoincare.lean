/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.GlobalRaw

/-! # Full native array Metropolis gap, including crossing moves -/

@[expose] public section

noncomputable section
namespace C200.Physical.Patch.Array
open Finset Jump
open scoped ENNReal NNReal

/-- Row form comparison with arbitrary nonnegative additional columns and possibly unequal
physical proposal frequencies. Every actual local label must get at least w₀ per tick. -/
theorem weighted_rows {J : Type*} [Finite J] (ns : List ℕ) (u : ℝ) {T : ℝ} (hT : 0 < T)
    (w : PMF (Label ns ⊕ J)) (extra : J → Fin (lengthSum ns) → ℤ) (w₀ : ℝ≥0∞)
    (lower : ∀ i, w₀ ≤ w (.inl i)) (f : (Fin (lengthSum ns) → ℤ) → ℝ) :
    (w₀ * 2⁻¹) * arrayForms u T ns (fun x => f (flatten ns x)) ≤
      jumpEnergy (gibbsProduct u T) (nativeK u T w (Sum.elim (col ns) extra)) f :=
  by
  let : Fintype J := Fintype.ofFinite J
  rw [← actual_form, ← ENNReal.tsum_mul_left]
  apply tsum_le_tsum; intro x
  unfold nativeK
  dsimp only
  rw [show (∑' y, _) = _ from
      row_energy (gibbsProduct u T) w (Sum.elim (col ns) extra) f x (gibbs_valid u hT x).1
        (gibbs_valid u hT x).2]
  rw [tsum_fintype, Fintype.sum_sum_type, mul_sum]
  apply le_trans _ le_self_add
  apply sum_le_sum; intro i _
  change w₀ * 2⁻¹ * signed _ _ _ _ ≤ w (.inl i) * (2⁻¹ * signed _ _ _ _)
  rw [mul_assoc]; exact mul_le_mul_left (lower i) _

/-- Physical signed-row Poincaré comparison in original coordinates for the complete array;
no quadratic or read-kernel comparison is supplied as a premise. The polynomial clock
normalization w₀ is outside the spacing exponential. -/
theorem global_kernel_bound {J : Type*} [Finite J] {d m : ℕ} (hm : 0 < m) (hd : m ≤ d)
    (u : ℝ) {T : ℝ} (hT : 0 < T) (w : PMF (Label (design d m) ⊕ J))
    (extra : J → Fin (lengthSum (design d m)) → ℤ) (w₀ : ℝ≥0∞)
    (lower : ∀ i, w₀ ≤ w (.inl i)) (f : (Fin (lengthSum (design d m)) → ℤ) → ℝ) :
    let L := 5 * (1 + d / m)
    (w₀ * 2⁻¹ * ee (-(225 * L) / (2 * T))) * spread (gibbsProduct u T) f ≤
    ((4 * ENNReal.ofReal (hardyFactor (tailR T))) * (15872 : ℝ≥0∞) ^ L) *
      jumpEnergy (gibbsProduct u T) (nativeK u T w (Sum.elim (col _) extra)) f := by
  let ns := design d m
  have h := designed_array_gap hm hd u hT (fun x => f (flatten ns x))
  rw [←flatten_spread] at h
  have j := weighted_rows ns u hT w extra w₀ lower f
  calc
    _ = (w₀*2⁻¹) * (ee _ * spread (gibbsProduct u T) f) := by rw [mul_assoc]
    _ ≤ (w₀*2⁻¹) * (_ * arrayForms u T ns (fun x => f (flatten ns x))) := mul_le_mul_right h _
    _ = _ * ((w₀*2⁻¹) * arrayForms u T ns (fun x => f (flatten ns x))) := by ac_rfl
    _ ≤ _ := mul_le_mul_right j _

/-- Two missing consecutive 2,-1,2 triples straddle every interface. -/
abbrev Crossing (ns : List ℕ) :=
  Fin (ns.length - 1) × Fin 2

/-- At a patch interface b, the crossing triples start exactly at b-2 or b-1. -/
def crossingCol (ns : List ℕ) (i : Crossing ns) (j : Fin (lengthSum ns)) : ℤ :=
  trip (delta j.val) ((lengthSum (ns.take (i.1.val + 1)) - 2) + i.2.val)

/-- Count all original within-patch triple labels and all three physical contacts per patch.
-/
theorem internal_card (ns : List ℕ) : Fintype.card (Label ns) = lengthSum ns + ns.length := by
  induction ns with
  | nil => change Fintype.card (Fin 0) = 0; exact Fintype.card_fin 0
  | cons n ns ih =>
    change Fintype.card (Column n ⊕ Label ns) = _
    rw [Fintype.card_sum, ih]
    simp [Column, lengthSum]; omega

/-- The entire designed proposal bank, with no dropped crossing triples, has only linearly
many labels. In fact the exact count is d+3s for s patches, at most d+m+2. -/
theorem bank_card {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) :
    Fintype.card (Label (design d m) ⊕ Crossing (design d m)) = d + 3 * (design d m).length ∧
      Fintype.card (Label (design d m) ⊕ Crossing (design d m)) ≤ d + m + 2 :=
  by
  obtain ⟨len, np, budget, de, _⟩ := design_size hm hd
  have de' : lengthSum (design d m) = d + 2 := de
  simp only [Fintype.card_sum, internal_card, Fintype.card_prod, Fintype.card_fin, de']
  omega
end C200.Physical.Patch.Array
