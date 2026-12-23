/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.Combine
public import LeanPool.SevenCosines.HH

/-! # Trace and Frobenius-difference identities -/

@[expose] public section

namespace Sept.Binary
noncomputable section
open Finset Polynomial
variable {E ι : Type} [Field E] [CharP E 2]

/-- The quartic coefficient after eliminating lower powers in the T-type trace equations. -/
def A (r s k l p q : E) :=
  let m := k + l
  let d := l + r + s
  p + q + k * m * (1 + m * d) + (k * r + l * s + k) * m ^ 2 + r * m ^ 3

/-- The constant term after eliminating lower powers in the T-type trace equations. -/
def B (r s k l q : E) :=
  let m := k + l
  let d := l + r + s
  k ^ 2 * r ^ 2 + l ^ 2 * s ^ 2 + l * s + r + q + k * d ^ 3 + (k * r + l * s + k) * d ^ 2 + r *
    (d + m * d ^ 2)

/-- The normalized first- and second-difference constraints for two trace axes. -/
def TraceRow (u r s k l p q : E) := Normalized u k l p q r s r s 0 0

theorem tt_reduce {u r s k l p q : E} (h : TraceRow u r s k l p q) :
    (k + l) * u ^ 2 + u + (l + r + s) = 0 ∧ A r s k l p q * u ^ 4 + B r s k l q = 0 := by
  obtain ⟨H, G⟩ := h
  have H' : (k + l) * u ^ 2 + u + (l + r + s) = 0 := by
    linear_combination (norm := (clear * -; grind only)) H
  refine ⟨H', ?_⟩
  let m := k + l
  let d := l + r + s
  have h1 : u ^ 2 = d ^ 2 + m ^ 2 * u ^ 4 := by
    have hu : u = d + m * u ^ 2 := by
      unfold d m; linear_combination (norm := (clear * -; grind only)) H'
    exact (congrArg (·^2) hu).trans (by grind only)
  have h2 : u = d + m * d ^ 2 + m ^ 3 * u ^ 4 := by
    change m * u ^ 2 + u + d = 0 at H'
    linear_combination (norm := (clear * -; grind only)) H' + m * h1
  have h3 : u ^ 3 = d ^ 3 + m * (1 + m * d) * u ^ 4 := by
    change m * u ^ 2 + u + d = 0 at H'
    linear_combination (norm := (clear * -; grind only)) u ^ 2 * H'+ d * h1
  unfold A B
  unfold D at G
  unfold d m at h1 h2 h3
  linear_combination (norm :=
    (clear * -; grind only)) G + k * h3 + (k * r + l * s + k) * h1 + r * h2

theorem tt_bound (I : Finset ι) {x : ι → E} (hx : Function.Injective x) (r s k l p q : E)
    (H : ∀ i ∈ I, TraceRow (x i) r s k l p q) : I.card ≤ 2 := by
  by_contra! h
  exact one_ne_zero (quad I hx (k + l) 1 (l + r + s) h (fun i hi ↦ by
    rw [one_mul]; exact (tt_reduce (H i hi)).1)).2.1

theorem tt_double (I : Finset ι) {x : ι → E} (hx : Function.Injective x) (r s k l p q : E)
    (H : ∀ i ∈ I, TraceRow (x i) r s k l p q) (hc : 1 < I.card) :
    A r s k l p q = 0 ∧ B r s k l q = 0 ∧ k + l ≠ 0 := by
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hc
  obtain ⟨h1, h2⟩ := tt_reduce (H i hi)
  obtain ⟨h3, h4⟩ := tt_reduce (H j hj)
  have hne := hx.ne hij
  have h4ne : x i ^4 - x j ^4 ≠ 0 := by
    rw [show x i ^ 4 - x j ^ 4 = (x i - x j) ^ 4 by grind only]
    exact pow_ne_zero _ (sub_ne_zero.mpr hne)
  have ha : A r s k l p q = 0 := by
    apply mul_right_cancel₀ h4ne
    linear_combination h2 - h4
  rw [ha, zero_mul, zero_add] at h2
  exact ⟨ha, h2, by intro h; rw [h, zero_mul,
    zero_add] at h1 h3; exact hne (add_right_cancel (h1.trans h3.symm))⟩

theorem tt_single {u r s k l p q : E} (h : TraceRow u r s k l p q) :
    (k + l) ^ 4 * (B r s k l q) ^ 2 + A r s k l p q * B r s k l q + (l + r + s) ^ 4 *
      (A r s k l p q) ^ 2 = 0 := by
  obtain ⟨h1, h2⟩ := tt_reduce h
  have h3 : B r s k l q = A r s k l p q * u ^ 4 := by
    linear_combination (norm := (clear * -; grind only)) h2
  rw [h3]
  have h4 := congrArg (·^4) h1
  linear_combination (norm := (clear * -; grind only)) (A r s k l p q) ^ 2 * h4

theorem tt_need (I : Finset ι) {x : ι → E} (hx : Function.Injective x) (r s l q i j : E)
    (H : ∀ a ∈ I,
      TraceRow (x a) r s (r + i) (l + j) (r ^ 4 + r ^ 2 + i * (r ^ 2 + r)) (q + j * (l ^ 2 + l))) :
    TT.need I.card r s l q i j := by
  have coefficientA :
      A r s (r + i) (l + j) (r ^ 4 + r ^ 2 + i * (r ^ 2 + r)) (q + j * (l ^ 2 + l)) =
        TT.aa r s l i j + q := by
    unfold A TT.aa TT.m TT.d
    ring
  have coefficientB :
      B r s (r + i) (l + j) (q + j * (l ^ 2 + l)) = TT.bb r s l i j + q := by
    unfold B TT.bb TT.m TT.d
    ring
  constructor
  · intro hn
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < I.card by omega)
    have h := tt_single (H a ha)
    rw [coefficientA, coefficientB] at h
    exact h
  · intro hn
    obtain ⟨ha, hb, hc⟩ := tt_double I hx _ _ _ _ _ _ H (by omega)
    rw [coefficientA] at ha
    rw [coefficientB] at hb
    exact ⟨ha, hb, hc⟩

end
end Sept.Binary
