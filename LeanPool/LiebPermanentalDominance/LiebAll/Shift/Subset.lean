/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Deterministic
public import LeanPool.LiebPermanentalDominance.LiebAll.Response.Basic

/-! # Shifting a principal set in the original ambient Gram space -/

public section
namespace Lieb.Shift
open Real Finset Matrix MeasureTheory Lieb.Frame
open scoped ComplexOrder

variable {n : ℕ} {V : Mat n} {w : Fin n → ℂ}

/-- Existence of a shift witness meeting both the response and probability bounds at every
nonnegative shift. -/
@[expose] def Calibrated : Prop :=
  ∀ u : ℝ, 0 ≤ u → ∃ p : Witness u, exp (Response.f u) ≤ p.G 1 ∧ Response.g u ≤ p.prob

theorem support (hd : ∀ i, (V * Vᴴ) i i = 1)
    (S : Finset (Fin n)) {q : Fin n → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hu : ∀ i, q i ≤ 1) (hz : ∀ i ∉ S, q i = 0) :
    (thin (V * Vᴴ) q).permanent.re ≤ principal (V * Vᴴ) S := by
  let r := fun i => if i ∈ S then (1:ℝ) else 0
  have hl (i) : q i ≤ r i := by
    by_cases h : i ∈ S
    · simpa [r,h] using hu i
    · simp [r,h,hz i h]
  have ht (i) : r i ≤ 1 := by unfold r; split <;> simp
  refine (thin_mono (posSemidef_self_mul_conjTranspose V) hd hq hl ht).trans_eq ?_
  rw [← (integral_thin V (fun i => (hq i).trans (hl i)) ht).2, ← (principal_integral V S).2]
  congr 1
  funext z
  have he : univ.filter (fun i => i ∈ S) = S := by ext; simp
  unfold integrand
  conv_rhs => rw [← he,prod_filter]
  apply prod_congr rfl
  intro i _
  by_cases h : i ∈ S <;> simp [r,h]

/-- The constant-factor witness with zero interpolation and zero defect. -/
noncomputable def inactive (u : ℝ) : Witness u :=
  ⟨0,1,0,fun _ => 0,le_rfl,zero_le_one,one_pos,le_rfl,⟨0,by simp⟩,
    ⟨measurable_const,fun _ => by simp,fun _ => by simp⟩,fun r _ => ⟨1,by simp⟩⟩

theorem subset (hc : Calibrated) (hd : ∀ i, (V * Vᴴ) i i = 1) (w : Fin n → ℂ)
    (S : Finset (Fin n)) :
    exp (-Phase.energy w + ∑ i ∈ S, Response.f (‖(V *ᵥ w) i‖^2)) ≤ principal (V * Vᴴ) S := by
  let u := fun i => ‖(V *ᵥ w) i‖^2
  choose p hp _ using fun i => hc (u i) (sq_nonneg _)
  let P := fun i => if i ∈ S then p i else inactive (u i)
  have h := (product_thin (w := w) hd P).trans (support hd S (fun i => (P i).ht)
    (fun i => (P i).hu) (by intro i hi; simp [P,hi,inactive]))
  have ha := one_le_permanent_of_corr (thin_psd V (q := fun i => (P i).prob)
    (fun i => (P i).prob_mem.2)) (thin_diag hd (fun i => (P i).prob_mem.1))
  rw [exp_add, exp_sum]
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  refine le_trans ?_ (le_mul_of_one_le_right (prod_nonneg fun i _ =>
    ((P i).pos zero_le_one).le) ha)
  have he : univ.filter (fun i => i ∈ S) = S := by ext; simp
  conv_lhs => rw [← he,prod_filter]
  refine prod_le_prod₀ (fun i _ => by split <;> positivity) fun i _ => ?_
  by_cases hi : i ∈ S
  · simpa only [hi,P,ite_true] using hp i
  · simp [P,hi,inactive,Witness.G]

end Lieb.Shift
