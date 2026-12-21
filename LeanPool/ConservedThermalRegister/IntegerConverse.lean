/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.DiagonalBound
public import LeanPool.ConservedThermalRegister.IntegerOriginBound

/-! # Integer Converse -/

@[expose] public section
namespace C200.Physical
open Finset U3
open scoped ENNReal
noncomputable section

/-- Componentwise countable observation of iid rows has the actual product of
the pushforwards, including infinitely many raw preimages at each row. -/
theorem epush_iid {A B : Type*} (p : A → ℝ≥0∞) (f : A → B) (K : ℕ) (y : Fin K → B) :
    epush (fun v : Fin K → A => ∏ i, p (v i)) (fun v => f ∘ v) y = ∏ i, epush p f (y i) := by
  classical
  unfold epush
  rw [← product_tsum K (fun i a => if f a = y i then p a else 0)]
  apply tsum_congr; intro v
  rw [Fintype.prod_ite_zero]
  simp only [funext_iff, Function.comp_apply]
  split <;> rfl

/-- Index interchange between independent full integer columns and full read rows
preserves the native experiment: it pushes forward to independent Q-charge draws. -/
theorem column_charge_eval (d K : ℕ) (w : ℤ → ℝ≥0∞) (H : (Fin K → G d) → ℝ≥0∞) :
    (∑' X : Fin d → Fin K → ℤ, (∏ i, colMass w K (X i)) * H (fun k => Q (fun i => X i k))) =
      ∑ z : Fin K → G d, (∏ k, integerCharge w d (z k)) * H z :=
  by
  classical
  let p : (Fin d → ℤ) → ℝ≥0∞ := rawIntegerMass w
  let T := Equiv.piComm (fun (_ : Fin K) (_ : Fin d) => ℤ)
  rw [← T.tsum_eq (fun X => (∏ i, colMass w K (X i)) * H (fun k => Q (fun i => X i k)))]
  have h :=
    epush_eval (fun x : Fin K → (Fin d → ℤ) => ∏ k, p (x k)) (fun x => (Q (d := d)) ∘ x) H
  rw [tsum_fintype] at h
  simp_rw [epush_iid p] at h
  change _ = ∑ z : Fin K → G d, (∏ k, epush p (Q (d := d)) (z k)) * H z
  rw [h]; apply tsum_congr; intro x
  change (∏ i, ∏ k, w (x k i)) * _ = (∏ k, ∏ i, w (x k i)) * _
  rw [prod_comm]; rfl

/-- A finite-outcome, randomized origin decision has success bounded by the peak
of any feasible diagonal matching in the actual K-full-charge experiment. -/
theorem matching_converse (w : ℤ → ℝ≥0∞) (hw : ∑' n, w n = 1) (d K : ℕ)
    (t : (Fin K → ℤ) → ℝ≥0∞) (ok : ∀ v, t (v - 1) + t v ≤ colMass w K v)
    (D : (Fin K → G d) → G d → ℝ≥0∞) (hn : ∀ y, ∑ g, D y g ≤ 1) :
    experiment K (chargeMass w d) (fun g y => (D y g).toReal) ≤
      (1 - (∑' v, t v)).toReal ^ d :=
  by
  classical
  have fnorm : ∑' v, colMass w K v = 1 := by
    unfold colMass
    rw [product_tsum K (fun _ n => w n)]; simp [hw]
  have h := raw_origin_converse (colMass w K) t fnorm ok D hn
  let H := fun z : Fin K → G d => ∑ g, D (fun k => g - z k) g
  have cur := column_charge_eval d K w H
  change
    (∑' X : Fin d → Fin K → ℤ, (∏ i, colMass w K (X i)) * H (fun k => Q (fun i => X i k))) ≤
      _ at h
  rw [cur] at h
  have fD (y : Fin K → G d) (g) : D y g ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((single_le_sum (f := D y) (fun _ _ => zero_le) (mem_univ g)).trans (hn y))
  have fP (z : Fin K → G d) : ∏ k, integerCharge w d (z k) ≠ ∞ :=
    ENNReal.prod_ne_top (fun _ _ => finite_atom _ (integerCharge_norm w hw d) _)
  have fH (z : Fin K → G d) : H z ≠ ∞ := ENNReal.sum_ne_top.mpr (fun g _ => fD _ g)
  have fr : (1 - (∑' v, t v)) ^ d * (Fintype.card (G d) : ℝ≥0∞) ≠ ∞ := by finiteness
  have h' := ENNReal.toReal_mono fr h
  rw [ENNReal.toReal_sum (fun z _ => ENNReal.mul_ne_top (fP z) (fH z))] at h'
  have readH (z : Fin K → G d) : (H z).toReal = ∑ g, (D (fun k => g - z k) g).toReal :=
    ENNReal.toReal_sum (fun g _ => fD _ g)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, readH] at h'
  simp only [mul_sum] at h'
  unfold experiment likelihood chargeMass
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card (G d))).2
  rw [sum_comm]; exact h'

end
end C200.Physical
