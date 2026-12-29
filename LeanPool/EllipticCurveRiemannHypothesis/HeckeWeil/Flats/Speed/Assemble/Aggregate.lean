/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Common

/-!
# Summing scores
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

variable {m p : ℕ} {I : Type} [Fintype I]

open scoped Classical in
lemma sum_le_max (f : I → Fin (p + 1)) :
    ∑ i, (f i).val ≤ Nat.card I * p := by
  simpa [Nat.card_eq_fintype_card] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Nat.le_of_lt_succ (f i).isLt)

open scoped Classical in
/-- Sum all fields, increasing upper bounds accordingly. -/
def aggregate (s : I → Score m p) :
    Score (Nat.card I * m) (Nat.card I * p) where
  exp := ⟨∑ i, (s i).exp.val, by oom⟩
  room := ⟨∑ i, (s i).room.val, Nat.lt_succ_of_le (sum_le_max _)⟩
  log a b := ⟨∑ i, ((s i).log a b).val, Nat.lt_succ_of_le (sum_le_max _)⟩

open scoped Classical in
@[wire_rule] lemma aggregate_gates :
    Gates (aggregate (m := m) (p := p) (I := I))
      (2 ^ ⌜80⌝ * (1 + Nat.card I) *
        (1 + Nat.clog 2 (Nat.card I) + Nat.clog 2 m + Nat.clog 2 p)) := by
  wire [aggregate]
  oom

open scoped Classical in
lemma aggregate_power (s : I → Score m p) :
    (2 : ℚ) ^ (aggregate s).exp.val = ∏ i, (2 : ℚ) ^ (s i).exp.val := by
  change (2 : ℚ) ^ (∑ i, (s i).exp.val) = _
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih =>
    rw [Finset.sum_insert h, Finset.prod_insert h, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), ih]

open scoped Classical in
lemma aggregate_room (s : I → Score m p) :
    (aggregate s).room.val = ∑ i, (s i).room.val := rfl

open scoped Classical in
lemma aggregate_meter (s : I → Score m p) :
    (aggregate s).meter = ∑ i, (s i).meter := by
  funext a b
  rw [Finset.sum_apply, Finset.sum_apply]
  rfl

open scoped Classical in
lemma aggregate_ticks (s : I → Score m p) :
    ticks (aggregate s).meter = ∑ i, ticks (s i).meter := by
  simp only [aggregate_meter, ticks, Finset.sum_apply]
  rw [Finset.sum_comm (γ := I)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

open scoped Classical in
/-- Score-dependent part of the quotation -/
def fee (c : Scale) (hop : ℕ) (s : Score m p) : ℝ :=
  (toll c : ℝ) * ticks s.meter - s.room.val * (hop : ℝ)

open scoped Classical in
lemma aggregate_fee (c : Scale) (hop : ℕ) (s : I → Score m p) :
    fee c hop (aggregate s) = ∑ i, fee c hop (s i) := by
  simp only [fee, aggregate_ticks, aggregate_room, Nat.cast_sum,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

open scoped Classical in
lemma sum_quote (c : Scale) (hop : ℕ) (base : ℕ) (s : I → Score m p) :
    ∑ i, ((base : ℝ) + fee c hop (s i)) =
      ↑(Nat.card I * base) + fee c hop (aggregate s) := by
  rw [aggregate_fee, Finset.sum_add_distrib]
  simp [Nat.card_eq_fintype_card]

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
