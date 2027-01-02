/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Frobenius
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Divisor
public import LeanPool.EllipticCurveModularity.RankCircuits.Analytic.Hartley
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.API
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

/-! # Consequences of `PlaceAPI` -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module Filter Real

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

section
variable {F : Type} [Field F] [NumberField F]

lemma Divisor.small (a : Divisor F) (ha : adelicCost F ≤ a.deg) :
    ∃ x ≠ 0, a.Cost x := by
  simpa only [Cost, sub_zero] using PlaceAPI.approx a ha (fun _ => 0) (by simp) (by simp)

lemma exists_num_den (x : F) :
    ∃ a b : 𝓞 F, b ≠ 0 ∧ (a:F) = b * x ∧
      (∀ σ : Arch F, ‖σ a‖ ≤ exp (ht x + adelicCost F)) ∧
      (∀ σ : Arch F, ‖σ b‖ ≤ exp (ht x + adelicCost F)) := by
  let r := ht x + adelicCost F
  obtain ⟨b,hb,h⟩ := (Divisor.arch r - Divisor.bill x).small (by simp [r, Divisor.ht_eq])
  have hbx := h.mul (Divisor.cost_bill x)
  rw [sub_add_cancel, Divisor.cost_arch] at hbx
  have hb' := Divisor.cost_arch.mp (h.mono (sub_le_self _ (Divisor.bill_nonneg x)))
  refine ⟨⟨_,hbx.1⟩, ⟨_,hb'.1⟩, ?_, rfl, hbx.2, hb'.2⟩
  exact fun hn => hb (congrArg Subtype.val hn)

end

end OAI.NumberTheory.RankCircuits
