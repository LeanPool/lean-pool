/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Shannon entropy on finite alphabets

The source type is usually `Finite`, not `Fintype`; equations with sums can use
a chosen `Fintype` or the `tsum` version. The output type needn't be finite.

The usual probabilistic interpretation is for nonempty sources. With empty
source our probabilities and entropies are zero and `Uniform` is automatic.
Entropy uses natural logs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Information
open Real Finset
open scoped BigOperators

variable {A α : Type*}

open scoped Classical in
/-- Probability of a predicate under the uniform distribution on the source type. -/
@[no_expose] def prob (p : A → Prop) : ℝ :=
  Nat.card {a // p a} / (Nat.card A : ℝ)

lemma prob_def (p : A → Prop) : prob p = Nat.card {a // p a} / (Nat.card A : ℝ) := by
  rw [prob]

open scoped Classical in
/-- Probability mass of a fiber. -/
def mass (f : A → α) (i : α) : ℝ := prob fun a => f a = i

open scoped Classical in
/-- Uniform output when the source is uniform. -/
def Uniform (f : A → α) : Prop :=
  ∀ i : α, Nat.card {a // f a = i} * Nat.card α = Nat.card A

open scoped Classical in
/-- Shannon entropy of an observation, under uniform input. -/
@[no_expose] def info (f : A → α) : ℝ :=
  (∑' a, -Real.log (mass f (f a))) / (Nat.card A : ℝ)

lemma info_def (f : A → α) :
    info f = (∑' a, -Real.log (mass f (f a))) / (Nat.card A : ℝ) := by
  rw [info]

open scoped Classical in
lemma info_eq_expect [Fintype A] (f : A → α) :
    info f = 𝔼 a, -Real.log (mass f (f a)) := by
  simp only [info, Fintype.expect_eq_sum_div_card, tsum_fintype, Nat.card_eq_fintype_card]

open scoped Classical in
lemma prob_eq_expect [Fintype A] (p : A → Prop) [DecidablePred p] :
    prob p = 𝔼 a, if p a then (1 : ℝ) else 0 := by
  simp [prob, Fintype.expect_eq_sum_div_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

open scoped Classical in
lemma prob_nonneg (p : A → Prop) : 0 ≤ prob p := by rw [prob_def]; positivity

open scoped Classical in
lemma mass_nonneg (f : A → α) (i : α) : 0 ≤ mass f i := prob_nonneg _

variable [Finite A]

open scoped Classical in
lemma prob_pos {p : A → Prop} {a : A} (ha : p a) : 0 < prob p := by
  have : Nonempty A := ⟨a⟩
  have : Nonempty {a // p a} := ⟨⟨a, ha⟩⟩
  rw [prob_def]
  exact div_pos (by exact_mod_cast Nat.card_pos) (by exact_mod_cast Nat.card_pos)

open scoped Classical in
lemma prob_le_one (p : A → Prop) : prob p ≤ 1 := by
  rw [prob_def]
  exact div_le_one_of_le₀
    (by exact_mod_cast Nat.card_le_card_of_injective _ (@Subtype.val_injective A p))
    (Nat.cast_nonneg _)

open scoped Classical in
lemma mass_pos (f : A → α) (a : A) : 0 < mass f (f a) := prob_pos (a := a) rfl

open scoped Classical in
lemma mass_le_one (f : A → α) (i : α) : mass f i ≤ 1 := prob_le_one _

open scoped Classical in
lemma info_nonneg (f : A → α) : 0 ≤ info f := by
  rw [info_def]
  exact div_nonneg (tsum_nonneg fun _ => neg_nonneg.mpr
    (log_nonpos (mass_nonneg _ _) (mass_le_one _ _))) (Nat.cast_nonneg _)

open scoped Classical in
lemma prob_mono {p q : A → Prop} (h : ∀ a, p a → q a) : prob p ≤ prob q := by
  let := Fintype.ofFinite A
  rw [prob_eq_expect, prob_eq_expect]
  refine Finset.expect_le_expect fun a _ => ?_
  by_cases ha : p a
  · simp [ha, h a ha]
  · rw [ite_eq_right ha]; split <;> norm_num

end OAI.NumberTheory.HeckeWeil.Information
