/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.FMeasure

/-! # Finite measures and probabilities -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset

variable {I J : Type}

open scoped Classical in
theorem eval_mul_right (μ : FMeasure I) (f : I → ℝ) (a : ℝ) :
    μ.eval (fun i => f i * a) = μ.eval f * a := by
  rw [mul_comm, ← μ.eval_mul]
  exact μ.congr fun _ _ => mul_comm ..

open scoped Classical in
theorem eval_le (P : FProb I) {f : I → ℝ} {a : ℝ} (h : ∀ i, f i ≤ a) : P.eval f ≤ a :=
  (P.mono h).trans_eq (P.eval_const a)

open scoped Classical in
theorem on_supp (μ : FMeasure I) {p : I → Prop}
    (h : ∀ f : I → ℝ, (∀ i, p i → f i = 0) → μ.eval f = 0) :
    ∀ i ∈ μ.supp, p i := by
  intro i hi
  by_contra a
  exact μ.mem_supp_iff.mp hi (h (fun j => if i = j then 1 else 0) fun j hj =>
      ite_eq_right fun (e : i = j) => a (e ▸ hj))

open scoped Classical in
theorem card_bind {μ : FMeasure I} {ν : I → FMeasure J} {n}
    (hν : ∀ i, (ν i).supp.card ≤ n) :
    (μ.bind ν).supp.card ≤ μ.supp.card * n := by
  let s := μ.supp.biUnion fun i => (ν i).supp
  have h : ∀ i ∈ (μ.bind ν).supp, i ∈ s :=
    on_supp _ fun _ hf =>
      (μ.congr fun i hi =>
        ((ν i).congr fun j hj => hf j (mem_biUnion.mpr ⟨i,hi,hj⟩)).trans
        (ν i).eval_zero).trans μ.eval_zero
  exact (card_le_card (fun i => h i)).trans (card_biUnion_le_card_mul _ _ _ (fun i _ => hν i))

variable (I) [Fintype I] [Nonempty I]

open scoped Classical in
/-- The uniform probability on a finite nonempty type. -/
def fair := FProb.uniform (univ : Finset I) univ_nonempty

open scoped Classical in
theorem eval_fair (f) : (fair I).eval f = (∑ i, f i) / Fintype.card I :=
  (FProb.eval_uniform ..)

open scoped Classical in
theorem fair_perm (e : Equiv.Perm I) (f : I → ℝ) :
    (fair I).eval f = (fair I).eval (fun i => f (e i)) := by
  rw [eval_fair,eval_fair,Equiv.sum_comp]

end OAI.NumberTheory.EllipticRank.Particle
