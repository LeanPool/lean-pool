/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.BinaryProbe

/-!
# A product lower bound in base two

The Chinese remainder theorem supplies a live prefix for each phase vector. Every pair of
different vectors has a distinguishing continuation.
-/

@[expose] public section

namespace FactorBound

/-- Distinct live left quotients require distinct states even in a partial recognizer. -/
lemma partial_lower {k n : ℕ} {X : Type} [Fintype X] {h : ℕ → Bool}
    (v : X → List (Col k))
    (live : ∀ x, ∃ w, equalAt h ((v x ++ w).foldl extend initial))
    (sep : ∀ x y, x ≠ y → ∃ w, ¬ equalAt h ((v x ++ w).foldl extend initial) ∧
      equalAt h ((v y ++ w).foldl extend initial))
    (s : Fin n) (f : Fin n → Col k → Option (Fin n)) (out : Fin n → Bool)
    (correct : ∀ w, accepts s f out w ↔ equalAt h (w.foldl extend initial)) :
    Fintype.card X ≤ n := by
  let next (a : Option (Fin n)) (d : Col k) := a.bind (fun z => f z d)
  have fail (w : List (Col k)) : w.foldl next none = none := by
    induction w with
    | nil => rfl
    | cons d w ih => exact ih
  let reach (x : X) := (v x).foldl next (some s)
  have test (x : X) (w : List (Col k)) :
      ((w.foldl next (reach x)).any out = true) ↔ equalAt h ((v x ++ w).foldl extend initial) := by
    have e := correct (v x ++ w)
    unfold accepts at e
    rw [List.foldl_append] at e
    exact e
  have exists_state (x : X) : ∃ z, reach x = some z := by
    obtain ⟨w, hw⟩ := live x
    have acc := (test x w).mpr hw
    cases e : reach x with
    | none => rw [e, fail] at acc; contradiction
    | some z => exact ⟨z, rfl⟩
  let state (x : X) := Classical.choose (exists_state x)
  have eqn (x : X) : reach x = some (state x) := Classical.choose_spec (exists_state x)
  have inj : Function.Injective state := by
    intro x y he
    by_contra diff
    obtain ⟨w, deny, hit⟩ := sep x y diff
    apply deny
    apply (test x w).mp
    rw [eqn, he, ← eqn]
    exact (test y w).mpr hit
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective state inj

/-- Fixed binary input and binary output. A partial factor recognizer needs
at least the product of the pairwise coprime cycle lengths. -/
theorem binary_lower (t : ℕ)
    (p : Fin t → ℕ) (hp : ∀ i, 2 ≤ p i)
    (cop : ∀ i j, i ≠ j → (p i).Coprime (p j)) :
    let m := (∑ i, p i) + t + 3
    ∃ (h : ℕ → Bool) (q : Fin m) (δ : Fin m → Fin 2 → Fin m) (τ : Fin m → Bool),
      Generates h q δ τ ∧
      ∀ (n : ℕ) (s : Fin n) (f : Fin n → Col 2 → Option (Fin n)) (out : Fin n → Bool),
        (∀ w, accepts s f out w ↔ equalAt h (w.foldl extend initial)) → (∏ i, p i) ≤ n := by
  obtain ⟨q, δ, τ, gen⟩ := Binary.generate p hp
  refine ⟨Binary.seq p, q, δ, τ, gen, ?_⟩
  intro n s f out correct
  have : ∀ i, NeZero (p i) := fun i => ⟨by have := hp i; omega⟩
  obtain ⟨v, live, sep⟩ := Binary.lanes p hp cop
  simpa only [FactorBound.Phases, Fintype.card_pi, ZMod.card] using
    partial_lower v live sep s f out correct

end FactorBound
