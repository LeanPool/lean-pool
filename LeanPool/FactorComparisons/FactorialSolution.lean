/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Probes

/-!
# A factorial lower bound with a growing base

An accepting continuation makes the prefix live in every correct partial comparator. Distinct
permutations can then be separated by a suitable choice of suffix.
-/

@[expose] public section

namespace FactorBound

variable {k : ℕ}

lemma accept_imp_live {n : ℕ} (s : Fin n) (f : Fin n → Col k → Option (Fin n))
    (out : Fin n → Bool) (d : Col k) (w : List (Col k)) (hit : accepts s f out (d :: w)) :
    ∃ q, f s d = some q := by
  have dead (v : List (Col k)) :
      v.foldl (fun u c => u.bind (fun a => f a c)) (none : Option (Fin n)) = none := by
    induction v with
    | nil => rfl
    | cons x v ih => exact ih
  cases hd : f s d with
  | none =>
    unfold accepts at hit
    rw [List.foldl_cons, Option.bind_some, hd, dead] at hit
    contradiction
  | some q => exact ⟨q, rfl⟩

lemma accepts_congr {n : ℕ} (s : Fin n) (f : Fin n → Col k → Option (Fin n))
    (out : Fin n → Bool) {d e : Col k} (he : f s d = f s e) (w : List (Col k)) :
    accepts s f out (d :: w) ↔ accepts s f out (e :: w) := by
  simp only [accepts, List.foldl_cons, Option.bind_some, he]

open Witness

/-- The base may grow with the size of the generating automaton. -/
theorem factorial_lower (t : ℕ) (ht : 2 ≤ t) :
    let b := 1 + t + t * t.factorial
    ∃ (h : ℕ → Bool) (q : Fin (2 * t + 2))
      (δ : Fin (2 * t + 2) → Fin b → Fin (2 * t + 2)) (τ : Fin (2 * t + 2) → Bool),
      Generates h q δ τ ∧
      ∀ (n : ℕ) (s : Fin n) (f : Fin n → Col b → Option (Fin n)) (out : Fin n → Bool),
        (∀ w, accepts s f out w ↔ equalAt h (w.foldl extend initial)) → t.factorial ≤ n := by
  obtain ⟨P, different, rows⟩ := arrangements t
  obtain ⟨q, δ, τ, gen⟩ := generated ht P
  refine ⟨seq ht P, q, δ, τ, gen, ?_⟩
  intro n s f out correct
  have live (c : Code t) : ∃ z, f s (headCol ht c) = some z := by
    let i : Fin t := ⟨0, by omega⟩
    obtain ⟨r, hr⟩ := probe ht P rows i (P c i)
    exact accept_imp_live s f out _ (zeros ht r) ((correct _).mpr ((hr c).mpr rfl))
  let state (c : Code t) := Classical.choose (live c)
  have hd (c : Code t) : f s (headCol ht c) = some (state c) := Classical.choose_spec (live c)
  have inj : Function.Injective state := by
    intro c d h
    have eq : f s (headCol ht c) = f s (headCol ht d) := by rw [hd, hd, h]
    apply different
    funext i
    obtain ⟨r, hr⟩ := probe ht P rows i (P c i)
    have e := accepts_congr s f out eq (zeros ht r)
    rw [correct, correct] at e
    exact ((hr d).mp (e.mp ((hr c).mpr rfl))).symm
  simpa only [Code, Fintype.card_fin] using Fintype.card_le_of_injective state inj

end FactorBound
