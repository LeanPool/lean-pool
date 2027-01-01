/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.CarryStep

/-!
# A total comparator from query profiles

Choose a representative query for each realized profile. The transition and output lemmas make
the choice immaterial along every input word.
-/

@[expose] public section

namespace FactorBound

/-- General upper bound for the synchronized, most-significant-digit-first
    factor equality predicate in any base, with a total output machine. -/
theorem factor_upper {k m : ℕ} (hk : 2 ≤ k) {A : Type}
    (h : ℕ → A) (q : Fin m) (δ : Fin m → Fin k → Fin m) (τ : Fin m → A)
    (H : Generates h q δ τ) :
    let n := m ^ 4 * (2 * m) ^ (8 * m)
    ∃ (start : Fin n) (step : Fin n → Col k → Fin n) (out : Fin n → Bool),
      ∀ w : List (Col k), out (w.foldl step start) = true ↔ equalAt h (w.foldl extend initial) := by
  classical
  obtain ⟨g, d, next, letter⟩ := normalize hk H
  let E := Fintype.equivFinOfCardEq (size_profile m)
  let code := fun a => E (profile A g a)
  let pick := fun s => if e : ∃ a, code a = s then Classical.choose e else initial
  have same (a : Query) : profile A g (pick (code a)) = profile A g a := by
    have e : ∃ u, code u = code a := ⟨a, rfl⟩
    apply E.injective
    unfold pick
    rw [dite_eq_left e]
    exact Classical.choose_spec e
  let step := fun s (b : Col k) => code (extend (pick s) b)
  have trace (w : List (Col k)) (a : Query) :
      w.foldl step (code a) = code (w.foldl extend a) := by
    induction w generalizing a with
    | nil => rfl
    | cons b w ih =>
      have e : step (code a) b = code (extend a b) := congrArg E (congr_extend next (same a) b)
      rw [List.foldl_cons, List.foldl_cons, e, ih]
  refine ⟨code initial, step, fun s => decide (equalAt h (pick s)), ?_⟩
  intro w
  rw [trace]
  exact (decide_eq_true_iff).trans (congr_out letter (same _))

end FactorBound
