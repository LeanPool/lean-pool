/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Growth

/-!
# Extra states beyond the two boundary layers

Sum the credits and realize the result for partial deterministic comparators.
-/

@[expose] public section

namespace MarkerWindows

open FactorBound FactorBound.PowerTests
variable {p k R : ℕ}

/-- Correction for L intermediate levels, using truncated subtraction. -/
def credit (p k L : ℕ) := 5*L - if k = 2 ∧ 2 ∣ p then 1 else 0

/-- All possible state counts of correct partial deterministic comparators. -/
def sizes (p k : ℕ) := {m : ℕ |
  ∃ (s : Fin m) (f : Fin m → Col k → Option (Fin m)) (b : Fin m → Bool),
    ∀ w, accepts s f b w ↔ equalAt (mark p) (w.foldl extend initial)}

theorem all_levels (hp : 3 ≤ p) (hk : 2 ≤ k) (big : p ≤ k ^ R) (L : ℕ)
    (l : k ^ L + 2 ≤ p) :
    baseline p k R + credit p k L ≤ (levels p k L).ncard := by
  induction L with
  | zero => simp [credit, base_card hp hk big]
  | succ L ih =>
    have z := growth hp hk big l
    have t := Nat.pow_le_pow_right (n:=k) (by omega) (show L ≤ L+1 by omega)
    specialize ih (by omega)
    unfold credit at *
    unfold common at z
    by_cases e : k = 2 ∧ 2 ∣ p
    · cases L <;> simp only [e, and_true, not_true_eq_false, ↓reduceIte, Nat.succ_ne_zero,
        not_false_eq_true] at * <;> omega
    simp only [e, and_false, not_false_eq_true, ↓reduceIte] at *
    omega

theorem achieves (hp : 3 ≤ p) (hk : 2 ≤ k) :
    Nat.card (Set.range (residual k p)) ∈ sizes p k := by
  obtain ⟨s, f, b, h⟩ := residual_upper hk (show 0 < p by omega)
  let g := fun i d => some (f i d)
  have u (w : List (Col k)) (i) :
      w.foldl (fun (x : Option _) d => x.bind fun a => g a d) (some i) =
        some (w.foldl f i) := by
    induction w generalizing i with
    | nil => rfl
    | cons a w ih => exact ih _
  refine ⟨s, g, b, fun w => ?_⟩
  rw [accepts, u]
  exact h w

theorem minimal (hp : 3 ≤ p) (hk : 2 ≤ k) :
    IsLeast (sizes p k) (Nat.card (Set.range (residual k p))) := by
  refine ⟨achieves hp hk, ?_⟩
  rintro _ ⟨s, f, b, h⟩
  exact residual_lower (by omega) hk s f b h

end MarkerWindows
