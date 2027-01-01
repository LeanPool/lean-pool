/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.PermRows

/-!
# An explicit family of growing bases

The periods are pairwise coprime and each exceeds the row width. The digit alphabet grows with
the family.
-/

@[expose] public section

namespace FactorBound

/-- Every number of extra permuted rows may be used. The k in the
base-k encoding is part of the construction and grows with the parameters. -/
theorem many_factorials (l a : ℕ) (ha : 0 < a) :
    let t := l.factorial * a
    let n := (l + 1) * t
    let b := 1 + n + n * (t.factorial ^ l)
    let m := 1 + ∑ i : Option (Fin l), (1 + l.factorial * (a + Many.row i))
    ∃ (h : ℕ → Bool) (q : Fin m) (δ : Fin m → Fin b → Fin m) (τ : Fin m → Bool),
      Generates h q δ τ ∧
      ∀ (v : ℕ) (s : Fin v) (f : Fin v → Col b → Option (Fin v)) (out : Fin v → Bool),
        (∀ w, accepts s f out w ↔ equalAt h (w.foldl extend initial)) → t.factorial ^ l ≤ v := by
  let t := l.factorial * a
  have ht : 0 < t := Nat.mul_pos (Nat.factorial_pos l) ha
  have bigger (i : Option (Fin l)) : t < Many.sizes l a i := by
    unfold t Many.sizes
    rw [Nat.mul_add]
    omega
  dsimp only
  rw [Nat.add_comm 1 (∑ i : Option (Fin l), (1 + l.factorial * (a + Many.row i)))]
  exact Many.rows l t ht (Many.sizes l a) bigger (Many.spaced a)

end FactorBound
