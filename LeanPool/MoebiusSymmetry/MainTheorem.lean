/-
Copyright (c) 2026 Carlo Perassi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carlo Perassi
-/
module

public import LeanPool.MoebiusSymmetry.MainBound

/-!
# The sharp `4n` bound: statement

Theorem 4 of `paper/moebius_symmetry_bound.tex` and the existential consequence of Theorem 8, as one
statement, with no cited input as a hypothesis. Theorem 8 for its explicit polynomial is proved
separately: `sharp_standing`, `sharp_realLocus_infinite`, `isSymmetry_sharpGroup` and
`sharp_group_card`. Frozen before the proof; the statement is not to be edited afterwards.
The note is AI-assisted and not refereed.
-/

@[expose] public section

namespace MoebiusSymmetry.Main

open MvPolynomial

/-- **The sharp `4n` bound.**

*Bound.* Let `P` be the equation of an irreducible curve of bidegree `(n, n)`, `n ≥ 2`, real for
`τ`, and let `F` be a finite group of Möbius and anti-Möbius maps preserving it, whose holomorphic
part `H` is cyclic or dihedral. Then `|F| ≤ 4n`. More precisely, if `N` is the largest order of an
element of `H`, then `|F| ≤ 4N` when `N ≤ n`, and when `N > n` the number `N` is even,
`N ≤ 2n - 2` and `|F| ≤ 2N`.

*Sharpness.* For every `n ≥ 2` there are such a curve, with infinitely many real points, and such a
group, with holomorphic part dihedral of order `2n`, for which `|F| = 4n`. -/
theorem sharp_four_n_bound :
    (∀ (n : ℕ) (P : MvPolynomial (Fin 2) ℂ), IsRealCurve n P →
      ∀ F : Subgroup (Equiv.Perm (OnePoint ℂ)), Finite F → (∀ f ∈ F, IsSymmetry n P f) →
        (IsCyclic (holomorphicPart F) ∨
          ∃ k : ℕ, Nonempty (holomorphicPart F ≃* DihedralGroup k)) →
        Nat.card F ≤ 4 * n ∧
        ∀ N : ℕ, IsGreatest {m | ∃ h ∈ holomorphicPart F, orderOf h = m} N →
          (N ≤ n → Nat.card F ≤ 4 * N) ∧
          (n < N → Even N ∧ N + 2 ≤ 2 * n ∧ Nat.card F ≤ 2 * N)) ∧
    (∀ n : ℕ, 2 ≤ n →
      ∃ P : MvPolynomial (Fin 2) ℂ, IsRealCurve n P ∧ (realPoints P).Infinite ∧
        ∃ F : Subgroup (Equiv.Perm (OnePoint ℂ)), Finite F ∧ (∀ f ∈ F, IsSymmetry n P f) ∧
          Nonempty (holomorphicPart F ≃* DihedralGroup n) ∧ Nat.card F = 4 * n) :=
  ⟨fun _ _ hP F hfin hF hH => bound hP F hfin hF hH, fun _ hn => sharpness _ hn⟩

end MoebiusSymmetry.Main
