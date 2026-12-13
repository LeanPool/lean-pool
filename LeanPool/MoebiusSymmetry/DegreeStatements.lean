/-
Copyright (c) 2026 Carlo Perassi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carlo Perassi
-/
module

public import LeanPool.MoebiusSymmetry.TableStatements
public import Mathlib.Data.Finset.Insert
public import Mathlib.Algebra.Ring.Parity

/-!
# Frozen statements, Theorem 21 (polyhedral groups), the degree arithmetic

Frozen on 2026-12-11 (commit eb01cf4), before any proof. The statements are
unchanged since; only proof bodies and the helper `MoebiusSymmetry.Degree.inS_iff`
were added, the same day. Rule 5 of `ONBOARDING_PROMPT.md`: a
frozen statement that turns out false is dropped and reported, never silently
edited.

The necessity argument of Theorem 21 works with the invariant monomials
`a₃^α b₄^β D₆^ε` (`T`) and `I₆^a I₁₀^b I₁₅^e` (`I`), using facts 1 to 3 of Section 5
(invariant theory, cited, not formalized). What is formalized here is the
arithmetic that turns those facts into the degree lists of the table:

* `thm21_deg34`: the degrees `3α + 4β` are all `n` except `1, 2, 5`.
* `thm21_I_list`: `n ≥ 15` with `n ∈ S` (`n` even) or `n ∈ 15 + S` (`n` odd) is
  exactly the list of type `I`.
* `thm21_Ih_list`: `n ∈ S`, `n ≥ 6`, is exactly `{6, 10, 12}` and the even `n ≥ 16`.
-/

@[expose] public section

namespace MoebiusSymmetry

/-! ## Proof helpers (added after freezing) -/

namespace Degree

lemma inS_iff (n : ℕ) :
    InS n ↔ n = 0 ∨ n = 6 ∨ n = 10 ∨ n = 12 ∨ (n % 2 = 0 ∧ 16 ≤ n) := by
  constructor
  · rintro ⟨a, b, rfl⟩
    by_cases h : 6 * a + 10 * b < 16
    · obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
      all_goals omega
    · omega
  · rintro (rfl | rfl | rfl | rfl | ⟨h2, h16⟩)
    · exact ⟨0, 0, rfl⟩
    · exact ⟨1, 0, rfl⟩
    · exact ⟨0, 1, rfl⟩
    · exact ⟨2, 0, rfl⟩
    · have hk : (n / 2) % 3 = 0 ∨ (n / 2) % 3 = 1 ∨ (n / 2) % 3 = 2 := by omega
      rcases hk with hk | hk | hk
      · exact ⟨n / 2 / 3, 0, by omega⟩
      · exact ⟨(n / 2 - 10) / 3, 2, by omega⟩
      · exact ⟨(n / 2 - 5) / 3, 1, by omega⟩

end Degree

open Degree in
/-- The degrees `3α + 4β` of the monomials `a₃^α b₄^β` are all integers except `1, 2, 5`. -/
theorem thm21_deg34 (n : ℕ) : (∃ α β : ℕ, n = 3 * α + 4 * β) ↔ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 5 := by
  constructor
  · rintro ⟨α, β, rfl⟩
    omega
  · rintro ⟨h1, h2, h5⟩
    have hk : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hk with hk | hk | hk
    · exact ⟨n / 3, 0, by omega⟩
    · by_cases h0 : n = 1
      · exact absurd h0 h1
      · exact ⟨(n - 4) / 3, 1, by omega⟩
    · exact ⟨(n - 8) / 3, 2, by omega⟩

/-- Type `I`: the exact degree is in `S` if even and in `15 + S` if odd, with `n ≥ 15`;
this is `n ∈ {15, 16, 18, 20, 21, 22, 24, 25, 26, 27, 28}` or `n ≥ 30`. -/
theorem thm21_I_list (n : ℕ) :
    (15 ≤ n ∧ ((Even n ∧ InS n) ∨ (Odd n ∧ InS (n - 15)))) ↔
      (n ∈ ({15, 16, 18, 20, 21, 22, 24, 25, 26, 27, 28} : Finset ℕ) ∨ 30 ≤ n) := by
  rw [Degree.inS_iff, Degree.inS_iff, Nat.even_iff, Nat.odd_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Type `I_h`: `n ∈ S`, `n ≥ 6`, that is `n ∈ {6, 10, 12}` or `n` even and `n ≥ 16`. -/
theorem thm21_Ih_list (n : ℕ) :
    (6 ≤ n ∧ InS n) ↔ (n = 6 ∨ n = 10 ∨ n = 12 ∨ (Even n ∧ 16 ≤ n)) := by
  rw [Degree.inS_iff, Nat.even_iff]
  omega

end MoebiusSymmetry
