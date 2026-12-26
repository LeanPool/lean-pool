/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

public import LeanPool.FourTranslations.Article
meta import LeanPoolLinters.Challenge

/-! # Four translations between regular polygons -/

challenge_pair

open FourTranslations.Article

/-- The square and regular hexagon are the only distinct side counts with this dissection. -/
public theorem classification :
    ∀ {m n k : ℕ} {A : ℝ}, 3 ≤ m → 3 ≤ n → m ≠ n → 0 < A → k ≤ 4 →
      (possible m n A k ↔ ((m = 4 ∧ n = 6) ∨ (m = 6 ∧ n = 4)) ∧ k = 4) :=
  FourTranslations.Article.classification

/-- The least number of translations between the square and regular hexagon is four. -/
public theorem minimum :
    ∀ {m n : ℕ} {A : ℝ}, 0 < A → (m = 4 ∧ n = 6) ∨ (m = 6 ∧ n = 4) →
      IsLeast {k : ℕ | possible m n A k} 4 :=
  FourTranslations.Article.minimum
