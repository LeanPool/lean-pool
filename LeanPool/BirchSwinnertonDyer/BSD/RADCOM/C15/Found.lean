/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Returns
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C15.Align

/-! # Foundations of propagation -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open OAI.NumberTheory.HeckeWeil.AR Sheet

variable {a : ℕ}

namespace Post

/-- Distinct copies of the same marker/auxiliary pair (same axis). -/
structure Twin (p q : Post a) : Prop where
  apart : p.Apart q
  axis : p.lane.1 = q.lane.1

lemma Twin.symm {p q : Post a} (h : p.Twin q) : q.Twin p :=
  ⟨h.apart.symm, h.axis.symm⟩

end Post

variable {T : Tower} {W : Coh} (M : Mix T W a)

/-- A cheap cut `B` of the host at length `m` with `N ≤ m ≤ 2N`, nonbottom, and cost at most `R * m
* len B`. -/
structure Cheap (R : ℝ) (c : ℚ) (p : Post a) (N m : ℕ) (B : W.G.Back.Cut) :
    Prop extends W.Regular (M.host c p m) B where
  pos : 0 < m
  lower : N ≤ m
  upper : m ≤ 2*N
  ne_bot : B ≠ ⊥
  cost : W.cost (M.host c p m) B ≤ R * m * len B

/-- The alignment of `p`, `q` at the multiples `m • p.ray c` and `n • q.ray c`. -/
abbrev Stripe (c : ℚ) (p q : Post a) (m n : ℚ) :=
  M.Align p q (m • p.ray c) (n • q.ray c)

/-- The sequences used for support. `f` = final, `k` = auxiliary cheap,
`l,h` = low/high for comparison. -/
structure Found (v : W.Place) (R : ℝ) (c : ℚ) (f k l h : Post a) where
  /-- The threshold index, at least 100000. -/
  n₀ : ℕ
  /-- The low cut at each index, used for comparison. -/
  low : ℕ → W.G.Back.Cut
  /-- The high cut at each index, used for comparison. -/
  high : ℕ → W.G.Back.Cut
  /-- The final cut at each index. -/
  final : ℕ → W.G.Back.Cut
  /-- The auxiliary cheap cut at each index. -/
  key : ℕ → W.G.Back.Cut
  /-- The natural number sequence `mF` attached to the final cuts. -/
  mF : ℕ → ℕ
  /-- The natural number sequence `mK` attached to the key cuts. -/
  mK : ℕ → ℕ
  pos : 100000 ≤ n₀
  lo_adm : ∀ {n : ℕ}, n₀ ≤ n → M.Admissible v R c l n (low n)
  hi_adm : ∀ {n : ℕ}, n₀ ≤ n → M.Admissible v R c h n (high n)
  final_cheap : ∀ {N : ℕ}, n₀ ≤ N → M.Cheap R c f N (mF N) (final N)
  key_cheap : ∀ {N : ℕ}, n₀ ≤ N → M.Cheap R c k N (mK N) (key N)
  key_final : ∀ {N N' : ℕ}, n₀ ≤ N → n₀ ≤ N' →
    M.Stripe c k f (mK N) (mF N') (key N) (final N') 1
  key_low : ∀ {n N : ℕ}, n₀ ≤ n → n ≤ N →
    M.Stripe c k l (mK N) n (key N) (low n) (↑n / 100000)
  key_high : ∀ {n N : ℕ}, n₀ ≤ n → n ≤ N →
    M.Stripe c k h (mK N) n (key N) (high n) (↑n / 100000)
  final_low : ∀ {n N : ℕ}, n₀ ≤ n → n ≤ N →
    M.Stripe c f l (mF N) n (final N) (low n) (↑n / 100000)
  final_high : ∀ {n N : ℕ}, n₀ ≤ n → n ≤ N →
    M.Stripe c f h (mF N) n (final N) (high n) (↑n / 100000)

/-- Propagation holds along `f k l h` at place `v`, rate `R` and shift `c`: a `Found` structure
exists. -/
abbrev Propagated (v : W.Place) (R : ℝ) (c : ℚ) (f k l h : Post a) : Prop :=
  Nonempty (M.Found v R c f k l h)

/-- Output after propagation can be used for support. Use disjoint posts
on one axis. -/
def Propagates : Prop :=
  ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
    ∀ {v : W.Place}, v.weight = 1 → v.Extended →
    ∀ {c : ℚ} {r f k l h : Post a},
      List.Pairwise Post.Twin [r,f,k,l,h] →
      M.Returns v R c r → M.Propagated v R c f k l h

end OAI.NumberTheory.BSD.RADCOM.Mix
