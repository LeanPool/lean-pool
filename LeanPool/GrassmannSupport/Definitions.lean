/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Grassmann-graph degree, incidence functions, and minimum support

Kiermaier–Mannaert–Wassermann (arXiv:2405.07572, Remark 4.5) pose the
minimum-support question, give the general upper bound, and record equality
for degree one. Filmus–Ihringer (arXiv:2612.11396, Section 7, equation (19))
prove equality for fixed q and d with k and n − k sufficiently large, and
conjecture it in general.

Over a finite field `K = 𝔽_q` (`q = Fintype.card K`, a prime power `q ≥ 2`), let
`V(n, q) = (Fin n → K)` be the `n`-dimensional vector space over `K`. For `n ≥ 2k` and
`0 ≤ d ≤ k`, the Grassmann graph `J_q(n, k)` has vertex set `Ω_k^n` of `k`-dimensional
subspaces of `V(n, q)`. A function `f : Ω_k^n → ℝ` has degree at most `d` (`f ∈ Im(C^n_{kd})
= V_0^{nk} ⊕ ⋯ ⊕ V_d^{nk}`, Filmus–Ihringer Section 2.2) iff `f` lies in the
`ℝ`-linear span of the `d`-pencils `[A]` (`A ∈ Ω_d^n`), where `[A](X) = 1` if `A ≤ X` and `0`
otherwise. For a finite family `F ⊆ Ω_k^n`, its characteristic function is Boolean (`{0, 1}`-valued)
and its support size is `|F|`.

## Notation Dictionary
- `gaussBinom q n k` ↔ Gaussian binomial coefficient `[n choose k]_q`
- `SubspaceOfDim K n k` ↔ `Ω_k^n`, the set of `k`-dimensional subspaces of `V(n, q)`
- `pencil K n k A` ↔ `[A] : Ω_k^n → ℝ`, indicator of `k`-subspaces containing `A`
- `charFun K n k F` ↔ `χ_F : Ω_k^n → ℝ`, characteristic Boolean function of `F ⊆ Ω_k^n`
- `HasDegreeLe K n k d f` ↔ `f ∈ Im(C^n_{kd}) = V_0^{nk} ⊕ ⋯ ⊕ V_d^{nk}` (Section 2.2)
- `minNonemptySupportSize K n k d` ↔ `m_q(n, k, d)`, minimum size of a nonempty family of
  degree at most `d` (Section 7, Eq. (19))
- `ConjectureStatement` ↔ `∀ K n k d, 2 * k ≤ n → d ≤ k → m_q(n, k, d) = [n - d choose k - d]_q`
-/

@[expose] public section

namespace GrassmannMinSupport

/-- The Gaussian binomial coefficient `[n choose k]_q`, defined recursively via the
`q`-Pascal identity `[n + 1 choose k + 1]_q = [n choose k]_q + q^(k + 1) * [n choose k + 1]_q`
(Filmus–Ihringer, Section 2.1). For any prime power `q = |K|` and `0 ≤ k ≤ n`,
this equals `|Ω_k^n|`, the number of `k`-dimensional subspaces of `V(n, q)`. -/
def gaussBinom (q : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec
    (fun k => match k with | 0 => 1 | _ + 1 => 0)
    (fun _ ih k => match k with | 0 => 1 | k + 1 => ih k + q ^ (k + 1) * ih (k + 1))

/-- The type `Ω_k^n` of `k`-dimensional subspaces of `V(n, q) = (Fin n → K)`
(Filmus–Ihringer, Section 1.1 & Section 2.2). -/
abbrev SubspaceOfDim (K : Type) [Field K] (n k : ℕ) : Type :=
  { X : Submodule K (Fin n → K) // Module.finrank K X = k }

/-- The indicator function `[A] : Ω_k^n → ℝ` of all `k`-subspaces containing a fixed
subspace `A ≤ V(n, q)` (Filmus–Ihringer, Section 1.2 & Section 2.2;
called a `d`-pencil when `dim(A) = d` in Kiermaier–Mannaert–Wassermann, Section 4). -/
noncomputable def pencil (K : Type) [Field K] (n k : ℕ) (A : Submodule K (Fin n → K)) :
    SubspaceOfDim K n k → ℝ :=
  Set.indicator { X : SubspaceOfDim K n k | A ≤ X.val } (fun _ => (1 : ℝ))

/-- The characteristic (Boolean `{0, 1}`-valued) function `χ_F : Ω_k^n → ℝ` of a finite
family `F ⊆ Ω_k^n` of `k`-subspaces of `V(n, q)` (Filmus–Ihringer, Section 1.1). -/
noncomputable def charFun (K : Type) [Field K] (n k : ℕ)
    (F : Finset (SubspaceOfDim K n k)) : SubspaceOfDim K n k → ℝ :=
  Set.indicator (F : Set (SubspaceOfDim K n k)) (fun _ => (1 : ℝ))

/-- A function `f : Ω_k^n → ℝ` on the Grassmann graph `J_q(n, k)` has degree at most `d`
(`f ∈ Im(C^n_{kd}) = V_0^{nk} ⊕ ⋯ ⊕ V_d^{nk}` for `n ≥ 2k` and `d ≤ k`) if it lies in the
`ℝ`-linear span of the `d`-pencils `{ [A] | A ∈ Ω_d^n }`
(Filmus–Ihringer, Section 2.2; Kiermaier–Mannaert–Wassermann, Section 4). -/
def HasDegreeLe (K : Type) [Field K] (n k d : ℕ) (f : SubspaceOfDim K n k → ℝ) : Prop :=
  f ∈ Submodule.span ℝ {g : SubspaceOfDim K n k → ℝ |
    ∃ A : SubspaceOfDim K n d, g = pencil K n k A.val}

/-- The minimum cardinality `m_q(n, k, d)` of a nonempty family `F ⊆ Ω_k^n` of `k`-subspaces
of `V(n, q)` whose characteristic function has degree at most `d`
(Kiermaier–Mannaert–Wassermann, Remark 4.5; Filmus–Ihringer, Section 7, Eq. (19)). -/
noncomputable def minNonemptySupportSize (K : Type) [Field K] (n k d : ℕ) : ℕ :=
  sInf { m : ℕ | ∃ F : Finset (SubspaceOfDim K n k),
    F.Nonempty ∧ HasDegreeLe K n k d (charFun K n k F) ∧ F.card = m }

/-- The general equality conjectured by Filmus–Ihringer (Section 7, equation (19)).
Kiermaier–Mannaert–Wassermann (Remark 4.5) ask for this minimum, give the upper
bound, and record equality in degree one. Filmus–Ihringer prove equality for
fixed q and d when k and n − k are sufficiently large.

For every finite field `K` of size `q` and `n ≥ 2k` and `d ≤ k`, the minimum
size `m_q(n, k, d)` of a nonempty family of degree at most `d` equals
`[n - d choose k - d]_q`. -/
def ConjectureStatement : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (n k d : ℕ),
    2 * k ≤ n → d ≤ k →
    minNonemptySupportSize K n k d = gaussBinom (Fintype.card K) (n - d) (k - d)

end GrassmannMinSupport
