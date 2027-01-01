/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card

/-! # Definitions and statement of the main problem -/

@[expose] public section

namespace HuangZhang240714091

/-- A family `F` of subsets of `Fin n` is `k`-uniform (`F ⊆ ([n] choose k)`, Section 1, PDF p. 1)
if every member of `F` has cardinality `k`. -/
def IsUniform {n : ℕ} (k : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ ⦃A : Finset (Fin n)⦄, A ∈ F → A.card = k

/-- A family `F` of subsets of `Fin n` is intersecting (Abstract & Section 1, PDF p. 1)
if `A ∩ B ≠ ∅` for all `A, B ∈ F`. -/
def IsIntersecting {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ ⦃A B : Finset (Fin n)⦄, A ∈ F → B ∈ F → (A ∩ B).Nonempty

/-- The `S`-degree `d_S(F) = |{T ∈ F : S ⊆ T}|` of a subset `S ⊆ Fin n` in `F`
(Section 1, PDF p. 1). -/
def setDegree {n : ℕ} (F : Finset (Finset (Fin n))) (S : Finset (Fin n)) : ℕ :=
  (F.filter (fun T ↦ S ⊆ T)).card

/-- The minimum `d`-degree `δ_d(F) = min_{|S| = d} d_S(F)` over all `d`-element subsets
`S ⊆ Fin n` (Section 1, PDF p. 1; returns `0` in the vacuous regime `n < d`). -/
def minDegree {n : ℕ} (d : ℕ) (F : Finset (Finset (Fin n))) : ℕ :=
  if h : ((Finset.univ : Finset (Fin n)).powersetCard d).Nonempty then
    ((Finset.univ : Finset (Fin n)).powersetCard d).inf' h (setDegree F)
  else
    0

/-- The `1`-star centered at `v : Fin n` (`{A ∈ ([n] choose k) : v ∈ A}`, Section 1 & Section 2,
PDF pp. 1–2). -/
def oneStar {n : ℕ} (k : ℕ) (v : Fin n) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A ↦ v ∈ A)

/-- Conjecture 4.1 (`\label{main_conj}`) of Huang and Zhang (*J. Combin. Theory Ser. A* 221 (2026),
106163; `arXiv:2407.14091v1`, Section 4, PDF p. 8): for every `k > d ≥ 0` and `n ≥ 2k + 1`, every
`k`-uniform intersecting family `F` on `Fin n` has `δ_d(F) ≤ Nat.choose (n - d - 1) (k - d - 1)`. -/
def DDegreeEKRConjecture : Prop :=
  ∀ (n k d : ℕ), d < k → 2 * k + 1 ≤ n →
    ∀ (F : Finset (Finset (Fin n))),
      IsUniform k F → IsIntersecting F →
        minDegree d F ≤ Nat.choose (n - d - 1) (k - d - 1)

end HuangZhang240714091
