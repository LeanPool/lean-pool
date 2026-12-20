/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Matroid.Rank.ENat

/-! # Average sizes of lines and planes in finite matroids -/

@[expose] public section

namespace CampbellGeelenKroeker2310

/-- A matroid `M` on `Fin n` is *simple* (`arXiv:2310.02826v2`, Appendix A, p. 21) if it has no
loops (every ground element forms an independent singleton) and no parallel pairs (every pair of
distinct ground elements is independent). -/
def IsSimple {n : ℕ} (M : Matroid (Fin n)) : Prop :=
  (∀ e ∈ M.E, M.Indep {e}) ∧
  (∀ e ∈ M.E, ∀ f ∈ M.E, e ≠ f → M.Indep {e, f})

/-- The finite set `ℱ_k(M)` of rank-`k` flats of a matroid `M` on a finite type
(`arXiv:2310.02826v2`, Section 2, p. 3, and Appendix A, p. 21). -/
noncomputable def rankFlats {α : Type*} [Fintype α] (M : Matroid α) (k : ℕ) :
    Finset (Finset α) :=
  letI := Classical.decPred fun F : Finset α =>
    M.IsFlat (F : Set α) ∧ M.eRk (F : Set α) = k
  Finset.univ.filter fun F : Finset α =>
    M.IsFlat (F : Set α) ∧ M.eRk (F : Set α) = k

/-- The average line-length of `M`, i.e. the average cardinality of a rank-`2` flat in
`ℒ(M) = ℱ_2(M)` (`arXiv:2310.02826v2`, Sections 1–2, pp. 1–4). -/
noncomputable def avgLineLength {n : ℕ} (M : Matroid (Fin n)) : ℝ :=
  (∑ L ∈ rankFlats M 2, (L.card : ℝ)) / ((rankFlats M 2).card : ℝ)

/-- The average plane-size of `M`, i.e. the average cardinality of a rank-`3` flat in
`𝒫(M) = ℱ_3(M)` (`arXiv:2310.02826v2`, Sections 1–2, pp. 1–4). -/
noncomputable def avgPlaneSize {n : ℕ} (M : Matroid (Fin n)) : ℝ :=
  (∑ P ∈ rankFlats M 3, (P.card : ℝ)) / ((rankFlats M 3).card : ℝ)

/-- Conjecture 2.6 (`\label{conj_matroids}`) of Campbell, Geelen, and Kroeker
(`arXiv:2310.02826v2`, Section 2, PDF p. 4; *Combinatorica* 45 (2025), Art. 53):
for every real number `α₂`, there is a real number `α₃` such that, for any simple matroid `M`
with rank at least `6`, if the average line-length of `M` is at most `α₂`, then the average
plane-size is at most `α₃`. -/
def ConjectureTwoSix : Prop :=
  ∀ α₂ : ℝ, ∃ α₃ : ℝ,
    ∀ (n : ℕ) (M : Matroid (Fin n)),
      IsSimple M →
      6 ≤ M.eRank →
      avgLineLength M ≤ α₂ →
      avgPlaneSize M ≤ α₃

end CampbellGeelenKroeker2310
