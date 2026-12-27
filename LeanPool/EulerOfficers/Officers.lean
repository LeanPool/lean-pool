/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.EulerOfficers.Classification

/-!
# Euler's officers

Euler asks (E530, § 1) for a square of `n²` officers, of `n` ranks and from `n` regiments, in which
every row and every column has one officer of each rank and one of each regiment. The square is
given by two tables, of the ranks and of the regiments; no two officers have the same rank and the
same regiment.

In § 144 Euler concludes, without a proof, that there is no such square for `n = 6`, nor for the
other numbers `4k + 2`. He is right for `n = 6` and wrong for all the greater ones.

The statements are those of `Euler/Combinatorics/E530.lean` of
[EulerArchivesProofs](https://github.com/Commutator-IO/EulerArchivesProofs). They translate the
theorem of Google DeepMind's formal-papers in `LeanPool.EulerOfficers.Classification`.
-/

@[expose] public section

open Function

namespace EulerOfficers

variable {n : ℕ}

/-- Each number comes once in each row and once in each column of the table. -/
def IsLatinTable (table : Fin n → Fin n → Fin n) : Prop :=
  (∀ i, Injective (table i)) ∧ ∀ j, Injective fun i ↦ table i j

/-- A square of `n²` officers: `rank i j` and `regiment i j` are the rank and the regiment of the
officer in the row `i` and the column `j`. Both tables are Latin, and no two officers have the same
rank and the same regiment. -/
def IsOfficerSquare (rank regiment : Fin n → Fin n → Fin n) : Prop :=
  IsLatinTable rank ∧ IsLatinTable regiment ∧
    Injective fun cell : Fin n × Fin n ↦ (rank cell.1 cell.2, regiment cell.1 cell.2)

/-- A square of officers is a pair of orthogonal Latin squares. -/
theorem exists_isOfficerSquare_iff_exists_orthogonal (n : ℕ) :
    (∃ rank regiment : Fin n → Fin n → Fin n, IsOfficerSquare rank regiment) ↔
      ∃ L₁ L₂ : LatinSquare (Fin n), L₁.Orthogonal L₂ := by
  have bijective {f : Fin n → Fin n} (hf : Injective f) : Bijective f :=
    Finite.injective_iff_bijective.1 hf
  constructor
  · rintro ⟨rank, regiment, hrank, hregiment, hpair⟩
    let L₁ : LatinSquare (Fin n) :=
      ⟨rank, fun i ↦ bijective (hrank.1 i), fun j ↦ bijective (hrank.2 j)⟩
    let L₂ : LatinSquare (Fin n) :=
      ⟨regiment, fun i ↦ bijective (hregiment.1 i), fun j ↦ bijective (hregiment.2 j)⟩
    exact ⟨L₁, L₂, LatinSquare.orthogonal_iff_injective.2 hpair⟩
  · rintro ⟨L₁, L₂, h⟩
    exact ⟨L₁, L₂, ⟨L₁.row_injective, L₁.col_injective⟩, ⟨L₂.row_injective, L₂.col_injective⟩,
      LatinSquare.orthogonal_iff_injective.1 h⟩

/-- `n²` officers can be arranged as Euler asks exactly when `n` is neither `2` nor `6`. -/
theorem exists_isOfficerSquare_iff (n : ℕ) :
    (∃ rank regiment : Fin n → Fin n → Fin n, IsOfficerSquare rank regiment) ↔ n ≠ 2 ∧ n ≠ 6 :=
  (exists_isOfficerSquare_iff_exists_orthogonal n).trans (LatinSquare.exists_orthogonal_fin_iff n)

/-- The thirty-six officers cannot be arranged: Euler is right (Tarry's theorem). -/
theorem not_exists_isOfficerSquare_six :
    ¬ ∃ rank regiment : Fin 6 → Fin 6 → Fin 6, IsOfficerSquare rank regiment :=
  fun h ↦ ((exists_isOfficerSquare_iff 6).1 h).2 rfl

/-- For `n = 10, 14, 18, …` the officers can be arranged: Euler's conjecture fails for every
`n = 4k + 2` above `6`. -/
theorem exists_isOfficerSquare_four_mul_add_two {k : ℕ} (hk : 2 ≤ k) :
    ∃ rank regiment : Fin (4 * k + 2) → Fin (4 * k + 2) → Fin (4 * k + 2),
      IsOfficerSquare rank regiment :=
  (exists_isOfficerSquare_iff _).2 ⟨by omega, by omega⟩

end EulerOfficers
