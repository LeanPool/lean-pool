/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootImages

/-! The row indexed by j is the translate by j of the indicator of
the ratio set. Rows agree after shifting whenever the new labels
coincide, even if the permutations disagree on the boundary. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Finset Equiv Spectral Local

variable {ι J : Type} [Fintype ι] [DecidableEq ι] (o : ι) (P : J → Perm ι)

/-- The coordinate reached from the chosen origin by a labelled permutation. -/
def label (j : J) := P j o

open Classical in
/-- The indicator of coordinates reached by ratios of labelled permutations. -/
def baseRow (z : ι) := if ∃ j k, ((P j)⁻¹ * P k) o = z then (1 : ℝ) else 0

/-- The translate of the base row by the permutation associated to a label. -/
def rows (j : J) := shift (P j) *ᵥ baseRow o P

theorem rows_bd (j : J) (z : ι) : 0 ≤ rows o P j z ∧ rows o P j z ≤ 1 := by
  rw [rows, Paths.shift_apply, baseRow]
  split <;> norm_num

omit [Fintype ι] [DecidableEq ι] in
theorem base_support {z : ι} (nz : baseRow o P z ≠ 0) : ∃ j k, ((P j)⁻¹ * P k) o = z := by
  unfold baseRow at nz
  split at nz
  · assumption
  contradiction

theorem rows_core [Fintype J] [Nonempty J] (j : J) :
    (uniform J).meanVec (rows o P) (label o P j) = 1 := by
  rw [Law.meanVec, ← (uniform J).const 1]
  apply Law.congr
  intro k _
  rw [rows, Paths.shift_apply, baseRow, ite_eq_left]
  exact ⟨k, j, rfl⟩

theorem rows_support [Fintype J] [Nonempty J] {z : ι}
    (nz : 0 < (uniform J).meanVec (rows o P) z) :
    ∃ j k l, (P j * ((P k)⁻¹ * P l)) o = z := by
  obtain ⟨j, _, le⟩ := (uniform J).exists_ge (fun j => rows o P j z)
  have p := nz.trans_le le
  rw [rows, Paths.shift_apply] at p
  obtain ⟨k, l, e⟩ := base_support o P p.ne'
  exact ⟨j, k, l, by rw [Perm.mul_apply, e, Equiv.apply_symm_apply]⟩

theorem shift_agree {p q : Perm ι} {v : ι → ℝ} (agree : ∀ z, v z ≠ 0 → p z = q z) :
    shift p *ᵥ v = shift q *ᵥ v := by
  funext z
  rw [Paths.shift_apply, Paths.shift_apply]
  by_cases a : v (p.symm z) = 0
  · by_cases b : v (q.symm z) = 0
    · exact a.trans b.symm
    exact congrArg v (p.injective (by rw [agree _ b, p.apply_symm_apply, q.apply_symm_apply]))
  exact congrArg v (q.injective (by rw [← agree _ a, p.apply_symm_apply, q.apply_symm_apply]))

variable {G : Type} [DecidableEq G] {L : Local G} {K : Budget} {A : Finset G}
  [Fintype (Window L A)] {h : L.Covered K A} {p q : Perm (Window L A)}
  {R : J → Perm (Window L A)}

theorem rows_aligned (good : ∀ j, Acts h (R j) 4 16)
    (hp : Acts h p 4 16) (hq : Acts h q 4 16) :
    Aligned (rows (origin h) R) (label (origin h) R) p q := by
  intro j k eq
  have e : atId h (p * R j) = atId h (q * R k) := congrArg Subtype.val eq
  have a : Acts h (p * R j) 8 8 :=
    hp.mul (good j) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b : Acts h (q * R k) 8 8 :=
    hq.mul (good k) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [rows, rows, ← shift_comp, ← shift_comp]
  apply shift_agree
  intro z nz
  obtain ⟨x, y, rfl⟩ := base_support _ _ nz
  have loc : atId h ((R x)⁻¹ * R y) ∈ L.power A 8 :=
    ((good x).inv (by decide) (r := 12) (by decide) (by decide) |>.mul (good y)
      (r := 8) (by decide) (by decide) (by decide) (by decide) (by decide)).loc
  have aa := a.app _ loc
  rw [e] at aa
  exact Subtype.ext (L.unique aa (b.app _ loc))

end BGT.Root
