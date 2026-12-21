/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteDisjointFamilyRowSplit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AdjacentPitmanTwoRowMultipath

/-! # Finite disjoint family variational split -/

@[expose] public section

open Set
open scoped BigOperators

namespace PathLaws.DL

/-- DOV L:split-path: jump tuples encoded by a disjoint family of paths. -/
def DisjointFamilyJumps {n : ℕ} (k : ℕ) (ℓ : ℤ) (xy : Fin n → TimeInterval) :=
  {t : ∀ i, jumpSimplex k (xy i) //
    ∃ π : DisjointPathFamily (fun _ => k) (fun _ => ℓ) xy,
      ∀ i, HasJumpTimes (π.val i) (t i)}

/-- DOV L:split-path: admissibility includes ordered endpoint times and a
nonempty disjoint family. -/
def DisjointFamilyAdmissible {n : ℕ} (k : ℕ) (ℓ : ℤ) (xy : Fin n → TimeInterval) : Prop :=
  Monotone (fun i => (xy i).val.1) ∧ Monotone (fun i => (xy i).val.2) ∧
    Nonempty (DisjointFamilyJumps k ℓ xy)

/-- DOV L:split-path: the total length of the paths encoded by the jump tuples. -/
noncomputable def disjointFamilyLength {n k : ℕ} {ℓ : ℤ} (f : RowProfiles k)
    (xy : Fin n → TimeInterval) (t : DisjointFamilyJumps k ℓ xy) : ℝ :=
  ∑ i, pathLength f (xy i) (t.val i)

/-- DOV L:split-path: the family last-passage value is one supremum over
all disjoint families. -/
noncomputable def disjointFamilyLastPassage {n k : ℕ} {ℓ : ℤ} (f : RowProfiles k)
    (xy : Fin n → TimeInterval) (_h : DisjointFamilyAdmissible k ℓ xy) : ℝ :=
  sSup (Set.range (disjointFamilyLength (ℓ := ℓ) f xy))

/-- DOV L:n2-general: the many-row supremum specializes to the previously
used two-row supremum of literal lengths. -/
theorem disjointFamilyLastPassage_twoRow {n : ℕ} (f : RowProfiles 1)
    (xy : Fin n → TimeInterval) (h : DisjointFamilyAdmissible 1 2 xy) :
    disjointFamilyLastPassage f xy h =
      sSup {v : ℝ | ∃ (t : ∀ i, jumpSimplex 1 (xy i))
        (ρ : DisjointPathFamily (fun _ : Fin n => 1) (fun _ => 2) xy),
        (∀ i, HasJumpTimes (ρ.val i) (t i)) ∧
        v = ∑ i, pathLength f (xy i) (t i)} := by
  -- The subtype and the earlier existential describe the same length set.
  unfold disjointFamilyLastPassage
  congr 1
  ext v
  constructor
  · rintro ⟨⟨t, ρ, hρ⟩, rfl⟩
    exact ⟨t, ρ, hρ, rfl⟩
  · rintro ⟨t, ρ, hρ, rfl⟩
    exact ⟨⟨t, ρ, hρ⟩, rfl⟩

/-- DOV L:split-path: individual path-length bounds give a common bound for
all disjoint-family sums. -/
theorem disjointFamilyLength_bddAbove {n k : ℕ} {ℓ : ℤ} (f : RowProfiles k)
    (xy : Fin n → TimeInterval) : BddAbove (Set.range (disjointFamilyLength (ℓ := ℓ) f xy)) := by
  classical
  -- Bound each coordinate by the compact range of its path lengths.
  choose M hM using fun i => (pathLength_range_compact_bounded_ordinary f (xy i)).2.2.1
  refine ⟨∑ i, M i, ?_⟩
  rintro v ⟨t, rfl⟩
  apply Finset.sum_le_sum
  intro i _
  exact hM i ⟨t.val i, rfl⟩

/-- DOV L:split-path: admissible weakly ordered crossings at an adjacent-row cut. -/
def DisjointFamilySeam {n a b : ℕ} (ℓ : ℤ) (xy : Fin n → TimeInterval) :=
  {z : ∀ i, Icc (xy i).val.1 (xy i).val.2 //
    Monotone (fun i => (z i).val) ∧
    DisjointFamilyAdmissible a ℓ (fun i => (xy i).leftOfSeam (z i)) ∧
    DisjointFamilyAdmissible b (ℓ - ((a + 1 : ℕ) : ℤ))
      (fun i => (xy i).rightOfSeam (z i))}

/-- DOV L:split-path: every full disjoint family produces an admissible seam
and an additive splitting of its literal length. -/
theorem disjointFamilyLength_split {n a b : ℕ} {ℓ : ℤ}
    (f : RowProfiles (a + b + 1)) (xy : Fin n → TimeInterval)
    (h : DisjointFamilyAdmissible (a + b + 1) ℓ xy)
    (t : DisjointFamilyJumps (a + b + 1) ℓ xy) :
    ∃ (z : DisjointFamilySeam (a := a) (b := b) ℓ xy)
      (l : DisjointFamilyJumps a ℓ (fun i => (xy i).leftOfSeam (z.val i)))
      (r : DisjointFamilyJumps b (ℓ - ((a + 1 : ℕ) : ℤ))
        (fun i => (xy i).rightOfSeam (z.val i))),
      disjointFamilyLength f xy t =
        disjointFamilyLength (prefixRows (a := a) (b := b + 1) f) _ l +
        disjointFamilyLength (adjacentRowSuffix (a := a) (b := b) f) _ r := by
  -- Split the disjoint paths and preserve their crossing coordinates.
  obtain ⟨π, hπ⟩ := t.property
  obtain ⟨z, l, r, p, q, hz, hzt, hl, hr, hp, hq⟩ :=
    split_disjoint_family xy π t.val hπ h.1 h.2.1
  have hleft : DisjointFamilyAdmissible a ℓ (fun i => (xy i).leftOfSeam (z i)) := by
    refine ⟨h.1, hz, ⟨⟨l, p, hp⟩⟩⟩
  have hright : DisjointFamilyAdmissible b (ℓ - ((a + 1 : ℕ) : ℤ))
      (fun i => (xy i).rightOfSeam (z i)) := by
    refine ⟨hz, h.2.1, ⟨⟨r, q, hq⟩⟩⟩
  refine ⟨⟨z, hz, hleft, hright⟩, ⟨l, p, hp⟩, ⟨r, q, hq⟩, ?_⟩
  -- Sum the accepted single-path identity over the finite family.
  unfold disjointFamilyLength
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact adjacent_row_path_length_split f (xy i) (z i) (t.val i) (l i) (r i)
    (fun j => (hl i j).symm) (hzt i).symm (fun j => (hr i j).symm)

/-- DOV L:split-path: families on adjacent row blocks with a common ordered
seam rejoin with the sum of their lengths. -/
theorem disjointFamilyLength_rejoin {n a b : ℕ} {ℓ : ℤ}
    (f : RowProfiles (a + b + 1)) (xy : Fin n → TimeInterval)
    (z : DisjointFamilySeam (a := a) (b := b) ℓ xy)
    (l : DisjointFamilyJumps a ℓ (fun i => (xy i).leftOfSeam (z.val i)))
    (r : DisjointFamilyJumps b (ℓ - ((a + 1 : ℕ) : ℤ))
      (fun i => (xy i).rightOfSeam (z.val i))) :
    ∃ t : DisjointFamilyJumps (a + b + 1) ℓ xy,
      disjointFamilyLength f xy t =
        disjointFamilyLength (prefixRows (a := a) (b := b + 1) f) _ l +
        disjointFamilyLength (adjacentRowSuffix (a := a) (b := b) f) _ r := by
  -- Rejoin the encoded families and retain each jump coordinate.
  obtain ⟨p, hp⟩ := l.property
  obtain ⟨q, hq⟩ := r.property
  obtain ⟨t, π, ht, hl, hr, hπ⟩ :=
    rejoin_disjoint_family xy z.val z.property.1 l.val r.val p q hp hq
  refine ⟨⟨t, π, hπ⟩, ?_⟩
  -- Sum the single-path length decomposition over the family.
  unfold disjointFamilyLength
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact adjacent_row_path_length_split f (xy i) (z.val i) (t i) (l.val i) (r.val i)
    (hl i) (ht i) (hr i)

/-- DOV L:split-path: the sum of the two family values at an admissible seam. -/
noncomputable def disjointFamilySeamValue {n a b : ℕ} {ℓ : ℤ}
    (f : RowProfiles (a + b + 1)) (xy : Fin n → TimeInterval)
    (z : DisjointFamilySeam (a := a) (b := b) ℓ xy) : ℝ :=
  disjointFamilyLastPassage (prefixRows (a := a) (b := b + 1) f)
      (fun i => (xy i).leftOfSeam (z.val i)) z.property.2.1 +
    disjointFamilyLastPassage (adjacentRowSuffix (a := a) (b := b) f)
      (fun i => (xy i).rightOfSeam (z.val i)) z.property.2.2

/-- DOV L:split-path: at each admissible seam the sum of the two restricted
family suprema is at most the full family supremum. -/
theorem disjointFamilySeamValue_le {n a b : ℕ} {ℓ : ℤ}
    (f : RowProfiles (a + b + 1)) (xy : Fin n → TimeInterval)
    (h : DisjointFamilyAdmissible (a + b + 1) ℓ xy)
    (z : DisjointFamilySeam (a := a) (b := b) ℓ xy) :
    disjointFamilySeamValue f xy z ≤ disjointFamilyLastPassage f xy h := by
  -- Approximate the two restricted suprema independently.
  by_contra hn
  have hg : disjointFamilyLastPassage f xy h < disjointFamilySeamValue f xy z :=
    lt_of_not_ge hn
  let ε := (disjointFamilySeamValue f xy z - disjointFamilyLastPassage f xy h) / 2
  have he : 0 < ε := by dsimp [ε]; linarith
  let F := disjointFamilyLength (ℓ := ℓ) (prefixRows (a := a) (b := b + 1) f)
    (fun i => (xy i).leftOfSeam (z.val i))
  let G := disjointFamilyLength (ℓ := ℓ - ((a + 1 : ℕ) : ℤ))
    (adjacentRowSuffix (a := a) (b := b) f)
    (fun i => (xy i).rightOfSeam (z.val i))
  let _ := z.property.2.1.2.2
  let _ := z.property.2.2.2.2
  obtain ⟨_, ⟨l, rfl⟩, hl⟩ := exists_lt_of_lt_csSup
    (Set.range_nonempty F) (show sSup (Set.range F) - ε / 2 < sSup (Set.range F) by linarith)
  obtain ⟨_, ⟨r, rfl⟩, hr⟩ := exists_lt_of_lt_csSup
    (Set.range_nonempty G) (show sSup (Set.range G) - ε / 2 < sSup (Set.range G) by linarith)
  -- Rejoin the approximating families and compare with the full supremum.
  obtain ⟨t, ht⟩ := disjointFamilyLength_rejoin f xy z l r
  have hb : disjointFamilyLength f xy t ≤ disjointFamilyLastPassage f xy h :=
    le_csSup (disjointFamilyLength_bddAbove f xy) ⟨t, rfl⟩
  change sSup (Set.range F) + sSup (Set.range G) > disjointFamilyLastPassage f xy h at hg
  rw [ht] at hb
  change F l + G r ≤ disjointFamilyLastPassage f xy h at hb
  dsimp [ε] at he hl hr
  dsimp [disjointFamilySeamValue, disjointFamilyLastPassage, F, G] at *
  linarith

/-- DOV L:split-path: a disjoint-family last-passage value is the supremum
over admissible ordered crossing times of the two restricted family values. -/
theorem disjointFamilyLastPassage_variational_split {n a b : ℕ} {ℓ : ℤ}
    (f : RowProfiles (a + b + 1)) (xy : Fin n → TimeInterval)
    (h : DisjointFamilyAdmissible (a + b + 1) ℓ xy) :
    disjointFamilyLastPassage f xy h =
      sSup (Set.range (disjointFamilySeamValue (a := a) (b := b) (ℓ := ℓ) f xy)) := by
  -- A full family produces an admissible seam, so the seam range is nonempty.
  obtain ⟨t₀⟩ := h.2.2
  obtain ⟨z₀, _, _, _⟩ := disjointFamilyLength_split f xy h t₀
  have hne : (Set.range (disjointFamilySeamValue (a := a) (b := b) (ℓ := ℓ) f xy)).Nonempty :=
    ⟨_, ⟨z₀, rfl⟩⟩
  have hb : BddAbove (Set.range (disjointFamilySeamValue (a := a) (b := b) (ℓ := ℓ) f xy)) := by
    refine ⟨disjointFamilyLastPassage f xy h, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact disjointFamilySeamValue_le f xy h z
  apply le_antisymm
  · -- Each full family splits, and each part is bounded by its own supremum.
    unfold disjointFamilyLastPassage
    apply csSup_le
    · exact ⟨_, ⟨t₀, rfl⟩⟩
    ·
      rintro _ ⟨t, rfl⟩
      obtain ⟨z, l, r, ht⟩ := disjointFamilyLength_split f xy h t
      rw [ht]
      calc
        _ ≤ disjointFamilySeamValue f xy z := by
          apply add_le_add
          · exact le_csSup (disjointFamilyLength_bddAbove _ _) ⟨l, rfl⟩
          · exact le_csSup (disjointFamilyLength_bddAbove _ _) ⟨r, rfl⟩
        _ ≤ _ := le_csSup hb ⟨z, rfl⟩
  · -- Rejoining near-maximizers bounds every seam value by the full value.
    exact csSup_le hne (by rintro _ ⟨z, rfl⟩; exact disjointFamilySeamValue_le f xy h z)

end PathLaws.DL

end
