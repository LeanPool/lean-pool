/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtrema
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteAdjacentRowSeam
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteCompositionMonotonicity
public import LeanPool.KPZDirectedLandscape.PathLaws.Provider.DL.FiniteComposition.LastPassageCompCommonRow
public import LeanPool.KPZDirectedLandscape.PathLaws.Provider.DL.FiniteComposition.LastPassageCompAdjacentRows

/-! # Finite greatest cut -/

@[expose] public section

open scoped BigOperators

namespace PathLaws.DL

private theorem append_mem {a b : ℕ} (xy : TimeInterval)
    (z : Set.Icc xy.val.1 xy.val.2)
    (u : jumpSimplex a (xy.leftOfSeam z))
    (v : jumpSimplex b (xy.rightOfSeam z)) :
    Fin.append u.val v.val ∈ jumpSimplex (a + b) xy := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left, TimeInterval.leftOfSeam] using u.property.1.1 i
    | right i =>
      simpa only [Fin.append_right] using le_trans z.property.1 (v.property.1.1 i)
  · intro i
    induction i using Fin.addCases with
    | left i =>
      simpa only [Fin.append_left] using le_trans (u.property.1.2 i) z.property.2
    | right i => simpa only [Fin.append_right, TimeInterval.rightOfSeam] using v.property.1.2 i
  · intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left]
        exact u.property.2 (by simpa only [Fin.le_iff_val_le_val, Fin.val_castAdd] using hij)
      | right j =>
        simp only [Fin.append_left, Fin.append_right]
        exact le_trans (u.property.1.2 i) (v.property.1.1 j)
    | right i =>
      induction j using Fin.addCases with
      | left j => have := i.isLt; have := j.isLt; simp only [Fin.le_iff_val_le_val, Fin.val_castAdd,
        Fin.val_natAdd] at hij; omega
      | right j =>
        simp only [Fin.append_right]
        exact v.property.2 (by simpa only [Fin.le_iff_val_le_val, Fin.val_natAdd,
          Nat.add_le_add_iff_left] using hij)

private theorem append_length {a b : ℕ} (f : RowProfiles (a + b))
    (xy : TimeInterval) (z : Set.Icc xy.val.1 xy.val.2)
    (u : jumpSimplex a (xy.leftOfSeam z))
    (v : jumpSimplex b (xy.rightOfSeam z)) :
    pathLength f xy ⟨Fin.append u.val v.val, append_mem xy z u v⟩ =
      pathLength (prefixRows f) (xy.leftOfSeam z) u +
        pathLength (commonRowSuffix f) (xy.rightOfSeam z) v := by
  -- Split the finite increments into the prefix and common-row suffix.
  have hg : gapSum f ⟨Fin.append u.val v.val, append_mem xy z u v⟩ =
      gapSum (prefixRows f) u + gapSum (commonRowSuffix f) v := by
    unfold gapSum
    rw [Fin.sum_univ_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.append_left, gap, prefixRows]
      rfl
    · apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.append_right, gap, commonRowSuffix]
      congr 2
  -- The two endpoint contributions on row a telescope at the seam.
  rw [pathLength_eq_endpoints_sub_gapSum_aux,
    pathLength_eq_endpoints_sub_gapSum_aux,
    pathLength_eq_endpoints_sub_gapSum_aux, hg]
  have hlast : (⟨a + (Fin.last b).val, by omega⟩ : Fin (a + b + 1)) =
      Fin.last (a + b) := by apply Fin.ext; rfl
  have hrow : (⟨(Fin.last a).val, by omega⟩ : Fin (a + b + 1)) =
      ⟨a + (0 : Fin (b + 1)).val, by omega⟩ := by apply Fin.ext; simp
  simp only [prefixRows, commonRowSuffix, TimeInterval.leftOfSeam,
    TimeInterval.rightOfSeam, hlast, hrow]
  have hzero : (⟨(0 : Fin (a + 1)).val, by omega⟩ : Fin (a + b + 1)) = 0 := by
    apply Fin.ext; rfl
  rw [hzero]
  ring

/-- Inserting a zero-duration shared-row segment shows that every adjacent-row
cut value is at most the common-row value at the same cut. This is the cut
correspondence in the first packet of `runs/DL-PUBLIC-SLICE-447/spec.md`,
provenance E:jump, L:metric and E:Ln. -/
theorem adjacent_row_le_common_row (a d : ℕ) (f : RowProfiles (a + d + 1))
    (xy : TimeInterval) (z : Set.Icc xy.val.1 xy.val.2) :
    lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam z) +
      lastPassage (adjacentRowSuffix (a := a) (b := d) f) (xy.rightOfSeam z) ≤
    lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam z) +
      lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam z) := by
  obtain ⟨l, _, _⟩ := lastPassage_attained_ordinary
    (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam z)
  obtain ⟨r, hr, _⟩ := lastPassage_attained_ordinary
    (adjacentRowSuffix (a := a) (b := d) f) (xy.rightOfSeam z)
  -- Insert the seam as the first suffix jump; the new row increment is zero.
  let v : jumpSimplex (d + 1) (xy.rightOfSeam z) :=
    ⟨Fin.cons z.val r.val, by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro i
        exact Fin.cases (le_refl _) (fun j => r.property.1.1 j) i
      · intro i
        exact Fin.cases z.property.2 (fun j => r.property.1.2 j) i
      · intro i j hij
        revert hij
        refine Fin.cases ?_ (fun i => ?_) i
        · intro _
          exact Fin.cases (le_refl _) (fun j => r.property.1.1 j) j
        · refine Fin.cases ?_ (fun j => ?_) j
          · intro h
            exact False.elim (by simp at h)
          · intro h
            exact r.property.2 (by simpa using h)⟩
  let s : jumpSimplex (a + (d + 1)) xy :=
    ⟨Fin.append l.val v.val, append_mem (a := a) (b := d + 1) xy z l v⟩
  have hsl (i : Fin a) : s.val ⟨i.val, by omega⟩ = l.val i :=
    Fin.append_left l.val v.val i
  have hsz : s.val ⟨a, by omega⟩ = z.val := by
    change Fin.append l.val (Fin.cons z.val r.val) (Fin.natAdd a 0) = z.val
    simp only [Fin.append_right, Fin.cons_zero]
  have hsr (i : Fin d) : s.val ⟨a + 1 + i.val, by omega⟩ = r.val i := by
    have hi : (⟨a + 1 + i.val, by omega⟩ : Fin (a + (d + 1))) =
        Fin.natAdd a i.succ := by ext; simp only [Fin.val_natAdd, Fin.val_succ]; omega
    change Fin.append l.val (Fin.cons z.val r.val) ⟨a + 1 + i.val, by omega⟩ = r.val i
    rw [hi, Fin.append_right, Fin.cons_succ]
  have hcommon := append_length (a := a) (b := d + 1) f xy z l v
  have hadj := pathLength_split_adjacent_rows f xy z s l r hsl hsz hsr
  have heq : pathLength (commonRowSuffix (a := a) (b := d + 1) f)
      (xy.rightOfSeam z) v =
      pathLength (adjacentRowSuffix (a := a) (b := d) f) (xy.rightOfSeam z) r := by
    dsimp only [s] at hadj
    linarith only [hcommon, hadj]
  obtain ⟨vm, hvm, hmax⟩ := lastPassage_attained_ordinary
    (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam z)
  have hv := hmax v
  rw [hvm, heq, hr] at hv
  exact add_le_add (le_refl _) hv

/-- Cutting a full maximizing tuple at its seam exit gives a maximizing
adjacent-row cut. This is the split step in the first packet of
`runs/DL-PUBLIC-SLICE-447/spec.md`, provenance E:jump, L:metric and E:Ln. -/
theorem maximizing_tuple_adjacent_cut (a d : ℕ) (f : RowProfiles (a + d + 1))
    (xy : TimeInterval) (t : jumpSimplex (a + d + 1) xy)
    (ht : pathLength f xy t = lastPassage f xy) :
    ∃ z : Set.Icc xy.val.1 xy.val.2,
      z.val = t.val ⟨a, by omega⟩ ∧
      lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam z) +
        lastPassage (adjacentRowSuffix (a := a) (b := d) f) (xy.rightOfSeam z) =
          lastPassage f xy := by
  -- Inserting a seam jump concatenates arbitrary maximizing pieces.
  have upper (z : Set.Icc xy.val.1 xy.val.2) :
      lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam z) +
        lastPassage (adjacentRowSuffix (a := a) (b := d) f) (xy.rightOfSeam z) ≤
          lastPassage f xy := by
    obtain ⟨l, hl, _⟩ := lastPassage_attained_ordinary
      (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam z)
    obtain ⟨r, hr, _⟩ := lastPassage_attained_ordinary
      (adjacentRowSuffix (a := a) (b := d) f) (xy.rightOfSeam z)
    let s : jumpSimplex (a + d + 1) xy :=
      ⟨fun i => Fin.append l.val (Fin.cons z.val r.val) ⟨i.val, by omega⟩,
        adjacent_rows_glue_mem xy z l r⟩
    have hsl (i : Fin a) : s.val ⟨i.val, by omega⟩ = l.val i :=
      Fin.append_left l.val (Fin.cons z.val r.val) i
    have hsz : s.val ⟨a, by omega⟩ = z.val := by
      change Fin.append l.val (Fin.cons z.val r.val) (Fin.natAdd a 0) = z.val
      simp only [Fin.append_right, Fin.cons_zero]
    have hsr (i : Fin d) : s.val ⟨a + 1 + i.val, by omega⟩ = r.val i := by
      have hi : (⟨a + 1 + i.val, by omega⟩ : Fin (a + (d + 1))) =
          Fin.natAdd a i.succ := by ext; simp only [Fin.val_natAdd, Fin.val_succ]; omega
      change Fin.append l.val (Fin.cons z.val r.val) ⟨a + 1 + i.val, by omega⟩ = r.val i
      rw [hi, Fin.append_right, Fin.cons_succ]
    have hlen := pathLength_split_adjacent_rows f xy z s l r hsl hsz hsr
    obtain ⟨u, hu, hmax⟩ := lastPassage_attained_ordinary f xy
    rw [← hl, ← hr, ← hlen, ← hu]
    exact hmax s
  -- Split the maximizing tuple at its exit from the shared row.
  let z : Set.Icc xy.val.1 xy.val.2 :=
    ⟨t.val ⟨a, by omega⟩, t.property.1.1 _, t.property.1.2 _⟩
  let l : jumpSimplex a (xy.leftOfSeam z) :=
    ⟨fun i => t.val ⟨i.val, by omega⟩, by
      refine ⟨⟨fun i => t.property.1.1 _, fun i => ?_⟩, ?_⟩
      · exact t.property.2 (show (⟨i.val, by omega⟩ : Fin (a + d + 1)) ≤
          ⟨a, by omega⟩ by exact Nat.le_of_lt i.isLt)
      · intro i j h
        exact t.property.2 (show (⟨i.val, by omega⟩ : Fin (a + d + 1)) ≤
          ⟨j.val, by omega⟩ from h)⟩
  let r : jumpSimplex d (xy.rightOfSeam z) :=
    ⟨fun i => t.val ⟨a + 1 + i.val, by omega⟩, by
      refine ⟨⟨fun i => ?_, fun i => t.property.1.2 _⟩, ?_⟩
      · exact t.property.2 (show (⟨a, by omega⟩ : Fin (a + d + 1)) ≤
          ⟨a + 1 + i.val, by omega⟩ by simp only [Fin.le_def]; omega)
      · intro i j h
        apply t.property.2
        simpa only [Fin.le_def, Nat.add_le_add_iff_left] using h⟩
  have hlen := pathLength_split_adjacent_rows f xy z t l r (fun _ => rfl) rfl (fun _ => rfl)
  obtain ⟨lm, hlm, hml⟩ := lastPassage_attained_ordinary
    (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam z)
  obtain ⟨rm, hrm, hmr⟩ := lastPassage_attained_ordinary
    (adjacentRowSuffix (a := a) (b := d) f) (xy.rightOfSeam z)
  refine ⟨z, rfl, le_antisymm (upper z) ?_⟩
  rw [← ht, hlen, ← hlm, ← hrm]
  exact add_le_add (hml l) (hmr r)

/-- A maximizing common-row cut concatenates to a maximizing full tuple whose
seam exit is at or to the right of the cut. This is the concatenation step in
the first packet of `runs/DL-PUBLIC-SLICE-447/spec.md`, provenance E:jump,
L:metric and E:Ln. -/
theorem common_row_maximizer_has_maximizing_tuple (a d : ℕ)
    (f : RowProfiles (a + d + 1)) (xy : TimeInterval)
    (z : Set.Icc xy.val.1 xy.val.2)
    (hz : lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam z) +
      lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam z) =
        lastPassage f xy) :
    ∃ t : jumpSimplex (a + d + 1) xy,
      pathLength f xy t = lastPassage f xy ∧
      z.val ≤ PathLaws.Simplex.withEndpoints (a + d + 1) xy.val.1 xy.val.2 t.val
        ⟨a + 1, by omega⟩ := by
  -- Concatenate maximizing piece tuples; the common-row increments telescope.
  obtain ⟨u, hu, _⟩ := lastPassage_attained_ordinary
    (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam z)
  obtain ⟨v, hv, _⟩ := lastPassage_attained_ordinary
    (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam z)
  let t : jumpSimplex (a + (d + 1)) xy :=
    ⟨Fin.append u.val v.val, append_mem (a := a) (b := d + 1) xy z u v⟩
  have ht : pathLength f xy t = lastPassage f xy := by
    calc
      pathLength f xy t = pathLength (prefixRows (a := a) (b := d + 1) f)
          (xy.leftOfSeam z) u +
          pathLength (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam z) v :=
        append_length (a := a) (b := d + 1) f xy z u v
      _ = lastPassage f xy := by rw [hu, hv, hz]
  -- The first suffix jump is the exit coordinate, and follows the cut.
  refine ⟨t, ht, ?_⟩
  have hi : (⟨a + 1, by omega⟩ : Fin (a + d + 1 + 2)) =
      (⟨a, by omega⟩ : Fin (a + d + 1)).castSucc.succ := by ext; simp
  rw [hi]
  simp only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc]
  change z.val ≤ Fin.append u.val v.val (Fin.natAdd a 0)
  rw [Fin.append_right]
  exact v.property.1.1 0

/-- Among the maximizing weak jump tuples, the seam-exit coordinate has a
maximum. This is the compactness step in the first packet of
`runs/DL-PUBLIC-SLICE-447/spec.md`, with provenance E:jump, L:metric and E:Ln. -/
theorem exists_greatest_maximizing_seam_exit (a d : ℕ)
    (f : RowProfiles (a + d + 1)) (xy : TimeInterval) :
    ∃ t : jumpSimplex (a + d + 1) xy,
      pathLength f xy t = lastPassage f xy ∧
      ∀ u : jumpSimplex (a + d + 1) xy,
        pathLength f xy u = lastPassage f xy →
        PathLaws.Simplex.withEndpoints (a + d + 1) xy.val.1 xy.val.2 u.val
            ⟨a + 1, by omega⟩ ≤
          PathLaws.Simplex.withEndpoints (a + d + 1) xy.val.1 xy.val.2 t.val
            ⟨a + 1, by omega⟩ := by
  -- The maximizing fiber is closed in the compact weak simplex and nonempty.
  let : CompactSpace (jumpSimplex (a + d + 1) xy) :=
    isCompact_iff_compactSpace.mp (isCompact_jumpSimplex_ordinary _ xy)
  let S : Set (jumpSimplex (a + d + 1) xy) :=
    {t | pathLength f xy t = lastPassage f xy}
  have hclosed : IsClosed S :=
    isClosed_eq (continuous_pathLength_ordinary f xy) continuous_const
  have hcompact : IsCompact S := hclosed.isCompact
  obtain ⟨t, ht, _⟩ := lastPassage_attained_ordinary f xy
  have hnonempty : S.Nonempty := ⟨t, ht⟩
  -- A continuous extended coordinate attains its maximum on that fiber.
  obtain ⟨u, hu, hmax⟩ := hcompact.exists_isMaxOn hnonempty
    (continuous_jumpCoordinate xy ⟨a + 1, by omega⟩).continuousOn
  exact ⟨u, hu, fun v hv => hmax hv⟩

/-- There is a greatest common-row maximizing cut; it is also an adjacent-row
maximizer and every adjacent-row maximizer lies to its left. This is the first
packet of `runs/DL-PUBLIC-SLICE-447/spec.md`, provenance E:jump, L:metric and
E:Ln. -/
theorem exists_greatest_common_and_adjacent_cut (a d : ℕ)
    (f : RowProfiles (a + d + 1)) (xy : TimeInterval) :
    ∃ z : Set.Icc xy.val.1 xy.val.2,
      lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam z) +
        lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam z) =
          lastPassage f xy ∧
      lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam z) +
        lastPassage (adjacentRowSuffix (a := a) (b := d) f) (xy.rightOfSeam z) =
          lastPassage f xy ∧
      (∀ w : Set.Icc xy.val.1 xy.val.2,
        lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam w) +
          lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam w) =
            lastPassage f xy → w.val ≤ z.val) ∧
      (∀ w : Set.Icc xy.val.1 xy.val.2,
        lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam w) +
          lastPassage (adjacentRowSuffix (a := a) (b := d) f) (xy.rightOfSeam w) =
            lastPassage f xy → w.val ≤ z.val) := by
  -- Maximize the seam-exit coordinate on the compact maximizing fiber.
  obtain ⟨t, ht, hmax⟩ := exists_greatest_maximizing_seam_exit a d f xy
  obtain ⟨z, hz, hadj⟩ := maximizing_tuple_adjacent_cut a d f xy t ht
  have hcoord : PathLaws.Simplex.withEndpoints (a + d + 1) xy.val.1 xy.val.2 t.val
      ⟨a + 1, by omega⟩ = z.val := by
    rw [withEndpoints_eq_interior _ _ _ _ ⟨a, by omega⟩ (by simp)]
    exact hz.symm
  -- The inserted zero-length shared row compares the two cut values.
  have common_of_adj (w : Set.Icc xy.val.1 xy.val.2)
      (hw : lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam w) +
        lastPassage (adjacentRowSuffix (a := a) (b := d) f) (xy.rightOfSeam w) =
          lastPassage f xy) :
      lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam w) +
        lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam w) =
          lastPassage f xy := by
    apply le_antisymm (lastPassage_common_row_le a (d + 1) f xy w)
    rw [← hw]
    exact adjacent_row_le_common_row a d f xy w
  -- Each common cut concatenates to a full optimizer with a later exit.
  have hgreat (w : Set.Icc xy.val.1 xy.val.2)
      (hw : lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam w) +
        lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam w) =
          lastPassage f xy) : w.val ≤ z.val := by
    obtain ⟨u, hu, hwu⟩ := common_row_maximizer_has_maximizing_tuple a d f xy w hw
    exact hwu.trans (by simpa only [hcoord] using hmax u hu)
  exact ⟨z, common_of_adj z hadj, hadj, hgreat,
    fun w hw => hgreat w (common_of_adj w hw)⟩

end PathLaws.DL

end
