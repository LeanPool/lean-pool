/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtrema
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteComposition.LeftOfSeam
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteComposition.RightOfSeam
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteComposition.PrefixRows
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteComposition.CommonRowSuffix

/-! # Last passage comp common row -/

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

private theorem split_exists {a b : ℕ} (xy : TimeInterval)
    (t : jumpSimplex (a + b) xy) :
    ∃ (z : Set.Icc xy.val.1 xy.val.2)
      (u : jumpSimplex a (xy.leftOfSeam z))
      (v : jumpSimplex b (xy.rightOfSeam z)), Fin.append u.val v.val = t.val := by
  -- Entry into the common row is extended coordinate a, including a = 0.
  cases a with
  | zero =>
    let z : Set.Icc xy.val.1 xy.val.2 := ⟨xy.val.1, le_rfl, xy.property⟩
    let u : jumpSimplex 0 (xy.leftOfSeam z) :=
      ⟨Fin.elim0, ⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
        fun i => Fin.elim0 i⟩⟩
    let v : jumpSimplex b (xy.rightOfSeam z) :=
      ⟨fun i => t.val (i.natAdd 0), ⟨⟨fun i => t.property.1.1 _,
        fun i => t.property.1.2 _⟩, fun i j hij => t.property.2 (by
          simpa only [Fin.le_iff_val_le_val, Fin.val_natAdd, Nat.zero_add] using hij)⟩⟩
    refine ⟨z, u, v, ?_⟩
    funext i
    induction i using Fin.addCases with
    | left i => exact Fin.elim0 i
    | right i => exact Fin.append_right u.val v.val i
  | succ a =>
    let q : Fin (a + 1 + b) := ⟨a, by omega⟩
    let z : Set.Icc xy.val.1 xy.val.2 :=
      ⟨t.val q, t.property.1.1 q, t.property.1.2 q⟩
    let u : jumpSimplex (a + 1) (xy.leftOfSeam z) :=
      ⟨fun i => t.val (i.castAdd b), ⟨⟨fun i => t.property.1.1 _,
        fun i => t.property.2 (show i.castAdd b ≤ q by
          simp only [Fin.le_iff_val_le_val, Fin.val_castAdd]; dsimp [q]; omega)⟩,
        fun i j hij => t.property.2 (by
          simpa only [Fin.le_iff_val_le_val, Fin.val_castAdd] using hij)⟩⟩
    let v : jumpSimplex b (xy.rightOfSeam z) :=
      ⟨fun i => t.val (i.natAdd (a + 1)), ⟨⟨fun i =>
        t.property.2 (show q ≤ i.natAdd (a + 1) by
          simp only [Fin.le_iff_val_le_val, Fin.val_natAdd]; dsimp [q]; omega),
        fun i => t.property.1.2 _⟩,
        fun i j hij => t.property.2 (by
          simpa only [Fin.le_iff_val_le_val, Fin.val_natAdd,
            Nat.add_le_add_iff_left] using hij)⟩⟩
    refine ⟨z, u, v, ?_⟩
    funext i
    induction i using Fin.addCases with
    | left i => exact Fin.append_left u.val v.val i
    | right i => exact Fin.append_right u.val v.val i

/-- DOV Lemma 3.2 (L:metric): passage values compose over a shared row,
with the seam ranging over the full closed time interval. -/
theorem lastPassage_comp_common_row_provider (a b : ℕ) (f : RowProfiles (a + b))
    (xy : TimeInterval) :
    lastPassage f xy =
      sSup (Set.range (fun z : Set.Icc xy.val.1 xy.val.2 =>
        lastPassage (prefixRows (a := a) (b := b) f) (TimeInterval.leftOfSeam xy z) +
          lastPassage (commonRowSuffix (a := a) (b := b) f)
            (TimeInterval.rightOfSeam xy z))) := by
  -- Glue the two maximizing tuples at each seam.
  have hglue (z : Set.Icc xy.val.1 xy.val.2) :
      lastPassage (prefixRows f) (xy.leftOfSeam z) +
        lastPassage (commonRowSuffix f) (xy.rightOfSeam z) ≤ lastPassage f xy := by
    obtain ⟨u, hu, _⟩ := lastPassage_attained_ordinary (prefixRows f) (xy.leftOfSeam z)
    obtain ⟨v, hv, _⟩ := lastPassage_attained_ordinary (commonRowSuffix f) (xy.rightOfSeam z)
    obtain ⟨w, hw, hmax⟩ := lastPassage_attained_ordinary f xy
    rw [← hu, ← hv, ← append_length f xy z u v, ← hw]
    exact hmax _
  have hbounded : BddAbove (Set.range (fun z : Set.Icc xy.val.1 xy.val.2 =>
      lastPassage (prefixRows f) (xy.leftOfSeam z) +
        lastPassage (commonRowSuffix f) (xy.rightOfSeam z))) := by
    refine ⟨lastPassage f xy, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hglue z
  apply le_antisymm
  · -- Split a maximizing full tuple at entry into row a.
    obtain ⟨t, ht, _⟩ := lastPassage_attained_ordinary f xy
    obtain ⟨z, u, v, huv⟩ := split_exists (a := a) (b := b) xy t
    have hlength : pathLength f xy t =
        pathLength (prefixRows f) (xy.leftOfSeam z) u +
          pathLength (commonRowSuffix f) (xy.rightOfSeam z) v := by
      have heq : (⟨Fin.append u.val v.val, append_mem xy z u v⟩ :
          jumpSimplex (a + b) xy) = t := Subtype.ext huv
      rw [← heq]
      exact append_length f xy z u v
    obtain ⟨ul, hul, hml⟩ := lastPassage_attained_ordinary (prefixRows f) (xy.leftOfSeam z)
    obtain ⟨vr, hvr, hmr⟩ := lastPassage_attained_ordinary (commonRowSuffix f) (xy.rightOfSeam z)
    have hl := hml u
    have hr := hmr v
    rw [hul] at hl
    rw [hvr] at hr
    calc
      lastPassage f xy = pathLength f xy t := ht.symm
      _ = _ := hlength
      _ ≤ lastPassage (prefixRows f) (xy.leftOfSeam z) +
          lastPassage (commonRowSuffix f) (xy.rightOfSeam z) := add_le_add hl hr
      _ ≤ _ := le_csSup hbounded (Set.mem_range_self z)
  · apply csSup_le
    · exact ⟨_, Set.mem_range_self ⟨xy.val.1, le_rfl, xy.property⟩⟩
    · rintro _ ⟨z, rfl⟩
      exact hglue z

end PathLaws.DL

end
