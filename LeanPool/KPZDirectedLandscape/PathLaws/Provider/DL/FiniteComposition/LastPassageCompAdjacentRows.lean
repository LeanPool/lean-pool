/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteAdjacentRowSeam
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteComposition.LeftOfSeam
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteComposition.RightOfSeam
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteComposition.PrefixRows
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteComposition.AdjacentRowSuffix

/-! # Last passage comp adjacent rows -/

@[expose] public section

open scoped BigOperators

namespace PathLaws.DL

/-- Adjacent-row metric composition, including endpoint seams and weak jumps
(DOV Lemma 3.2, L:metric, second equation). -/
theorem lastPassage_comp_adjacent_rows_provider (a b : ℕ) (f : RowProfiles (a + b + 1))
    (xy : TimeInterval) :
    lastPassage f xy =
      sSup (Set.range (fun z : Set.Icc xy.val.1 xy.val.2 =>
        lastPassage (prefixRows (a := a) (b := b + 1) f)
            (TimeInterval.leftOfSeam xy z) +
          lastPassage (adjacentRowSuffix (a := a) (b := b) f)
            (TimeInterval.rightOfSeam xy z))) := by
  -- Glue maximizers at every closed-interval seam to bound its candidate.
  have upper (z : Set.Icc xy.val.1 xy.val.2) :
      lastPassage (prefixRows (a := a) (b := b + 1) f) (xy.leftOfSeam z) +
        lastPassage (adjacentRowSuffix (a := a) (b := b) f) (xy.rightOfSeam z) ≤
      lastPassage f xy := by
    obtain ⟨l, hl, _⟩ := lastPassage_attained_ordinary
      (prefixRows (a := a) (b := b + 1) f) (xy.leftOfSeam z)
    obtain ⟨r, hr, _⟩ := lastPassage_attained_ordinary
      (adjacentRowSuffix (a := a) (b := b) f) (xy.rightOfSeam z)
    let t : jumpSimplex (a + b + 1) xy :=
      ⟨fun i => Fin.append l.val (Fin.cons z.val r.val) ⟨i.val, by omega⟩,
        adjacent_rows_glue_mem xy z l r⟩
    have htl (i : Fin a) : t.val ⟨i.val, by omega⟩ = l.val i :=
      Fin.append_left l.val (Fin.cons z.val r.val) i
    have htz : t.val ⟨a, by omega⟩ = z.val := by
      change Fin.append l.val (Fin.cons z.val r.val) (Fin.natAdd a 0) = z.val
      simp only [Fin.append_right, Fin.cons_zero]
    have htr (i : Fin b) : t.val ⟨a + 1 + i.val, by omega⟩ = r.val i := by
      have hi : (⟨a + 1 + i.val, by omega⟩ : Fin (a + (b + 1))) =
          Fin.natAdd a i.succ := by ext; simp only [Fin.val_natAdd, Fin.val_succ]; omega
      change Fin.append l.val (Fin.cons z.val r.val) ⟨a + 1 + i.val, by omega⟩ = r.val i
      rw [hi, Fin.append_right, Fin.cons_succ]
    have hlen := pathLength_split_adjacent_rows f xy z t l r htl htz htr
    obtain ⟨u, hu, hmax⟩ := lastPassage_attained_ordinary f xy
    rw [← hl, ← hr, ← hlen, ← hu]
    exact hmax t
  -- Cut a full maximizing tuple at extended index a+1 (ordinary index a).
  obtain ⟨t, ht, _⟩ := lastPassage_attained_ordinary f xy
  let z : Set.Icc xy.val.1 xy.val.2 :=
    ⟨t.val ⟨a, by omega⟩, t.property.1.1 _, t.property.1.2 _⟩
  let l : jumpSimplex a (xy.leftOfSeam z) :=
    ⟨fun i => t.val ⟨i.val, by omega⟩, by
      refine ⟨⟨fun i => t.property.1.1 _, fun i => ?_⟩, ?_⟩
      · exact t.property.2 (show (⟨i.val, by omega⟩ : Fin (a + b + 1)) ≤
          ⟨a, by omega⟩ by exact Nat.le_of_lt i.isLt)
      · intro i j h
        exact t.property.2 (show (⟨i.val, by omega⟩ : Fin (a + b + 1)) ≤
          ⟨j.val, by omega⟩ from h)⟩
  let r : jumpSimplex b (xy.rightOfSeam z) :=
    ⟨fun i => t.val ⟨a + 1 + i.val, by omega⟩, by
      refine ⟨⟨fun i => ?_, fun i => t.property.1.2 _⟩, ?_⟩
      · exact t.property.2 (show (⟨a, by omega⟩ : Fin (a + b + 1)) ≤
          ⟨a + 1 + i.val, by omega⟩ by simp only [Fin.le_def]; omega)
      · intro i j h
        apply t.property.2
        simpa only [Fin.le_def, Nat.add_le_add_iff_left] using h⟩
  have hlen := pathLength_split_adjacent_rows f xy z t l r (fun _ => rfl) rfl (fun _ => rfl)
  obtain ⟨lm, hlm, hml⟩ := lastPassage_attained_ordinary
    (prefixRows (a := a) (b := b + 1) f) (xy.leftOfSeam z)
  obtain ⟨rm, hrm, hmr⟩ := lastPassage_attained_ordinary
    (adjacentRowSuffix (a := a) (b := b) f) (xy.rightOfSeam z)
  have lower : lastPassage f xy ≤
      lastPassage (prefixRows (a := a) (b := b + 1) f) (xy.leftOfSeam z) +
        lastPassage (adjacentRowSuffix (a := a) (b := b) f) (xy.rightOfSeam z) := by
    rw [← ht, hlen, ← hlm, ← hrm]
    exact add_le_add (hml l) (hmr r)
  -- The seam range is nonempty and bounded; its literal supremum is the maximum.
  apply le_antisymm
  · exact lower.trans (le_csSup ⟨lastPassage f xy, by
      rintro _ ⟨w, rfl⟩
      exact upper w⟩ (Set.mem_range_self z))
  · apply csSup_le ⟨_, Set.mem_range_self z⟩
    rintro _ ⟨w, rfl⟩
    exact upper w

end PathLaws.DL

end
