/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteDisjointPathFamilies
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteComposition.LeftOfSeam
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteComposition.RightOfSeam
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteComposition.PrefixRows
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteComposition.AdjacentRowSuffix
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.PathLength
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteAdjacentRowSeam
import Mathlib.Tactic

/-! Crossing-time order for the row split of DOV L:split-path and E:split-at-m. -/

@[expose] public section

open Set Filter
open scoped Topology BigOperators

namespace PathLaws.DL

/-- DOV L:split-path: adjacent disjoint paths with ordered endpoints cross
any common row cut in weakly increasing time order. -/
theorem crossing_time_le_of_adjacentDisjoint {k : ℕ} {ℓ : ℤ} {xy uv : TimeInterval}
    (π : Path k ℓ xy) (ρ : Path k ℓ uv)
    (t : jumpSimplex k xy) (u : jumpSimplex k uv)
    (hπ : HasJumpTimes π t) (hρ : HasJumpTimes ρ u)
    (hd : AdjacentDisjoint π ρ)
    (hx : xy.val.1 ≤ uv.val.1) (hy : xy.val.2 ≤ uv.val.2) (j : Fin k) :
    t.val j ≤ u.val j := by
  -- A reversed pair of crossings has a common interior time between them.
  by_contra hn
  obtain ⟨s, hs, ht⟩ := exists_between (lt_of_not_ge hn)
  have hsxy : s ∈ Ioo xy.val.1 xy.val.2 :=
    ⟨lt_of_le_of_lt (hx.trans (u.property.1.1 j)) hs,
      lt_of_lt_of_le ht (t.property.1.2 j)⟩
  have hsuv : s ∈ Ioo uv.val.1 uv.val.2 :=
    ⟨lt_of_le_of_lt (u.property.1.1 j) hs,
      lt_of_lt_of_le ht ((t.property.1.2 j).trans hy)⟩
  -- The first path is still above the cut and the second has crossed it.
  have ha := (hπ j ⟨s, hsxy.1.le, hsxy.2.le⟩).1 ht
  have hb := (hρ j ⟨s, hsuv.1.le, hsuv.2.le⟩).2 hs.le
  have hc := hd s hsxy hsuv
  dsimp [rowLevel] at ha hb
  omega

/-- DOV L:split-path: the crossing times of a disjoint family are weakly ordered. -/
theorem disjoint_family_crossing_time_monotone {n k : ℕ} {ℓ : ℤ}
    (xy : Fin (n + 1) → TimeInterval)
    (π : DisjointPathFamily (fun _ : Fin (n + 1) => k) (fun _ => ℓ) xy)
    (t : ∀ i, jumpSimplex k (xy i)) (hπ : ∀ i, HasJumpTimes (π.val i) (t i))
    (hx : Monotone fun i => (xy i).val.1) (hy : Monotone fun i => (xy i).val.2)
    (j : Fin k) : Monotone fun i => (t i).val j := by
  -- The two-path argument applies to every adjacent pair.
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  apply crossing_time_le_of_adjacentDisjoint (π.val i.castSucc) (π.val i.succ)
    (t i.castSucc) (t i.succ) (hπ i.castSucc) (hπ i.succ)
  · exact π.property ⟨i.val, by omega⟩
  · exact hx (Fin.castSucc_le_succ i)
  · exact hy (Fin.castSucc_le_succ i)

/-- DOV L:split-path and E:split-at-m: cutting a jump tuple at the edge
between adjacent row blocks preserves every jump coordinate. -/
theorem split_jump_tuple {a b : ℕ} {xy : TimeInterval}
    (t : jumpSimplex (a + b + 1) xy) :
    ∃ (z : Icc xy.val.1 xy.val.2)
      (l : jumpSimplex a (xy.leftOfSeam z))
      (r : jumpSimplex b (xy.rightOfSeam z)),
      z.val = t.val ⟨a, by omega⟩ ∧
      (∀ i : Fin a, l.val i = t.val ⟨i.val, by omega⟩) ∧
      (∀ i : Fin b, r.val i = t.val ⟨a + 1 + i.val, by omega⟩) := by
  -- The cut coordinate is within the full interval, even at an endpoint.
  let z : Icc xy.val.1 xy.val.2 :=
    ⟨t.val ⟨a, by omega⟩, t.property.1.1 _, t.property.1.2 _⟩
  -- Monotonicity bounds every retained coordinate by the cut coordinate.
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
  exact ⟨z, l, r, rfl, (fun _ => rfl), (fun _ => rfl)⟩


 /-- DOV L:split-path and E:split-at-m: adjoining the seam to two weak
jump tuples gives a full tuple and preserves every coordinate. -/
theorem rejoin_jump_tuple {a b : ℕ} (xy : TimeInterval)
    (z : Icc xy.val.1 xy.val.2)
    (l : jumpSimplex a (xy.leftOfSeam z))
    (r : jumpSimplex b (xy.rightOfSeam z)) :
    ∃ t : jumpSimplex (a + b + 1) xy,
      t.val ⟨a, by omega⟩ = z.val ∧
      (∀ i : Fin a, t.val ⟨i.val, by omega⟩ = l.val i) ∧
      (∀ i : Fin b, t.val ⟨a + 1 + i.val, by omega⟩ = r.val i) := by
  -- Insert the seam between the two blocks of coordinates.
  let t : jumpSimplex (a + b + 1) xy :=
    ⟨fun i => Fin.append l.val (Fin.cons z.val r.val) ⟨i.val, by omega⟩,
      adjacent_rows_glue_mem xy z l r⟩
  refine ⟨t, ?_, ?_, ?_⟩
  · change Fin.append l.val (Fin.cons z.val r.val) (Fin.natAdd a 0) = z.val
    simp only [Fin.append_right, Fin.cons_zero]
  · intro i
    exact Fin.append_left l.val (Fin.cons z.val r.val) i
  · intro i
    have hi : (⟨a + 1 + i.val, by omega⟩ : Fin (a + (b + 1))) =
        Fin.natAdd a i.succ := by ext; simp only [Fin.val_natAdd, Fin.val_succ]; omega
    change Fin.append l.val (Fin.cons z.val r.val) ⟨a + 1 + i.val, by omega⟩ = r.val i
    rw [hi, Fin.append_right, Fin.cons_succ]

private theorem values_eq_of_row_cuts {k : ℕ} {ℓ x y : ℤ}
    (hx : ℓ - (k : ℤ) ≤ x ∧ x ≤ ℓ)
    (hy : ℓ - (k : ℤ) ≤ y ∧ y ≤ ℓ)
    (h : ∀ j : Fin k,
      (rowLevel ℓ j.castSucc ≤ x ∧ rowLevel ℓ j.castSucc ≤ y) ∨
      (x ≤ rowLevel ℓ j.succ ∧ y ≤ rowLevel ℓ j.succ)) : x = y := by
  -- A strict difference would put the values on opposite sides of one cut.
  have hnot (p q : ℤ) (hp : ℓ - (k : ℤ) ≤ p ∧ p ≤ ℓ)
      (hq : ℓ - (k : ℤ) ≤ q ∧ q ≤ ℓ)
      (hc : ∀ j : Fin k,
        (rowLevel ℓ j.castSucc ≤ p ∧ rowLevel ℓ j.castSucc ≤ q) ∨
        (p ≤ rowLevel ℓ j.succ ∧ q ≤ rowLevel ℓ j.succ)) : ¬ p < q := by
    intro hpq
    let n := (ℓ - q).toNat
    have hn : (n : ℤ) = ℓ - q := Int.toNat_of_nonneg (by omega)
    have hnk : n < k := by omega
    have hh := hc ⟨n, hnk⟩
    dsimp [rowLevel] at hh
    omega
  apply le_antisymm
  · exact le_of_not_gt (hnot y x hy hx (fun j => by
      rcases h j with h | h
      · exact Or.inl ⟨h.2, h.1⟩
      · exact Or.inr ⟨h.2, h.1⟩))
  · exact le_of_not_gt (hnot x y hx hy h)

/-- DOV L:split-path: before the cut, the path encoded by the retained
prefix jumps agrees with the original path. -/
theorem prefix_path_value {a b : ℕ} {ℓ : ℤ} {xy : TimeInterval}
    (t : jumpSimplex (a + b + 1) xy)
    (z : Icc xy.val.1 xy.val.2) (l : jumpSimplex a (xy.leftOfSeam z))
    (π : Path (a + b + 1) ℓ xy) (p : Path a ℓ (xy.leftOfSeam z))
    (ht : HasJumpTimes π t) (hl : HasJumpTimes p l)
    (hz : z.val = t.val ⟨a, by omega⟩)
    (he : ∀ i : Fin a, l.val i = t.val ⟨i.val, by omega⟩)
    (s : Icc (xy.leftOfSeam z).val.1 (xy.leftOfSeam z).val.2)
    (hs : s.val < z.val) :
    p.val s = π.val ⟨s.val, s.property.1, s.property.2.trans z.property.2⟩ := by
  -- Before the seam the full path remains within the prefix's row range.
  let q : Icc xy.val.1 xy.val.2 := ⟨s.val, s.property.1, s.property.2.trans z.property.2⟩
  have hp := path_value_bounds p s
  have hq := path_value_bounds π q
  have hcut := (ht ⟨a, by omega⟩ q).1 (by simpa only [← hz] using hs)
  have hq' : ℓ - (a : ℤ) ≤ π.val q ∧ π.val q ≤ ℓ := by
    dsimp [rowLevel] at hcut
    exact ⟨hcut, hq.2⟩
  apply values_eq_of_row_cuts hp hq'
  -- Corresponding coordinates impose the same row cut at this time.
  intro j
  by_cases hj : s.val < l.val j
  · left
    have h1 := (hl j s).1 hj
    have h2 := (ht ⟨j.val, by omega⟩ q).1 (by simpa only [← he j] using hj)
    exact ⟨h1, h2⟩
  · right
    have h1 := (hl j s).2 (le_of_not_gt hj)
    have h2 := (ht ⟨j.val, by omega⟩ q).2 (by simpa only [← he j] using le_of_not_gt hj)
    exact ⟨h1, h2⟩

/-- DOV L:split-path: at and after the cut, the path encoded by the retained
suffix jumps agrees with the original right-continuous path. -/
theorem suffix_path_value {a b : ℕ} {ℓ : ℤ} {xy : TimeInterval}
    (t : jumpSimplex (a + b + 1) xy)
    (z : Icc xy.val.1 xy.val.2) (r : jumpSimplex b (xy.rightOfSeam z))
    (π : Path (a + b + 1) ℓ xy)
    (p : Path b (ℓ - ((a + 1 : ℕ) : ℤ)) (xy.rightOfSeam z))
    (ht : HasJumpTimes π t) (hr : HasJumpTimes p r)
    (hz : z.val = t.val ⟨a, by omega⟩)
    (he : ∀ i : Fin b, r.val i = t.val ⟨a + 1 + i.val, by omega⟩)
    (s : Icc (xy.rightOfSeam z).val.1 (xy.rightOfSeam z).val.2) :
    p.val s = π.val ⟨s.val, z.property.1.trans s.property.1, s.property.2⟩ := by
  -- At the seam the full path has crossed into the lower row block.
  let q : Icc xy.val.1 xy.val.2 := ⟨s.val, z.property.1.trans s.property.1, s.property.2⟩
  have hp := path_value_bounds p s
  have hq := path_value_bounds π q
  have hcut := (ht ⟨a, by omega⟩ q).2 (by simpa only [q, ← hz, TimeInterval.rightOfSeam] using
    s.property.1)
  have hq' : (ℓ - ((a + 1 : ℕ) : ℤ)) - (b : ℤ) ≤ π.val q ∧
      π.val q ≤ ℓ - ((a + 1 : ℕ) : ℤ) := by
    dsimp [rowLevel] at hcut
    constructor <;> omega
  apply values_eq_of_row_cuts hp hq'
  -- Every retained suffix coordinate cuts the same physical rows.
  intro j
  by_cases hj : s.val < r.val j
  · left
    have h1 := (hr j s).1 hj
    have h2 := (ht ⟨a + 1 + j.val, by omega⟩ q).1 (by simpa only [← he j] using hj)
    dsimp [rowLevel] at h1 h2 ⊢
    constructor <;> omega
  · right
    have h1 := (hr j s).2 (le_of_not_gt hj)
    have h2 := (ht ⟨a + 1 + j.val, by omega⟩ q).2 (by simpa only [← he j] using le_of_not_gt hj)
    dsimp [rowLevel] at h1 h2 ⊢
    constructor <;> omega

/-- DOV L:split-path: a disjoint family splits into disjoint families on
adjacent row blocks, with all crossing times and jump coordinates retained. -/
theorem split_disjoint_family {n a b : ℕ} {ℓ : ℤ}
    (xy : Fin n → TimeInterval)
    (π : DisjointPathFamily (fun _ : Fin n => a + b + 1) (fun _ => ℓ) xy)
    (t : ∀ i, jumpSimplex (a + b + 1) (xy i))
    (ht : ∀ i, HasJumpTimes (π.val i) (t i))
    (hx : Monotone fun i => (xy i).val.1) (hy : Monotone fun i => (xy i).val.2) :
    ∃ (z : ∀ i, Icc (xy i).val.1 (xy i).val.2)
      (l : ∀ i, jumpSimplex a ((xy i).leftOfSeam (z i)))
      (r : ∀ i, jumpSimplex b ((xy i).rightOfSeam (z i)))
      (p : DisjointPathFamily (fun _ => a) (fun _ => ℓ)
        (fun i => (xy i).leftOfSeam (z i)))
      (q : DisjointPathFamily (fun _ => b) (fun _ => ℓ - ((a + 1 : ℕ) : ℤ))
        (fun i => (xy i).rightOfSeam (z i))),
      Monotone (fun i => (z i).val) ∧
      (∀ i, (z i).val = (t i).val ⟨a, by omega⟩) ∧
      (∀ i j, (l i).val j = (t i).val ⟨j.val, by omega⟩) ∧
      (∀ i j, (r i).val j = (t i).val ⟨a + 1 + j.val, by omega⟩) ∧
      (∀ i, HasJumpTimes (p.val i) (l i)) ∧
      (∀ i, HasJumpTimes (q.val i) (r i)) := by
  -- Cut each tuple at its crossing and encode both restricted tuples.
  choose z l r hz hl hr using fun i => split_jump_tuple (t i)
  choose p hp using fun i => jump_tuple_has_path ℓ (l i)
  choose q hq using fun i => jump_tuple_has_path (ℓ - ((a + 1 : ℕ) : ℤ)) (r i)
  have hpdis : ∀ i : Fin (n - 1), AdjacentDisjoint
      (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) := by
    intro i s hs hs'
    let i₁ : Fin n := ⟨i.val, by omega⟩
    let i₂ : Fin n := ⟨i.val + 1, by omega⟩
    -- A prefix interior point is interior to both full paths and before both cuts.
    have h₁ : s ∈ Ioo (xy i₁).val.1 (xy i₁).val.2 :=
      ⟨hs.1, lt_of_lt_of_le hs.2 (z i₁).property.2⟩
    have h₂ : s ∈ Ioo (xy i₂).val.1 (xy i₂).val.2 :=
      ⟨hs'.1, lt_of_lt_of_le hs'.2 (z i₂).property.2⟩
    have hfull := π.property i s h₁ h₂
    have he₁ := prefix_path_value (t i₁) (z i₁) (l i₁) (π.val i₁) (p i₁)
      (ht i₁) (hp i₁) (hz i₁) (hl i₁) ⟨s, hs.1.le, hs.2.le⟩ hs.2
    have he₂ := prefix_path_value (t i₂) (z i₂) (l i₂) (π.val i₂) (p i₂)
      (ht i₂) (hp i₂) (hz i₂) (hl i₂) ⟨s, hs'.1.le, hs'.2.le⟩ hs'.2
    rw [he₁, he₂]
    exact hfull
  have hqdis : ∀ i : Fin (n - 1), AdjacentDisjoint
      (q ⟨i.val, by omega⟩) (q ⟨i.val + 1, by omega⟩) := by
    intro i s hs hs'
    let i₁ : Fin n := ⟨i.val, by omega⟩
    let i₂ : Fin n := ⟨i.val + 1, by omega⟩
    -- A suffix interior point is interior to both full paths and after both cuts.
    have h₁ : s ∈ Ioo (xy i₁).val.1 (xy i₁).val.2 :=
      ⟨lt_of_le_of_lt (z i₁).property.1 hs.1, hs.2⟩
    have h₂ : s ∈ Ioo (xy i₂).val.1 (xy i₂).val.2 :=
      ⟨lt_of_le_of_lt (z i₂).property.1 hs'.1, hs'.2⟩
    have hfull := π.property i s h₁ h₂
    have he₁ := suffix_path_value (t i₁) (z i₁) (r i₁) (π.val i₁) (q i₁)
      (ht i₁) (hq i₁) (hz i₁) (hr i₁) ⟨s, hs.1.le, hs.2.le⟩
    have he₂ := suffix_path_value (t i₂) (z i₂) (r i₂) (π.val i₂) (q i₂)
      (ht i₂) (hq i₂) (hz i₂) (hr i₂) ⟨s, hs'.1.le, hs'.2.le⟩
    rw [he₁, he₂]
    exact hfull
  refine ⟨z, l, r, ⟨p, hpdis⟩, ⟨q, hqdis⟩, ?_, hz, hl, hr, hp, hq⟩
  -- The earlier cut-order result supplies the weakly ordered seam tuple.
  intro i j hij
  change (z i).val ≤ (z j).val
  rw [hz i, hz j]
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    exact disjoint_family_crossing_time_monotone xy π t ht hx hy ⟨a, by omega⟩ hij

private theorem path_constant_to_right {k : ℕ} {ℓ : ℤ} {xy : TimeInterval}
    (π : Path k ℓ xy) (s : Icc xy.val.1 xy.val.2) (hs : s.val < xy.val.2) :
    ∃ v : Icc xy.val.1 xy.val.2, s.val < v.val ∧
      ∀ u : Icc xy.val.1 xy.val.2, s.val < u.val → u.val < v.val → π.val u = π.val s := by
  -- Right continuity into the discrete integers makes the path locally constant.
  have he : ∀ᶠ u in 𝓝[>] s, π.val u = π.val s :=
    (π.property.2.1.isRightContinuous s).eventually ((isOpen_discrete _).mem_nhds (Set.mem_singleton
      _))
  have htop : s < (⟨xy.val.2, xy.property, le_rfl⟩ : Icc xy.val.1 xy.val.2) := hs
  obtain ⟨v, hv, hsub⟩ := (nhdsGT_basis_of_exists_gt ⟨_, htop⟩).mem_iff.mp he
  exact ⟨v, hv, fun u hsu huv => hsub ⟨hsu, huv⟩⟩

/-- DOV L:split-path: weakly ordered seam times and disjoint families on
adjacent row blocks rejoin as a disjoint family with exactly the given jumps. -/
theorem rejoin_disjoint_family {n a b : ℕ} {ℓ : ℤ}
    (xy : Fin n → TimeInterval)
    (z : ∀ i, Icc (xy i).val.1 (xy i).val.2)
    (hz : Monotone fun i => (z i).val)
    (l : ∀ i, jumpSimplex a ((xy i).leftOfSeam (z i)))
    (r : ∀ i, jumpSimplex b ((xy i).rightOfSeam (z i)))
    (p : DisjointPathFamily (fun _ => a) (fun _ => ℓ)
      (fun i => (xy i).leftOfSeam (z i)))
    (q : DisjointPathFamily (fun _ => b) (fun _ => ℓ - ((a + 1 : ℕ) : ℤ))
      (fun i => (xy i).rightOfSeam (z i)))
    (hp : ∀ i, HasJumpTimes (p.val i) (l i))
    (hq : ∀ i, HasJumpTimes (q.val i) (r i)) :
    ∃ (t : ∀ i, jumpSimplex (a + b + 1) (xy i))
      (π : DisjointPathFamily (fun _ => a + b + 1) (fun _ => ℓ) xy),
      (∀ i, (t i).val ⟨a, by omega⟩ = (z i).val) ∧
      (∀ i j, (t i).val ⟨j.val, by omega⟩ = (l i).val j) ∧
      (∀ i j, (t i).val ⟨a + 1 + j.val, by omega⟩ = (r i).val j) ∧
      ∀ i, HasJumpTimes (π.val i) (t i) := by
  -- Concatenate the tuples with their seam coordinates and encode the paths.
  choose t ht hl hr using fun i => rejoin_jump_tuple (xy i) (z i) (l i) (r i)
  choose π hπ using fun i => jump_tuple_has_path ℓ (t i)
  have hd : ∀ i : Fin (n - 1), AdjacentDisjoint
      (π ⟨i.val, by omega⟩) (π ⟨i.val + 1, by omega⟩) := by
    intro i s hs hs'
    let i₁ : Fin n := ⟨i.val, by omega⟩
    let i₂ : Fin n := ⟨i.val + 1, by omega⟩
    have horder : (z i₁).val ≤ (z i₂).val := hz (by change i.val ≤ i.val + 1; omega)
    by_cases hbefore : s < (z i₁).val
    · -- Before both cuts the prefix-family inequality applies.
      have hbefore' : s < (z i₂).val := lt_of_lt_of_le hbefore horder
      have h₁ : s ∈ Ioo ((xy i₁).leftOfSeam (z i₁)).val.1
          ((xy i₁).leftOfSeam (z i₁)).val.2 := ⟨hs.1, hbefore⟩
      have h₂ : s ∈ Ioo ((xy i₂).leftOfSeam (z i₂)).val.1
          ((xy i₂).leftOfSeam (z i₂)).val.2 := ⟨hs'.1, hbefore'⟩
      have hdis := p.property i s h₁ h₂
      have he₁ := prefix_path_value (t i₁) (z i₁) (l i₁) (π i₁) (p.val i₁)
        (hπ i₁) (hp i₁) (ht i₁).symm (fun j => (hl i₁ j).symm)
        ⟨s, h₁.1.le, h₁.2.le⟩ hbefore
      have he₂ := prefix_path_value (t i₂) (z i₂) (l i₂) (π i₂) (p.val i₂)
        (hπ i₂) (hp i₂) (ht i₂).symm (fun j => (hl i₂ j).symm)
        ⟨s, h₂.1.le, h₂.2.le⟩ hbefore'
      rw [he₁, he₂] at hdis
      exact hdis
    · by_cases hbetween : s < (z i₂).val
      · -- Between the cuts the first path is on a strictly lower row block.
        have h₁ := (hπ i₁ ⟨a, by omega⟩ ⟨s, hs.1.le, hs.2.le⟩).2
          (by rw [ht i₁]; exact le_of_not_gt hbefore)
        have h₂ := (hπ i₂ ⟨a, by omega⟩ ⟨s, hs'.1.le, hs'.2.le⟩).1
          (by rw [ht i₂]; exact hbetween)
        dsimp [rowLevel] at h₁ h₂
        change (π i₁).val ⟨s, hs.1.le, hs.2.le⟩ < (π i₂).val ⟨s, hs'.1.le, hs'.2.le⟩
        omega
      · -- At or after both cuts, compare nearby suffix values and use right continuity.
        let s₁ : Icc (xy i₁).val.1 (xy i₁).val.2 := ⟨s, hs.1.le, hs.2.le⟩
        let s₂ : Icc (xy i₂).val.1 (xy i₂).val.2 := ⟨s, hs'.1.le, hs'.2.le⟩
        obtain ⟨v₁, hv₁, he₁⟩ := path_constant_to_right (π i₁) s₁ hs.2
        obtain ⟨v₂, hv₂, he₂⟩ := path_constant_to_right (π i₂) s₂ hs'.2
        obtain ⟨u, hsu, hu⟩ := exists_between (lt_min hv₁ hv₂)
        have hu₁ : u < v₁.val := lt_of_lt_of_le hu (min_le_left _ _)
        have hu₂ : u < v₂.val := lt_of_lt_of_le hu (min_le_right _ _)
        have h₁ : u ∈ Ioo ((xy i₁).rightOfSeam (z i₁)).val.1
            ((xy i₁).rightOfSeam (z i₁)).val.2 :=
          ⟨lt_of_le_of_lt (le_of_not_gt hbefore) hsu, lt_of_lt_of_le hu₁ v₁.property.2⟩
        have h₂ : u ∈ Ioo ((xy i₂).rightOfSeam (z i₂)).val.1
            ((xy i₂).rightOfSeam (z i₂)).val.2 :=
          ⟨lt_of_le_of_lt (le_of_not_gt hbetween) hsu, lt_of_lt_of_le hu₂ v₂.property.2⟩
        have hdis := q.property i u h₁ h₂
        have hvq₁ := suffix_path_value (t i₁) (z i₁) (r i₁) (π i₁) (q.val i₁)
          (hπ i₁) (hq i₁) (ht i₁).symm (fun j => (hr i₁ j).symm)
          ⟨u, h₁.1.le, h₁.2.le⟩
        have hvq₂ := suffix_path_value (t i₂) (z i₂) (r i₂) (π i₂) (q.val i₂)
          (hπ i₂) (hq i₂) (ht i₂).symm (fun j => (hr i₂ j).symm)
          ⟨u, h₂.1.le, h₂.2.le⟩
        rw [hvq₁, hvq₂, he₁ _ hsu hu₁, he₂ _ hsu hu₂] at hdis
        exact hdis
  exact ⟨t, ⟨π, hd⟩, ht, hl, hr, hπ⟩

/-- DOV E:split-at-m: the indexed path length is the sum of the lengths
on the two adjacent row blocks, with the crossing time as their common seam. -/
theorem adjacent_row_path_length_split {a b : ℕ} (f : RowProfiles (a + b + 1))
    (xy : TimeInterval) (z : Set.Icc xy.val.1 xy.val.2)
    (t : jumpSimplex (a + b + 1) xy)
    (l : jumpSimplex a (xy.leftOfSeam z))
    (r : jumpSimplex b (xy.rightOfSeam z))
    (hl : ∀ i : Fin a, t.val ⟨i.val, by omega⟩ = l.val i)
    (hz : t.val ⟨a, by omega⟩ = z.val)
    (hr : ∀ i : Fin b, t.val ⟨a + 1 + i.val, by omega⟩ = r.val i) :
    pathLength f xy t =
      pathLength (prefixRows (a := a) (b := b + 1) f) (xy.leftOfSeam z) l +
      pathLength (adjacentRowSuffix (a := a) (b := b) f) (xy.rightOfSeam z) r := by
  -- The accepted seam declaration proves the required split for these data.
  exact pathLength_split_adjacent_rows f xy z t l r hl hz hr

end PathLaws.DL

end
