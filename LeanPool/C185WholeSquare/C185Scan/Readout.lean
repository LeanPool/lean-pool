/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Scan.Boundary
public import LeanPool.C185WholeSquare.C185Scan.Words

/-! Two deterministic statistics of the original ternary observations:
the overlapping eight-collar scan and the retained full-block isolation
scan. No access to hidden heights is needed for either statistic. -/

@[expose] public section

noncomputable section
open C185Square C185Collar Finset MeasureTheory Set
namespace C185Scan

/-- The core length plus eight collar edges on each side. -/
abbrev winLen (L : ℕ) : ℕ := 8+L+8

/-- The observed window equals the word with its two blank collars. -/
def scanHit {N L : ℕ} (u : Cell L) (w : Edge N → Fin 3)
    (a : Start N (winLen L)) : Prop :=
  C185Collar.read N (winLen L) w a = pad 8 8 u

/-- The full block shows the word at its prescribed offset and is blank elsewhere. -/
def isoHit {N m L : ℕ} (u : Cell L) (w : Edge N → Fin 3)
    (p : Offset N m (winLen L)) : Prop :=
  readField N m w ((anchor N m).symm p.1) = padAt (p.2.val+8) u

/-- Count occurrences of the collared word over all overlapping starts. -/
def countScan {N L : ℕ} (u : Cell L) (w : Edge N → Fin 3) : ℕ := by
  classical exact ∑ a : Start N (winLen L), if scanHit u w a then 1 else 0

/-- Count occurrences of the isolated word over all retained block offsets. -/
def countIsolated {N m L : ℕ} (u : Cell L) (w : Edge N → Fin 3) : ℕ := by
  classical exact ∑ p : Offset N m (winLen L), if isoHit u w p then 1 else 0

theorem subread {N m L : ℕ} (H : winLen L ≤ m) (w : Edge N → Fin 3)
    (p : Offset N m (winLen L)) :
    C185Collar.read N (winLen L) w (embedStart N m (winLen L) H p) =
      slice p.2.val (show p.2.val+winLen L≤m by have := p.2.isLt; omega)
        (readField N m w ((anchor N m).symm p.1)) := by
  funext j
  exact good_read_is_subword _ _ _ H w p j

theorem iso_implies_scan {N m L : ℕ} (H : winLen L ≤ m) (u : Cell L)
    (w : Edge N → Fin 3) (p : Offset N m (winLen L)) (hh : isoHit u w p) :
    scanHit u w (embedStart N m (winLen L) H p) := by
  unfold isoHit at hh
  rw [scanHit,subread H w p,hh]
  rw [slice_padAt _ _ _ (by omega)]
  rw [show p.2.val + 8 - p.2.val = 8 by omega]
  rfl

/-- An isolated nonempty shape has a unique placement within the block.
Both endpoint letters really are nonzero; internal zeros are permitted. -/
theorem isolated_placement_unique {m L : ℕ} (H : winLen L ≤ m) (u : Cell L)
    (u0 : ∀ j : Fin L, j.val = 0 → u j ≠ 0)
    (hL : 0 < L) (d e : Fin (m+1-winLen L))
    (h : (padAt (n:=m) (d.val+8) u) = padAt (e.val+8) u) : d = e := by
  have dB : d.val+8 < m := by have := d.isLt; unfold winLen at *; omega
  have eB : e.val+8 < m := by have := e.isLt; unfold winLen at *; omega
  have hh (a b : Fin (m+1-winLen L)) (ab : a.val<b.val)
      (ha : a.val+8<m)
      (he : (padAt (n:=m) (a.val+8) u) = padAt (b.val+8) u) : False := by
    let j : Fin m := ⟨a.val+8,ha⟩
    have hv := congrFun he j
    rw [padAt_outside _ _ (Or.inl (show j.val < b.val+8 by dsimp [j]; omega))] at hv
    rw [padAt_inside _ _ (by dsimp [j]; omega) (by dsimp [j]; omega)] at hv
    exact u0 _ (by dsimp [j]; omega) hv
  apply Fin.ext
  rcases lt_trichotomy d.val e.val with g|g|g
  · exact False.elim (hh d e g dB h)
  · exact g
  · exact False.elim (hh e d g eB h.symm)

theorem start_partition_sum {N m L : ℕ} (H : L ≤ m) (f : Start N L → ℕ) :
    (∑ a, f a) = (∑ a ∈ bad N m L H, f a) + ∑ p : Offset N m L, f (embedStart N m L H p) := by
  rw [← Finset.sum_sdiff (Finset.subset_univ (good N m L H)) (f := f)]
  rw [good,Finset.sum_map]
  rfl

theorem mismatch_has_witness {N m L : ℕ} (H : winLen L ≤ m) (u : Cell L)
    (w : Edge N → Fin 3) (hn : countScan u w ≠ countIsolated (m := m) u w) :
    (∃ a ∈ bad N m (winLen L) H, scanHit u w a) ∨
      ∃ p : Offset N m (winLen L),
        scanHit u w (embedStart N m (winLen L) H p) ∧ ¬ isoHit u w p := by
  classical
  by_contra! hv
  apply hn
  unfold countScan countIsolated
  rw [start_partition_sum H]
  have hsum : (∑ a ∈ bad N m (winLen L) H, if scanHit u w a then 1 else 0) = (0:ℕ) := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [hv.1 i hi]
  rw [hsum,zero_add]
  apply Finset.sum_congr rfl
  intro p _
  have hiff : scanHit u w (embedStart N m (winLen L) H p) ↔ isoHit u w p :=
    ⟨hv.2 p,iso_implies_scan H u w p⟩
  simp only [hiff]

end C185Scan
