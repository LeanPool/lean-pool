/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ShortIntervals
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PauseTime
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PauseFibres
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Pause

/-!
# Simultaneously shortening the disk downstairs and all its copies

One and the same map of the parameter square removes the deleted intervals
for a whole family of source disks. Its surjectivity makes the new square
commute at every point. All retained occurrences occupy equal intervals,
with their original orientations and endpoint identifications.
-/
@[expose] public section

open Set Topology CyclicTowers.Topology OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

variable {m : Model.{u}} (P : Polygon m) (F : Finset (Fin m.faces))
    (L : Finset (Fin m.letters)) (h : Supported m.X F L) (j : Fin m.faces) (hj : j ∉ F)

/-- Compatible source and target disk parametrizations for a shortened boundary word. -/
structure ShortDisk where
  /-- The continuous rescaling of the boundary parameter for the shortened word. -/
  time : C(I, I)
  mono : Monotone time
  zero : time 0 = 0
  one : time 1 = 1
  /-- The shortened source characteristic disk for each copy of the word. -/
  lift : Fin (m.X.k j) → C(Disk 2, (P.sourceStage F L h).carrier)
  /-- The shortened target characteristic disk. -/
  base : C(Disk 2, (P.targetStage F L h).carrier)
  above : ∀ k z, lift k (Pause.phi time z) = P.before F L h j hj k z
  below : ∀ z, base (Pause.phi time z) =
    chart (P.targetStage F L h) (P.newFaces F L h ⟨j, hj⟩) z
  scale : ∀ u p v, P.tgt.positions j = u ++ p :: v → ∀ s t : I,
    (s : ℝ) * ((P.tgt.positions j).length : ℝ) = (v.length : ℝ) + (t : ℝ) →
    (time s : ℝ) * (((P.tgt.positions j).filter (keepPos m L)).length : ℝ) =
      ((v.filter (keepPos m L)).length : ℝ) + (if keepPos m L p then (t : ℝ) else 0)

include hj in
theorem shorten_disk (short : Deletion.shorten m.X L (P.tgt.presented.words j) ≠ []) :
    Nonempty (P.ShortDisk F L h j hj) := by
  have ne := P.filtered_ne L j short
  have old : P.tgt.positions j ≠ [] := fun eq => ne (by rw [eq, List.filter_nil])
  obtain ⟨g, hm, h0, h1, formula⟩ := pauseTime _ _ ne
  have all (k : Fin (m.X.k j)) :
      ∃ d : C(Disk 2, (P.sourceStage F L h).carrier),
        d.comp (Pause.phi g) = P.before F L h j hj k := by
    refine (Pause.descend g hm h0 h1 _ ?_).exists
    exact pause_fibres _ old (keepPos m L) g hm
      (fun p u v word t s => formula u p v word s t)
      (fun s => P.before F L h j hj k (Rose.square s 0))
      (P.erased_interval F L h j hj k)
  choose d hd using all
  let k₀ : Fin (m.X.k j) := ⟨0, m.pos j⟩
  refine ⟨⟨g, hm, h0, h1, d, (P.quotientMap F L h).comp (d k₀),
    fun k z => DFunLike.congr_fun (hd k) z, ?_, formula⟩⟩
  intro z
  exact (congrArg (P.quotientMap F L h) (DFunLike.congr_fun (hd k₀) z)).trans
    (P.maps_chart F L h ⟨j, k₀⟩ hj z)

theorem filter_split {α : Type*} (f : α → Bool) (l : List α) (a : α) (u v : List α)
    (he : l.filter f = u ++ a :: v) :
    f a = true ∧ ∃ x y, l = x ++ a :: y ∧ y.filter f = v := by
  induction l generalizing u with
  | nil => simp at he
  | cons b l ih =>
    cases h : f b with
    | false =>
      rw [List.filter_cons, h] at he
      obtain ⟨ha, x, y, hx, hy⟩ := ih u he
      exact ⟨ha, b :: x, y, congrArg (List.cons b) hx, hy⟩
    | true =>
      rw [List.filter_cons, h] at he
      cases u with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj he
        exact ⟨h, [], l, rfl, rfl⟩
      | cons c u =>
        obtain ⟨ha, x, y, hx, hy⟩ := ih u (List.cons.inj he).2
        exact ⟨ha, b :: x, y, congrArg (List.cons b) hx, hy⟩

namespace ShortDisk
variable {P F L h j hj} (D : P.ShortDisk F L h j hj)

theorem maps (k : Fin (m.X.k j)) (z : Disk 2) :
    P.quotientMap F L h (D.lift k z) = D.base z := by
  obtain ⟨w, rfl⟩ := Pause.surjective D.time D.zero D.one z
  rw [D.above, D.below]
  exact P.maps_chart F L h ⟨j, k⟩ hj w

theorem sides (k : Fin (m.X.k j)) (s t : I) (hs : s = 0 ∨ s = 1 ∨ t = 1) :
    D.lift k (Rose.square s t) = D.lift k (Rose.square 0 0) := by
  rw [← Pause.sides D.time D.zero D.one s t hs,
    ← Pause.sides D.time D.zero D.one 0 0 (.inl rfl), D.above, D.above]
  exact P.quotient_sides F L h ⟨j, k⟩ hj s t hs

theorem bottom (k : Fin (m.X.k j)) (p : Fin m.positions) (u v : List (Fin m.positions))
    (word : (P.tgt.positions j).filter (keepPos m L) = u ++ p :: v) (t s : I)
    (time : (s : ℝ) * (((P.tgt.positions j).filter (keepPos m L)).length : ℝ) =
      (v.length : ℝ) + (t : ℝ)) :
    D.lift k (Rose.square s 0) =
      P.sourceProj F L h (m.walk P.src.edge (m.disks.endAt p k.val) t) := by
  obtain ⟨hp, x, y, old, tail⟩ := filter_split _ _ _ _ _ word
  obtain ⟨r, hr⟩ := time_exists _ _ _ _ old t
  have eq := D.scale x p y old r t hr
  rw [tail, ite_eq_left hp] at eq
  have pos : 0 < (((P.tgt.positions j).filter (keepPos m L)).length : ℝ) := by
    rw [word]
    exact Nat.cast_pos.mpr (List.length_pos_iff.mpr (by simp))
  have hs : s = D.time r := Subtype.ext (mul_right_cancel₀ pos.ne' (time.trans eq.symm))
  have mem : m.X.letter (m.W.start p) ∉ L := by simpa [keepPos] using hp
  rw [hs, ← Pause.bottom, D.above]
  have val := P.quotient_bottom F L h j hj k p x y old t r hr
  rw [ite_eq_right mem] at val
  exact val

theorem reads (p : Fin m.positions) (u v : List (Fin m.positions))
    (word : (P.tgt.positions j).filter (keepPos m L) = u ++ p :: v) (t s : I)
    (time : (s : ℝ) * (((P.tgt.positions j).filter (keepPos m L)).length : ℝ) =
      (v.length : ℝ) + (t : ℝ)) :
    D.base (Rose.square s 0) = P.targetProj F L h (P.src.label (m.W.start p) t) := by
  let k : Fin (m.X.k j) := ⟨0, m.pos j⟩
  have hp := List.mem_filter.mp (show p ∈ (P.tgt.positions j).filter (keepPos m L)
    from by simp [word])
  have own := (P.tgt.owner j p).mp hp.1
  rw [← D.maps k, D.bottom k p u v word t s time]
  refine (DFunLike.congr_fun (P.quotient_commutes F L h) _).symm.trans ?_
  apply congrArg (P.targetProj F L h)
  rw [P.src.reads, m.disks.labels p k.val (by rw [own]; exact k.isLt)]

end ShortDisk
end WhiteheadDirect.Model.Polygon
