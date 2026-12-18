/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Polygon
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ReadIntervals

/-!
# Numbered target from parametrized loops

The subdivision of every boundary loop gives both the identity in
the fundamental group and the pointwise incidence required to form
target subcomplexes. Nonemptiness of each word follows from the model.
-/
@[expose] public section

open Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model
universe u

/-- Realize the ordered occurrence lists as the prescribed attaching paths of the target. -/
def intervalTarget (n : Model.{u}) (w : Fin n.faces → List (Fin n.positions))
    (nodup : ∀ j, (w j).Nodup) (mem : ∀ j p, p ∈ w j ↔ n.X.owner p = j)
    (disks : Attachment n.tgt.carrier (Fin n.faces) 2)
    (pt : disks.lower) (b : Rose.Bouquet (Fin n.letters) pt)
    (loop : Fin n.faces → Path pt pt)
    (bottom : ∀ j t, disks.chart j (Rose.square t 0) = (loop j t).val)
    (sides : ∀ j s t, s = 0 ∨ s = 1 ∨ t = 1 → disks.chart j (Rose.square s t) = pt.val)
    (atPos : ∀ j p u v, w j = u ++ p :: v → ∀ t s : I,
      (s : ℝ) * ((w j).length : ℝ) = (v.length : ℝ) + (t : ℝ) →
      loop j s = b.edge (n.X.letter (n.W.start p))
        (if (n.X.direction (n.W.start p)).2 then t else unitInterval.symm t))
    (ambient : Ambient.{u} (fun j => readWord n.X ((w j).map n.W.start))) :
    TargetData n := by
  have ne (j : Fin n.faces) : w j ≠ [] := by
    obtain ⟨p, hp⟩ := n.W.nonempty j
    exact List.ne_nil_of_mem ((mem j p).mpr hp)
  refine ⟨w, mem, nodup, disks, ⟨pt, b, loop, ?_, bottom, sides⟩, ?_, ambient⟩
  · intro j
    exact Rose.read_signed_intervals n.X (w j) (ne j) n.W.start b (loop j) (atPos j)
  · intro j s
    have hn : 0 ≤ ((w j).length : ℝ) := Nat.cast_nonneg _
    obtain ⟨p, u, v, t, word, time⟩ := Polygon.divide _ (ne j) _ (mul_nonneg s.property.1 hn)
      (mul_le_of_le_one_left hn s.property.2)
    exact .inr ⟨p, by simp [word], _, (atPos j p u v word t s time).symm⟩

end WhiteheadDirect.Model
