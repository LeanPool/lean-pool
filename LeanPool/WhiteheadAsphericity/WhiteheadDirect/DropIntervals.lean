/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ShortDisks

/-!
# Removing constant intervals from an attaching map

Choose a retained occurrence covering the new time, including either
endpoint. Its old time has the same image as the given parameter.
Constancy on fibres accounts for all intervening erased intervals.
-/

@[expose] public section

open OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
open Model.Polygon

/-- Compatibility at retained intervals and constancy on erased intervals
give compatibility at every parameter of the original path. -/
theorem dropIntervals {R X : Type*} (l : List R) (keep : R → Bool)
    (hne : l.filter keep ≠ []) (g : C(I, I)) (hm : Monotone g) (_h0 : g 0 = 0) (_h1 : g 1 = 1)
    (scale : ∀ (u : List R) (p : R) (v : List R), l = u ++ p :: v → ∀ s t : I,
      (s : ℝ) * (l.length : ℝ) = (v.length : ℝ) + (t : ℝ) →
      (g s : ℝ) * ((l.filter keep).length : ℝ) =
        ((v.filter keep).length : ℝ) + (if keep p then (t : ℝ) else 0))
    (f d : I → X)
    (erased : ∀ (a : R) (u v : List R), l = u ++ a :: v → keep a = false → ∀ s t : I,
      (v.length : ℝ) ≤ (s : ℝ) * l.length → (s : ℝ) * l.length ≤ (v.length : ℝ) + 1 →
      (v.length : ℝ) ≤ (t : ℝ) * l.length → (t : ℝ) * l.length ≤ (v.length : ℝ) + 1 →
      f s = f t)
    (retained : ∀ (a : R) (u v : List R), l = u ++ a :: v → keep a = true → ∀ t s r : I,
      (s : ℝ) * (l.length : ℝ) = (v.length : ℝ) + (t : ℝ) →
      (r : ℝ) * ((l.filter keep).length : ℝ) = ((v.filter keep).length : ℝ) + (t : ℝ) →
      f s = d r) (s : I) : f s = d (g s) := by
  have old : l ≠ [] := by rintro rfl; exact hne rfl
  have pos : 0 < ((l.filter keep).length : ℝ) := Nat.cast_pos.mpr (List.length_pos_iff.mpr hne)
  obtain ⟨a, u, v, t, word, ht⟩ := divide _ hne _ (mul_nonneg (g s).property.1 pos.le)
    (mul_le_of_le_one_left pos.le (g s).property.2)
  obtain ⟨ha, x, y, hx, hy⟩ := filter_split keep l a u v word
  obtain ⟨r, hr⟩ := time_exists l x a y hx t
  have hs : (g s : ℝ) * ((l.filter keep).length : ℝ) =
      ((y.filter keep).length : ℝ) + (t : ℝ) := by rw [hy]; exact ht
  have he := scale x a y hx r t hr
  rw [ite_eq_left ha] at he
  have same : g s = g r := Subtype.ext (mul_right_cancel₀ pos.ne' (hs.trans he.symm))
  exact (pause_fibres l old keep g hm (fun p u v w t s => scale u p v w s t)
    f erased s r same).trans (retained a x y hx ha t r (g s) hr hs)

/-- Agreement on the bottom side extends to the rim of the characteristic
square when each of the other sides has the value at the lower left corner. -/
theorem dropRim {X : Type*} (g : C(I, I)) (h0 : g 0 = 0) (h1 : g 1 = 1)
    (f d : Disk 2 → X)
    (bottom : ∀ s, f (Rose.square s 0) = d (Rose.square (g s) 0))
    (sidesF : ∀ u v, u = 0 ∨ u = 1 ∨ v = 1 → f (Rose.square u v) = f (Rose.square 0 0))
    (sidesD : ∀ u v, u = 0 ∨ u = 1 ∨ v = 1 → d (Rose.square u v) = d (Rose.square 0 0))
    (z : Disk 2) (hz : ‖z.val‖ = 1) : f z = d (Pause.phi g z) := by
  rcases Rose.boundary_square z hz with h|h
  · rw [← Rose.square_uv z, h, Pause.bottom, bottom]
  · rw [← Rose.square_uv z, Pause.sides g h0 h1 _ _ h, sidesF _ _ h, sidesD _ _ h, bottom, h0]

end WhiteheadDirect
