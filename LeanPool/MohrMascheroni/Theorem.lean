/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.MohrMascheroni.EuclideanField
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The theorem of Mohr and Mascheroni

`compassConstructible_iff`: ruler and compass construct no more points than the compass alone, from
any set of given points. The compass is the one that closes when it is lifted.

When two points `a ≠ b` are given, the similarity `w ↦ a + (b - a) w` turns the points constructed
with the compass into a set closed under the compass that contains `0` and `1`. This set is a
Euclidean field, so it contains the intersections of lines and circles. With fewer than two given
points nothing is constructed, with or without the ruler.

`compassConstructible_zero_one_iff` describes the points constructed from `0` and `1`: they are the
elements common to all the Euclidean subfields of `ℂ`.
-/

@[expose] public section

open Complex ComplexConjugate

namespace MohrMascheroni

variable {S : Set ℂ}

/-! ### The frame of two given points -/

/-- The coordinates, in the frame where `a` is `0` and `b` is `1`, of the points constructed with
the compass. -/
def frame (S : Set ℂ) (a b : ℂ) : Set ℂ := {w | CompassConstructible S (a + (b - a) * w)}

theorem dist_frame (a b w w' : ℂ) :
    dist (a + (b - a) * w) (a + (b - a) * w') = ‖b - a‖ * dist w w' := by
  rw [dist_eq, dist_eq, ← norm_mul]
  congr 1
  ring

theorem compassClosed_frame {a b : ℂ} (hab : a ≠ b) (ha : CompassConstructible S a)
    (hb : CompassConstructible S b) : CompassClosed (frame S a b) where
  zero_mem := by simpa [frame] using ha
  one_mem := by simpa [frame] using hb
  circle_mem hc hd he hc' hd' he' hne h h' := by
    refine CompassConstructible.rigid hc hd he hc' hd' he' (fun h0 ↦ hne ?_) ?_ ?_
    · exact mul_left_cancel₀ (sub_ne_zero.2 hab.symm) (add_left_cancel h0)
    · rw [dist_frame, dist_frame, h]
    · rw [dist_frame, dist_frame, h']

/-- The coordinate of a point in the frame. -/
theorem frame_coordinate {a b : ℂ} (hab : a ≠ b) (z : ℂ) :
    a + (b - a) * ((z - a) / (b - a)) = z := by
  rw [mul_div_cancel₀ _ (sub_ne_zero.2 hab.symm)]
  ring

theorem coordinate_mem_frame {a b z : ℂ} (hab : a ≠ b) :
    (z - a) / (b - a) ∈ frame S a b ↔ CompassConstructible S z := by
  rw [frame, Set.mem_ofPred_eq, frame_coordinate hab]

/-! ### Similarities and lines -/

theorem coordinate_mem_line {a b c d z : ℂ} (h : z ∈ line[ℝ, c, d]) :
    (z - a) / (b - a) ∈ line[ℝ, (c - a) / (b - a), (d - a) / (b - a)] := by
  obtain ⟨t, rfl⟩ := exists_real_of_mem_line h
  convert mem_line_of_real ((c - a) / (b - a)) ((d - a) / (b - a)) t using 1
  ring

theorem mem_line_of_coordinate_mem {a b c d z : ℂ} (hab : a ≠ b)
    (h : (z - a) / (b - a) ∈ line[ℝ, (c - a) / (b - a), (d - a) / (b - a)]) :
    z ∈ line[ℝ, c, d] := by
  obtain ⟨t, ht⟩ := exists_real_of_mem_line h
  convert mem_line_of_real c d t using 1
  have hu : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  field_simp at ht
  linear_combination ht

theorem coordinate_injective {a b : ℂ} (hab : a ≠ b) :
    Function.Injective fun z : ℂ ↦ (z - a) / (b - a) := by
  intro z w h
  exact sub_left_injective ((div_left_inj₀ (sub_ne_zero.2 hab.symm)).1 h)

theorem dist_coordinate (a b z w : ℂ) :
    dist ((z - a) / (b - a)) ((w - a) / (b - a)) = dist z w / ‖b - a‖ := by
  rw [dist_eq, dist_eq, ← norm_div]
  congr 1
  ring

/-! ### The theorem -/

/-- Two different given points are enough for the compass to replace the ruler. -/
theorem RulerCompassConstructible.compassConstructible_of_ne {a b z : ℂ} (hab : a ≠ b)
    (ha : CompassConstructible S a) (hb : CompassConstructible S b)
    (h : RulerCompassConstructible S z) : CompassConstructible S z := by
  have hK := compassClosed_frame hab ha hb
  have hF := hK.isEuclideanSubfield
  have hinj := coordinate_injective hab
  induction h with
  | given h => exact .given h
  | @lineLine p q r s z _ _ _ _ hpq hrs hne hz hz' hp hq hr hs =>
    rw [← coordinate_mem_frame hab] at hp hq hr hs ⊢
    refine hF.lineLine_mem hp hq hr hs (hinj.ne hpq) (hinj.ne hrs) (fun h0 ↦ hne ?_)
      (coordinate_mem_line hz) (coordinate_mem_line hz')
    have h1 (w : ℂ) (hw : w ∈ line[ℝ, r, s]) : w ∈ line[ℝ, p, q] :=
      mem_line_of_coordinate_mem hab (h0 ▸ coordinate_mem_line hw)
    have h2 (w : ℂ) (hw : w ∈ line[ℝ, p, q]) : w ∈ line[ℝ, r, s] :=
      mem_line_of_coordinate_mem hab (h0 ▸ coordinate_mem_line hw)
    exact le_antisymm h2 h1
  | lineCircle _ _ _ _ _ hpq _ hz hz' hp hq hr hs ht =>
    rw [← coordinate_mem_frame hab] at hp hq hr hs ht ⊢
    exact hF.lineCircle_mem hp hq hr hs ht (hinj.ne hpq) (coordinate_mem_line hz)
      (by rw [dist_coordinate, dist_coordinate, hz'])
  | circleCircle _ _ _ _ _ _ _ _ hne h h' hc hd he hc' hd' he' =>
    exact .rigid hc hd he hc' hd' he' hne h h'

/-- With at most one given point, ruler and compass construct nothing else. -/
theorem RulerCompassConstructible.mem_of_subsingleton {z : ℂ} (hS : S.Subsingleton)
    (h : RulerCompassConstructible S z) : z ∈ S := by
  induction h with
  | given h => exact h
  | lineLine _ _ _ _ hab _ _ _ _ ha hb _ _ => exact absurd (hS ha hb) hab
  | lineCircle _ _ _ _ _ hab _ _ _ ha hb _ _ _ => exact absurd (hS ha hb) hab
  | circleCircle _ _ _ _ _ _ hde _ _ _ _ _ hd he _ _ _ => exact absurd (hS hd he) hde

/-- **The theorem of Mohr and Mascheroni.** From any set of given points, the points that can be
constructed with the compass alone are those that can be constructed with ruler and compass. The
compass alone closes when it is lifted; the one used with the ruler may carry a distance. -/
theorem compassConstructible_iff {z : ℂ} :
    CompassConstructible S z ↔ RulerCompassConstructible S z := by
  refine ⟨CompassConstructible.rulerCompassConstructible, fun h ↦ ?_⟩
  by_cases hS : S.Subsingleton
  · exact .given (h.mem_of_subsingleton hS)
  · obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.1 hS
    exact h.compassConstructible_of_ne hab (.given ha) (.given hb)

/-! ### The points constructed from a unit segment -/

/-- The points constructed from points of a Euclidean subfield of `ℂ` belong to it. -/
theorem RulerCompassConstructible.mem_of_isEuclideanSubfield {F : Subfield ℂ}
    (hF : IsEuclideanSubfield F) (hS : S ⊆ F) {z : ℂ} (h : RulerCompassConstructible S z) :
    z ∈ F := by
  induction h with
  | given h => exact hS h
  | lineLine _ _ _ _ hab hcd hne hz hz' ha hb hc hd =>
    exact hF.lineLine_mem ha hb hc hd hab hcd hne hz hz'
  | lineCircle _ _ _ _ _ hab _ hz hz' ha hb hc hd he =>
    exact hF.lineCircle_mem ha hb hc hd he hab hz hz'
  | circleCircle _ _ _ _ _ _ _ _ hne h h' hc hd he hc' hd' he' =>
    exact hF.circleCircle_mem hc hd he hc' hd' he' hne h h'

/-- The points constructed with the compass from a set that contains `0` and `1` are closed under
the compass. -/
theorem compassClosed_setOf (h0 : 0 ∈ S) (h1 : 1 ∈ S) :
    CompassClosed {z | CompassConstructible S z} where
  zero_mem := .given h0
  one_mem := .given h1
  circle_mem hc hd he hc' hd' he' hne h h' := .rigid hc hd he hc' hd' he' hne h h'

/-- **The points constructed with the compass alone from `0` and `1`** are the complex numbers that
belong to every subfield of `ℂ` containing `i`, the conjugates of its elements and the square roots
of its nonnegative real elements. -/
theorem compassConstructible_zero_one_iff {z : ℂ} :
    CompassConstructible {0, 1} z ↔ ∀ F : Subfield ℂ, IsEuclideanSubfield F → z ∈ F := by
  constructor
  · intro h F hF
    refine h.rulerCompassConstructible.mem_of_isEuclideanSubfield hF ?_
    rintro w (rfl | rfl)
    · exact F.zero_mem
    · exact F.one_mem
  · intro h
    have hK : CompassClosed {z | CompassConstructible ({0, 1} : Set ℂ) z} :=
      compassClosed_setOf (by simp) (by simp)
    exact h _ hK.isEuclideanSubfield

/-! ### Constructions that follow -/

/-- The point that divides a constructed segment in the ratio of a rational number, and in
particular its midpoint, is constructed with the compass alone. -/
theorem CompassConstructible.lineMap_ratCast {a b : ℂ} (ha : CompassConstructible S a)
    (hb : CompassConstructible S b) (q : ℚ) : CompassConstructible S (a + (b - a) * q) := by
  by_cases hab : a = b
  · simpa [hab] using hb
  exact SubfieldClass.ratCast_mem (compassClosed_frame hab ha hb).subfield q

theorem CompassConstructible.midpoint {a b : ℂ} (ha : CompassConstructible S a)
    (hb : CompassConstructible S b) : CompassConstructible S (_root_.midpoint ℝ a b) := by
  convert ha.lineMap_ratCast hb (1 / 2) using 1
  rw [midpoint_eq_smul_add, invOf_eq_inv, real_smul]
  push_cast
  ring

end MohrMascheroni
