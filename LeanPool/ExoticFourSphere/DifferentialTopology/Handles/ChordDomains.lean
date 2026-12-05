/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.DifferentialTopology.Handles.PathValues

/-!
# Handles: Chord Domains
-/

namespace ExoticFourSphere

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
noncomputable section
namespace DifferentialTopology.Handles

/-- Abbreviation for `ℝ × ℝ`. -/
abbrev coordinatePlane := ℝ × ℝ

/-- Data for interval consisting of `lowerEndpoint`, `upperEndpoint`, `lt`. -/
structure Interval where
 /-- Lower endpoint of `Interval`, of type `ℝ`. -/
 lowerEndpoint : ℝ
 /-- Upper endpoint of `Interval`, of type `ℝ`. -/
 upperEndpoint : ℝ
 lt : lowerEndpoint < upperEndpoint

namespace Interval
/-- Abbreviation for `Icc c.lowerEndpoint c.upperEndpoint`. -/
abbrev closed (c : Interval) := Icc c.lowerEndpoint c.upperEndpoint
/-- Abbreviation for `Ioo c.lowerEndpoint c.upperEndpoint`. -/
abbrev interior (c : Interval) := Ioo c.lowerEndpoint c.upperEndpoint
/-- The parametrize is `(1 - t.val)*c.lowerEndpoint + t.val*c.upperEndpoint`. -/
def parametrize (c : Interval) (t : timeParameter) :=
  (1 - t.val)*c.lowerEndpoint + t.val*c.upperEndpoint

variable {q c d : Interval}

lemma left_mem (q : Interval) : q.lowerEndpoint ∈ q.closed := left_mem_Icc.2 q.lt.le
lemma right_mem (q : Interval) : q.upperEndpoint ∈ q.closed := right_mem_Icc.2 q.lt.le

@[simp] lemma walk0 (q : Interval) : q.parametrize 0 = q.lowerEndpoint := by simp[parametrize]
@[simp] lemma walk1 (q : Interval) : q.parametrize 1 = q.upperEndpoint := by simp[parametrize]
@[fun_prop] lemma parametrize_c (q : Interval) : Continuous q.parametrize
  := by unfold parametrize; fun_prop
lemma closed_parametrize (q : Interval) (t : timeParameter) : q.parametrize t ∈ q.closed :=
 convex_Icc _ _ (𝕜 := ℝ) q.left_mem q.right_mem (sub_nonneg.mpr t.prop.2) t.prop.1 (by ring)

/-- The subdivision with `seam`, `left`, `right`. -/
structure Subdivision (q c d : Interval) : Prop where
 seam : c.upperEndpoint = d.lowerEndpoint
 left : q.lowerEndpoint = c.lowerEndpoint
 right : q.upperEndpoint = d.upperEndpoint

lemma Subdivision.paths (h : Subdivision q c d) :
    ∃ r, q.parametrize ∘ intervalSegment 0 r = c.parametrize ∧ q.parametrize ∘ intervalSegment r
      1 = d.parametrize := by
  have a := c.lt
  have b := d.lt
  rw [←h.left] at a
  rw [←h.right,←h.seam] at b
  have p := sub_pos.mpr q.lt
  refine ⟨⟨(c.upperEndpoint - q.lowerEndpoint)/(q.upperEndpoint - q.lowerEndpoint), ⟨by positivity,
    (div_le_one p).mpr (by linarith)⟩⟩,?_,?_⟩ <;>
    ext <;> simp [parametrize, intervalSegment,←h.right,←h.left,←h.seam] <;>
    field_simp <;> ring

lemma Subdivision.left_subset (h : Subdivision q c d) : c.closed ⊆ q.closed :=
 Icc_subset_Icc h.left.le (le_of_lt (h.right.symm ▸ h.seam.symm ▸ d.lt))
lemma Subdivision.right_subset (h : Subdivision q c d) : d.closed ⊆ q.closed :=
 Icc_subset_Icc (le_of_lt (h.left.symm ▸ h.seam ▸ c.lt)) h.right.symm.le

/-- Lower defined by `⟨q.lowerEndpoint, t, h.1⟩`. -/
def lower {t} (h : t ∈ q.interior) : Interval := ⟨q.lowerEndpoint, t, h.1⟩
/-- Upper defined by `⟨t, q.upperEndpoint, h.2⟩`. -/
def upper {t} (h : t ∈ q.interior) : Interval := ⟨t, q.upperEndpoint, h.2⟩
lemma span {t} (h : t ∈ q.interior) : Subdivision q (lower h) (upper h) := ⟨rfl, rfl, rfl⟩

end Interval

/-- Rectangle defined by `x.closed ×ˢ y.closed`. -/
def rectangle (x y : Interval) := x.closed ×ˢ y.closed
/-- Open rectangle defined by `x.interior ×ˢ y.interior`. -/
def openRectangle (x y : Interval) := x.interior ×ˢ y.interior

/-- Lower left defined by `(x.lowerEndpoint, y.lowerEndpoint)`. -/
def lowerLeft (x y : Interval) : coordinatePlane := (x.lowerEndpoint, y.lowerEndpoint)
/-- Sends `t` to `(x.parametrize t, a)`. -/
def horizontalPath (x : Interval) (a : ℝ) := fun t => (x.parametrize t, a)
/-- Sends `t` to `(a, x.parametrize t)`. -/
def verticalPath (x : Interval) (a : ℝ) := fun t => (a, x.parametrize t)

/-- The admissible boundary with `bottom`, `right`, `top`, `left`. -/
structure AdmissibleBoundary (U : Set coordinatePlane) (x y : Interval) : Prop where
   bottom : ContinuousInto (horizontalPath x y.lowerEndpoint) U
   right : ContinuousInto (verticalPath y x.upperEndpoint) U
   top : ContinuousInto (horizontalPath x y.upperEndpoint) U
   left : ContinuousInto (verticalPath y x.lowerEndpoint) U

variable {x y p q : Interval}
variable {U : Set coordinatePlane} {G : Type} [Group G] {H : (timeParameter → coordinatePlane) → G}

/-- Multiply the path transports around the four sides of the rectangle in order. -/
def boundaryTransport (H : (timeParameter → coordinatePlane) → G) (x y : Interval) :=
   H (horizontalPath x y.lowerEndpoint) * H (verticalPath y x.upperEndpoint)
     * (H (horizontalPath x y.upperEndpoint))⁻¹ * (H (verticalPath y x.lowerEndpoint))⁻¹

lemma AdmissibleBoundary.base (h : AdmissibleBoundary U x y) : lowerLeft x y ∈ U := by
   simpa[horizontalPath, lowerLeft] using h.bottom.mapsInto 0

lemma AdmissibleBoundary.boundaryTransport_mem (h : IsPathTransport U H)
    (i : AdmissibleBoundary U x y) :
   boundaryTransport H x y ∈ transportValues U H (lowerLeft x y) (lowerLeft x y) := by
 let a := i.bottom.leads (H := H)
 let b := i.right.leads (H := H)
 let c := h.inv_mem i.top.leads
 let d := h.inv_mem i.left.leads
 simp only [horizontalPath, verticalPath, Interval.walk0, Interval.walk1] at a b c d
 exact h.chain (h.chain (h.chain a b) c) d

lemma IsPathTransport.boundaryTransport_eq_one (h : IsPathTransport U H) (v : rectangle x y ⊆ U) :
   boundaryTransport H x y = 1 := by
   have k := h.squareLaw (show ContinuousInto (fun z => (x.parametrize z.1,
     y.parametrize z.2)) U from
         ⟨by fun_prop, fun z => v ⟨x.closed_parametrize _, y.closed_parametrize _⟩⟩)
   simp only [Interval.walk0, Interval.walk1] at k
   change H (horizontalPath x y.lowerEndpoint) * H (verticalPath y x.upperEndpoint)
     = H (verticalPath y x.lowerEndpoint)*H (horizontalPath x y.upperEndpoint) at k
   unfold Handles.boundaryTransport
   rw [k]
   group

lemma IsPathTransport.horizontal_comp (h : IsPathTransport U H) {t} (v : x.Subdivision p q)
    (i : ContinuousInto (Handles.horizontalPath x t) U) :
    H (Handles.horizontalPath x t) = H (Handles.horizontalPath p t)
      * H (Handles.horizontalPath q t) := by
   obtain ⟨r, c, d⟩ := v.paths
   have w := h.pieces i 0 r 1
   simp only [show intervalSegment 0 1 = id from funext intervalSegment_unit, comp_id] at w
   unfold Handles.horizontalPath at *
   rw[←c,←d]; exact w.symm

lemma IsPathTransport.vertical_comp (h : IsPathTransport U H) {t} (v : x.Subdivision p q)
    (i : ContinuousInto (Handles.verticalPath x t) U) :
    H (Handles.verticalPath x t) = H (Handles.verticalPath p t) * H (Handles.verticalPath q t) := by
   obtain ⟨r, c, d⟩ := v.paths
   have w := h.pieces i 0 r 1
   simp only [show intervalSegment 0 1 = id from funext intervalSegment_unit, comp_id] at w
   unfold Handles.verticalPath at *
   rw [←c,←d]; exact w.symm

lemma AdmissibleBoundary.split_vertical (h : IsPathTransport U H) (v : x.Subdivision p q)
    (i : AdmissibleBoundary U x y) :
   boundaryTransport H x y = ((H (horizontalPath p y.lowerEndpoint)) ◁ₘ boundaryTransport H q y)
     * boundaryTransport H p y := by
 unfold boundaryTransport
 rw[h.horizontal_comp v i.bottom, h.horizontal_comp v i.top, v.left, v.seam, v.right,
   MulAut.conj_apply]
 group

lemma AdmissibleBoundary.split_horizontal (h : IsPathTransport U H) (v : y.Subdivision p q)
    (i : AdmissibleBoundary U x y) :
   boundaryTransport H x y = boundaryTransport H x p * ((H (verticalPath p x.lowerEndpoint)) ◁ₘ
     boundaryTransport H x q) := by
 unfold boundaryTransport
 rw[h.vertical_comp v i.left, h.vertical_comp v i.right, v.left, v.seam, v.right, MulAut.conj_apply]
 group

end DifferentialTopology.Handles

end

end

end ExoticFourSphere
