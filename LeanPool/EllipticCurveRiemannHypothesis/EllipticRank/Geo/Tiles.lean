/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Assign

/-! # Tile centres and keep regions -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

namespace Rise
open scoped Stage Shape
variable {p : Stage} (r : Rise p)

open Apex Housing

open scoped Classical in
/-- z-grid translation parameter. -/
abbrev Design (p : Stage) := Pad p.e.d p.samples

open scoped Classical in
/-- The knot of swing size at the design value `σ i`. -/
def shift (σ : Design p) (i) := knot p.swing (σ i)

open scoped Classical in
/-- The shift of coordinate `i` plus the knot of zone size at `k`. -/
def zmid (σ : Design p) (i : Fin p.e.d) (k : Fin p.K) :=
  shift σ i + knot r.zone k

open scoped Classical in
/-- The knot of field size at time `t`. -/
def ymid (t : Fin r.T) := knot r.field t

open scoped Classical in
/-- x interval center computed from main state and z index. Normalized
coordinates have x = z+y for momentum addition, with a sign flip on y
(fuel) and with centers appropriately subtracted; here this relation
holds exactly for tile centers. -/
def xmid (σ : Design p) (i : Fin p.e.d) (s : ℕ) (k : Fin p.K) :=
  r.zmid σ i k + r.ymid (r.send i s k)

open scoped Classical in
/-- The `z` centre `zmid` at the letter `j i`. -/
def cz (σ : Design p) (j : RID p) (i : Fin p.e.d) := r.zmid σ i (j i)
open scoped Classical in
/-- The `y` centre `ymid` at the letter `u i`. -/
def cy (u : r.YID) (i : Fin p.e.d) := r.ymid (u i)
open scoped Classical in
/-- The `x` centre `xmid` at the state of pass `a` and letter `j i`. -/
def cx (σ : Design p) (a : r.Pass) (j : RID p) (i : Fin p.e.d) :=
  r.xmid σ i (r.state a j i) (j i)

open scoped Classical in
/-- The condition that `x` lies within `w / 2` of `c` in every coordinate. -/
def Inside (w : ℝ) (c x : Fin p.e.d → ℝ) :=
  ∀ i, |x i - c i| ≤ w/2

open scoped Classical in
/-- Retention: in some x tile for this bypass. -/
def keepX (σ : Design p) (a : r.Pass) (x : Fin p.e.d → ℝ) :=
  ∃ j, Inside r.side (r.cx σ a j) x

open scoped Classical in
/-- The condition that `z` lies inside the zone box centred at the shift of `σ`. -/
def keepZ (σ : Design p) (z : Fin p.e.d → ℝ) :=
  Inside r.zone (shift σ) z

variable {σ : Design p} {a : r.Pass} {j j' : RID p} {i : Fin p.e.d} {k l : Fin p.K}

open scoped Classical in
theorem cx_eq : r.cx σ a j i = r.cz σ j i + r.cy (r.assign a j) i := rfl

open scoped Classical in
theorem zone_bound (σ : Design p) (i) :
    |shift σ i| + r.zone/2 ≤ r.h/2 := by
  have h : |shift σ i| ≤ p.swing/2 := knot_bound (by grows) _
  cash only [h,r.h_rule,p.cut_pos] unfold [Stage.swing,zone,Stage.band]

open scoped Classical in
theorem zmid_bound (σ i k) : |r.zmid σ i k| + r.row/2 ≤ r.h/2 := by
  cash only [r.zone_bound σ i, abs_knot_add (w := r.zone) (by grows) k]
    unfold [row,zmid]

open scoped Classical in
theorem ymid_field (t) : |r.ymid t| + r.span/2 ≤ r.field/2 := by
  rw [← r.field_div]
  exact abs_knot_add (by grows) _

open scoped Classical in
theorem ymid_bound (t) : |r.ymid t| + r.span/2 ≤ (1-p.cut)*r.u/2 :=
  (r.ymid_field t).trans (by gcongr; exact r.field_width.2)

open scoped Classical in
theorem xmid_bound (σ i s k) : |r.xmid σ i s k| + r.side/2 ≤ 1/2 := by
  cash only [r.zmid_bound σ i k, r.ymid_bound (r.send i s k), r.row_split,
    p.cut_pos, r.u_pos, show 0 < r.span by grows] unfold [xmid,h]

open scoped Classical in
theorem cz_bound (σ j i) : |r.cz σ j i| + r.row/2 ≤ r.h/2 := r.zmid_bound ..

open scoped Classical in
theorem cy_bound (u i) : |r.cy u i| + r.span/2 ≤ (1-p.cut)*r.u/2 := r.ymid_bound ..

open scoped Classical in
theorem cx_bound (σ a j i) : |r.cx σ a j i| + r.side/2 ≤ 1/2 := r.xmid_bound ..

open scoped Classical in
theorem xmid_gap (σ i s) (lt : k < l) :
    r.xmid σ i s k + r.side < r.xmid σ i s l := by
  have y : r.ymid (r.send i s k) ≤ r.ymid (r.send i s l) :=
    knot_mono (by grows) (r.send_mono i s lt.le)
  have z : r.zmid σ i k + r.row ≤ r.zmid σ i l := by
    rw [zmid,zmid,add_assoc]
    exact add_le_add le_rfl (knot_gap (by grows) lt)
  cash only [y,z,r.row_split,show 0 < r.span by grows] unfold [xmid]

open scoped Classical in
theorem xmid_unique {x : ℝ} {s}
    (h : |x - r.xmid σ i s k| ≤ r.side / 2)
    (g : |x - r.xmid σ i s l| ≤ r.side / 2) : k = l := by
  rcases lt_trichotomy k l with lt|eq|lt
  · cash only [h,g,r.xmid_gap σ i s lt]
  · exact eq
  · cash only [h,g,r.xmid_gap σ i s lt]

open scoped Classical in
/-- x tiles disjoint within a bypass. -/
theorem cx_unique {x}
    (h : Inside r.side (r.cx σ a j) x)
    (g : Inside r.side (r.cx σ a j') x) : j = j' := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    refine r.xmid_unique (h i) ?_
    rw [r.state_prefix a i.isLt.le ih]
    exact g i

open scoped Classical in
/-- Retention on z is a whole cube. -/
theorem keepZ_iff {z} :
    r.keepZ σ z ↔ ∃ j, Inside r.row (r.cz σ j) z := by
  constructor
  · intro h
    choose j hj using fun i => knot_cover (by grows) (NeZero.pos p.K) (h i)
    exact ⟨j, fun i => by rw [cz,zmid, ← sub_sub]; exact hj i⟩
  · rintro ⟨j,h⟩ i
    cash only [h i,abs_knot_add (w := r.zone) (by grows) (j i)] unfold [row,cz,zmid]

open scoped Classical in
theorem ymid_track {s} (hs : s < r.width i) (k) :
    |r.ymid (r.send i s k) - knot r.field k| ≤ 4*(r.field/p.K) := by
  let t := r.send i s k
  have e : r.ymid (r.send i s k) - knot r.field k =
      ((r.rate * t.val - k.val) + (r.rate-1)/2) * (r.field/p.K) := by
    change knot r.field t - _ = _
    unfold knot rate
    field_simp [show (p.K : ℝ) ≠ 0 by grows, show (r.T : ℝ) ≠ 0 by grows]
    ring
  rw [e,abs_mul,abs_of_nonneg (by grows : 0 ≤ r.field/(p.K:ℝ))]
  apply mul_le_mul_of_nonneg_right _ (by grows)
  have : |r.rate*t.val-k.val| ≤ 2 := r.track hs k
  cash only [this,r.rate_rule]

open scoped Classical in
/-- x centers very near regular grid. -/
theorem cx_track (σ a j i) :
    |r.cx σ a j i - shift σ i - knot p.band (j i)| ≤ 1/(p.A:ℝ)^495 := by
  have y := r.ymid_track (i := i) (r.state_ok a j i) (j i)
  have d : |knot r.zone (j i) + knot r.field (j i) - knot p.band (j i)| ≤ r.span := by
    have e : knot r.zone (j i) + knot r.field (j i) - knot p.band (j i) =
        (r.zone + r.field - p.band) * knot 1 (j i) := by
      unfold knot; ring
    rw [e, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _)
        ((knot_bound zero_lt_one _).trans (by norm_num))).trans
      (by cash only [r.field_width.1] unfold [zone,h])
  have : r.span + 4*(r.field/p.K) ≤ 1/(p.A:ℝ)^495 := by grows
  cash only [d,y,this] unfold [cx,xmid,zmid]

open scoped Classical in
theorem cx_shift (σ a j i) :
    r.cx σ a j i = shift σ i + (knot r.zone (j i) + r.cy (r.assign a j) i) := by
  rw [r.cx_eq,cz,zmid,add_assoc]

end Rise
end OAI.NumberTheory.EllipticRank.Geo
