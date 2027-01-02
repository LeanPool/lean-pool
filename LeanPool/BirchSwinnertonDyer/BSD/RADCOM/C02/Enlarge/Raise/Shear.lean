/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Enlarge.Algebra
import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Escape

/-!
# Shear distance identity

If x,y are capped and t is high relative to u, then
the shear of x,y and the stack of inf and sup have
equal distances to t,u stacked.

Also a general area-metric distance comparison.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge.Raise

open OAI.NumberTheory.HeckeWeil G AR Mark Web Lat Loose Filter
open scoped Topology

open scoped Classical in
/-- Compare via calls in each direction. -/
lemma same_distance {X Y : Type*} [BT X] [BT Y] {a b : X} {x y : Y}
    (h : ∀ s, gap b (shift a s) = gap y (shift x s) ∧
        gap (shift a s) b = gap (shift x s) y) :
    dist a b = dist x y := by
  have f : call a b = call x y := funext (fun s => (h s).1)
  have g : call b a = call y x := by
    funext s
    simp only [call]
    simpa only [gap_shift_left, neg_neg] using (h (-s)).2
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, (BT.areaMetric X).dist_sq,
    (BT.areaMetric Y).dist_sq, f,g]

open scoped Classical in
/-- The two-element family taking the values `x` and `y`. -/
abbrev vec {X : Type*} (x y : X) : Slots.two → X
  | false => x
  | true => y

variable {F : Frame} [Copies F] {τ : Type} {W : Web (Mark.frame F τ)} [Lat W] [Loose W]
  {A : Mark.frame F τ} (x y t u : W A)

open scoped Classical in
lemma lpair_vec : x ⊕ₘ y = lstk .two (vec x y) := by
  rfl

open scoped Classical in
lemma inf_lpair : (x ⊕ₘ y) ⊓ (t ⊕ₘ u) = (x ⊓ t) ⊕ₘ (y ⊓ u) := by
  unfold lpair; rw [← lstk_inf]; congr 1; funext i; cases i <;> rfl

open scoped Classical in
lemma sup_lpair : (x ⊕ₘ y) ⊔ (t ⊕ₘ u) = (x ⊔ t) ⊕ₘ (y ⊔ u) := by
  unfold lpair; rw [← lstk_sup]; congr 1; funext i; cases i <;> rfl

open scoped Classical in
lemma dist_lpair : dist (x ⊕ₘ y) (t ⊕ₘ u) ^ 2 = (dist x t ^ 2 + dist y u ^ 2) / 2 := by
  rw [lpair_vec, lpair_vec, dist_lstk]
  simp [Slots.two, Slots.of, vec, add_comm]

open scoped Classical in
lemma shift_lpair (s) : shift (x ⊕ₘ y) s = shift x s ⊕ₘ shift y s := by
  unfold lpair; rw [← lstk_shift]; congr 1; funext i; cases i <;> rfl

open scoped Classical in
/-- The sum of the inf and the sup of `x` and `y`. -/
abbrev sorted (x y : W A) := (x ⊓ y) ⊕ₘ (x ⊔ y)

open scoped Classical in
lemma sup_shear (hx : x ≤ t) (hy : y ≤ t) :
    lshear x y ⊔ (t ⊕ₘ u) = sorted x y ⊔ (t ⊕ₘ u) := by
  let b := x ⊓ y ⊓ u
  have e : (t ⊕ₘ b) ⊔ (t ⊕ₘ u) = t ⊕ₘ u := by
    rw [sup_lpair, sup_idem, sup_eq_right.mpr (show b ≤ u from inf_le_right)]
  conv_lhs =>
    rw [← e, ← sup_assoc, (lshear_elim x y b t
      (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) hx hy).2]
  rw [sorted, sup_lpair, sup_lpair, sup_idem, sup_eq_right.mpr (inf_le_left.trans hx)]

open scoped Classical in
lemma inf_shear (hx : u ≤ x) (hy : u ≤ y) :
    lshear x y ⊓ (t ⊕ₘ u) = sorted x y ⊓ (t ⊕ₘ u) := by
  let b := x ⊔ y ⊔ t
  have e : (b ⊕ₘ u) ⊓ (t ⊕ₘ u) = t ⊕ₘ u := by
    rw [inf_lpair, inf_idem, inf_eq_right.mpr (show t ≤ b from le_sup_right)]
  conv_lhs =>
    rw [← e, ← inf_assoc, (lshear_elim x y u b hx hy
      (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_left)).1]
  rw [sorted, inf_lpair, inf_lpair, inf_idem, inf_eq_right.mpr (hx.trans le_sup_left)]

open scoped Classical in
lemma len_shear : len (lshear x y) = len (sorted x y) := by
  have e := len_val (lshear x y) ((x ⊔ y) ⊕ₘ (x ⊓ y))
  rw [inf_shear _ _ _ _ inf_le_left inf_le_right,
    sup_shear _ _ _ _ le_sup_left le_sup_right, len_val] at e
  exact (add_right_cancel e).symm

variable {x y t u}

open scoped Classical in
lemma shear_distance [AllTight W] {lo hi a b : ℝ}
    (hx : InCap lo hi x) (hy : InCap lo hi y)
    (ht : anchor a ≤ t) (hu : u ≤ anchor b)
    (h : hi - lo ≤ a - b) :
    dist (t ⊕ₘ u) (lshear x y) = dist (t ⊕ₘ u) (sorted x y) := by
  apply same_distance
  intro s
  rw [shift_lpair]
  rcases le_total hi (a+s) with high|low
  · have k := shift_mono s ht
    simp only [shift_anchor] at k
    have p := (anchor_mono high).trans k
    have e := sup_shear x y (shift t s) (shift u s) (hx.2.trans p) (hy.2.trans p)
    constructor
    · rw [gap_eq_sup, gap_eq_sup, e]
    · rw [gap_eq_sup, gap_eq_sup, sup_comm, e, sup_comm, len_shear]
  · have k := shift_mono s hu
    simp only [shift_anchor] at k
    have p := k.trans (anchor_mono (show b+s ≤ lo by linarith))
    have e := inf_shear x y (shift t s) (shift u s) (p.trans hx.1) (p.trans hy.1)
    constructor
    · rw [gap, gap, e, len_shear]
    · rw [gap, gap, inf_comm, e, inf_comm]

open scoped Classical in
lemma cap_pair {X : Type*} [ShiftLat X] {x y : X} (hx : Capped x) (hy : Capped y) :
    ∃ a b, InCap a b x ∧ InCap a b y := by
  obtain ⟨a,b,ha,hb⟩ := hx
  obtain ⟨c,d,hc,hd⟩ := hy
  exact ⟨min a c, max b d,
    ⟨(anchor_mono (min_le_left ..)).trans ha, hb.trans (anchor_mono (le_max_left ..))⟩,
    (anchor_mono (min_le_right ..)).trans hc, hd.trans (anchor_mono (le_max_right ..))⟩

open scoped Classical in
/-- The inf of `x` and `y` for `false`, their sup for `true`. -/
abbrev pick {X : Type*} [Lattice X] (b : Bool) (x y : X) : X :=
  match b with
  | false => x ⊓ y
  | true => x ⊔ y

open scoped Classical in
/-- The sum of `z` with the anchor at `-s` or at `s`, placed on the side chosen by `b`. -/
def other (b : Bool) (z : W A) (s : ℝ) : W (Slots.two ⊟ A) :=
  match b with
  | false => z ⊕ₘ anchor (-s)
  | true => anchor s ⊕ₘ z

open scoped Classical in
/-- The difference of squared distances `dist t x ^ 2 - dist u x ^ 2`. -/
abbrev contrast {X : Type*} [MetricSpace X] (x t u : X) : ℝ :=
  dist t x ^ 2 - dist u x ^ 2

open scoped Classical in
lemma shear_contrast [AllTight W] (b : Bool)
    (hx : Capped x) (hy : Capped y) (ht : Capped t) (hu : Capped u) :
    ∀ᶠ s in atTop, contrast (pick b x y) t u =
      2 * contrast (lshear x y) (other b t s) (other b u s) := by
  obtain ⟨lo,hi,hx,hy⟩ := cap_pair hx hy
  obtain ⟨c,d,ht,hu⟩ := cap_pair ht hu
  unfold contrast other
  cases b
  · filter_upwards [eventually_ge_atTop (hi-lo-c)] with s hs
    have h : hi - lo ≤ c - -s := by linarith
    dsimp only [pick]
    rw [shear_distance hx hy ht.1 le_rfl h, shear_distance hx hy hu.1 le_rfl h,
      sorted, dist_lpair, dist_lpair]
    ring
  · filter_upwards [eventually_ge_atTop (hi-lo+d)] with s hs
    have h : hi - lo ≤ s - d := by linarith
    dsimp only [pick]
    rw [shear_distance hx hy le_rfl ht.2 h, shear_distance hx hy le_rfl hu.2 h,
      sorted, dist_lpair, dist_lpair]
    ring

end OAI.NumberTheory.BSD.RADCOM.Enlarge.Raise
