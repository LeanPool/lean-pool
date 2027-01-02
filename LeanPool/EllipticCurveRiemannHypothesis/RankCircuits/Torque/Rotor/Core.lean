/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Prism.Warp
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Prism.Spoke
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Game.Jitter

/-! # Rotor data: rails with shifts and real parameters -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Prism
open Assembly Pas NSA ScaleSeq Growth
open Igneous (pencilWidth pencilWidthN shearBase)

/-- A rail on `S` with twin size `m`, together with an integer shift function and three real
parameters `θ`, `a`, `w`. -/
structure Badge (S : Type) (m : ℕ) where
  /-- The rail on `S` with twin size `m`. -/
  rail : Rail S m
  /-- The integer shift function on `S`. -/
  k : S → ℤ
  /-- The real parameter `θ` of the badge. -/
  θ : ℝ
  /-- The real parameter `a` of the badge. -/
  a : ℝ
  /-- The real parameter `w` of the badge. -/
  w : ℝ

/-- The internal object of `Badge S m` structures for hypernatural `m`. -/
@[internal] def deck (S : Obj.{0}) (m : ℕˢ) : Obj := ★(Badge S m)

/-- Rotor data with `m` lanes per chunk. -/
abbrev Rotor (S : Obj.{0}) (m : ℕˢ) : Type := deck S m

/-- Internal assignments of a `Route` to each element of `S`. -/
abbrev Orders (S : Obj.{0}) : Obj := S ⟶ᵢ fixed Route

/-- The constant assignment of the natural route. -/
@[internal] def natural (S : Obj.{0}) : Orders S := iconst _ (std Route.natural)

/-- Internal integer-valued shift functions on `S`. -/
abbrev Shift (S : Obj.{0}) : Obj := S ⟶ᵢ fixed ℤ

/-- The product of a fixed Boolean and the hyperfinite index set of size `m`. -/
abbrev Pages (m : ℕˢ) : Obj := fixed Bool ×ᵢ HFin m
/-- The hyperfinite index set of size `2*m`. -/
abbrev Rows (m : ℕˢ) : Obj := HFin (2*m)

namespace Rotor

variable {S : Obj.{0}} {m : ℕˢ} (D : Rotor S m)

/-- The internal integer shift function `k` of the rotor `D`. -/
@[internal] def k : Shift S := ★(D.k)
/-- The internal real parameter `a` of the rotor `D`. -/
@[internal] def a : ℝˢ := ★(D.a)

/-- The internal real parameter `w` of the rotor `D`. -/
@[internal] def w : ℝˢ := ★(D.w)
/-- The internal real parameter `θ` of the rotor `D`. -/
@[internal] def θ : ℝˢ := ★(D.θ)
/-- The internal gap function of the rotor's rail. -/
@[internal] def gap : Shift S := ★(D.rail.gap)
/-- The internal port from `S` to `Pages m` given by the rail's strip. -/
@[internal] def strip : HP S (Pages m) := ★(D.rail.strip)
/-- The internal Boolean port given by the rail's bit. -/
@[internal] def bit : HP S (fixed Bool) := ★(D.rail.bit)
/-- The internal port given by the rail's page. -/
@[internal] def page : HP S (HFin m) := ★(D.rail.page)

/-- The internal position map of the rail under the route assignment `r`. -/
@[internal] def pos (r : Orders S) : S ⟶ᵢ Rows m := ★(D.rail.pos r)
/-- The internal index map of the rotor's rail into `Rows m`. -/
@[internal] def index : S ⟶ᵢ Rows m := ★(D.rail.index)
/-- The internal real function on rows given by the spoke values with parameter `D.θ`. -/
@[internal] def brush : Rows m ⟶ᵢ fixed ℝ := ★[c := comb](spoke c D.θ)
/-- The paint obtained by evaluating `D.brush` at the position determined by the routes `r`. -/
@[internal] def paint (r : Orders S) : Paint S := icomp D.brush (D.pos r)
/-- The internal statement that the rail is ordered with respect to routes `r` and paint `f`. -/
@[internal] def ordered (r : Orders S) (f : Paint S) : Prop := ★(D.rail.Ordered r f)

/-- The internal encoding matrix of the rotor's rail. -/
@[internal] def encode : zMat S := ★(D.rail.encode)
/-- The internal matrix shifting along the page port by the gap function. -/
@[internal] def warp : zMat S := hpShift D.page D.gap

lemma orth : hpOrth D.bit D.page := by standardize; exact D.rail.orth

lemma gap_free : hpFree D.strip D.gap := by standardize; exact D.rail.stable

lemma pos_natural : D.pos (natural S) = D.index := by
  standardize; exact Rail.pos_natural _

lemma brush_abs (i) : |D.brush i| ≤ 1 := by standardize; exact spoke_abs ..

lemma paint_abs (r) (s) : |D.paint r s| ≤ 1 := by standardize; exact spoke_abs ..

/-- Slope condition and width bounds, with unit log-overhead.
Internal, so usable in final diagnostics. -/
@[internal] def Valid (t : ℝˢ) :=
  (0 < D.θ ∧ D.θ ≤ 1 ∧ D.θ⁻¹ ≤ ScaleSeq.Q 100000) ∧
  (0 < D.a ∧ D.a ≤ 1) ∧
  t*pencilWidth ≤ D.a*m*D.θ ∧
  (1 ≤ D.w ∧ ∀ s, (m:ℝˢ) ≤ |(D.gap s:ℝˢ)| ∧ |(D.gap s:ℝˢ)| ≤ m * hexp D.w) ∧
  ★[c := comb](Teeth m c ∧ D.rail.Affine D.k)

/-- Matrix and dial size margins. -/
structure Sized : Prop where
  vol : Vol m
  width : hexp D.w ≼ₐ[pasFuel] 1
  raw : LoadsRaw D.k

variable {D} {t : ℝˢ}

namespace Valid
variable (h : D.Valid t)
include h

lemma pos : 0 < D.θ := h.1.1
lemma θ : D.θ ≤ 1 := h.1.2.1
lemma θ_inv : D.θ⁻¹ ≤ ScaleSeq.Q 100000 := h.1.2.2
lemma a_pos : 0 < D.a := h.2.1.1
lemma a : D.a ≤ 1 := h.2.1.2
lemma slope : t*pencilWidth ≤ D.a*m*D.θ := h.2.2.1
lemma one : 1 ≤ D.w := h.2.2.2.1.1
lemma lower (s) : (m:ℝˢ) ≤ |(D.gap s:ℝˢ)| := (h.2.2.2.1.2 s).1
lemma upper (s) : |(D.gap s:ℝˢ)| ≤ m * hexp D.w := (h.2.2.2.1.2 s).2

lemma teeth : ★[c := comb](Teeth m c) := by
  have l := h.2.2.2.2
  standardize with l; exact l.1
lemma affine : ★(D.rail.Affine D.k) := by
  have l := h.2.2.2.2
  standardize with l; exact l.2

lemma m_pos : 0 < m := by have t := h.teeth; standardize with t; exact t.1
lemma soften {v} (l : v ≤ t) : D.Valid v :=
  ⟨h.1,h.2.1,le_trans (mul_le_mul_of_nonneg_right l (by trop)) h.slope,h.2.2.2⟩

lemma w_load (s : D.Sized) : D.w ≼ₐ[pasFuel] 1 := by
  have e : D.w + 1 ≤ hexp D.w := by standardize; exact Real.add_one_le_exp _
  trop [h.one,s.width]

lemma gap_load (s : D.Sized) : Loads D.gap := by
  intro x
  trop [h.upper x,s.width,s.vol]

end Valid

/-- Target cost has chunk contribution `m*w/n`. -/
@[internal] def bill (D : Rotor S m) : ℝˢ :=
  (m:ℝˢ)/pencilWidth * D.w

lemma Valid.bill_pos (h : D.Valid t) : 0 < D.bill := by
  have hp : (0:ℝˢ) < m := by
    have m := h.m_pos
    standardize with m; positivity
  exact mul_pos (div_pos hp (by trop)) (zero_lt_one.trans_le h.one)

lemma Valid.bill_load (h : D.Valid t) (s : D.Sized) : D.bill ≼ₐ[pasFuel] 1 := by
  unfold bill
  trop [h.w_load s,s.vol]

end Rotor
end OAI.NumberTheory.RankCircuits.Prism
