/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Lanes
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Assign

/-! # Numbering the passes of a step -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW

namespace Step

variable {p : Stage} (f : Step p)

open scoped Classical in
/-- The elements in the pool of the source board at colour `f.i`. -/
abbrev Rest := {x // pool f.s f.i x}

open scoped Classical in
theorem card_rest : Fintype.card f.Rest = f.r.bypass := by
  change _ = f.s.lanes / f.r.I
  rw [← card_lane, f.source.card, Nat.mul_div_cancel _ f.r.I_pos]

open scoped Classical in
theorem bypass_src : f.r.bypass * f.r.I = f.s.lanes := by
  rw [←card_lane,f.source.card,f.card_rest]

open scoped Classical in
theorem bypass_dst : f.r.bypass * (2*f.r.I) = f.t.lanes := by
  rw [←card_lane,f.target.card,f.card_rest]

open scoped Classical in
instance : NeZero f.r.bypass := ⟨left_ne_zero_of_mul (f.bypass_src ▸ f.s.lanes_pos.ne')⟩

open scoped Classical in
/-- An equivalence between `Rest` and the pass index type, obtained from their equal cardinalities.
-/
def number : f.Rest ≃ f.r.Pass := Fintype.equivFinOfCardEq f.card_rest

open scoped Classical in
/-- Any state cylinder sharing that pool. -/
def chart {u m} (h : Cylinder u f.a m (pool f.s f.i)) :
    Lane u ≃ f.r.Pass × Fin m :=
  h.split.trans (f.number.prodCongr (Equiv.refl _))

open scoped Classical in
/-- Bypass ID totalized. -/
def pass (x : Celluloid p) : f.r.Pass :=
  if h : pool f.s f.i (f.a.wipe x) then f.number ⟨_,h⟩ else 0

open scoped Classical in
theorem pass_congr {x y} (h : f.a.wipe x = f.a.wipe y) : f.pass x = f.pass y := by
  unfold pass; simp only [h]

open scoped Classical in
@[simp] theorem pass_put (k x) : f.pass (f.a.put k x) = f.pass x :=
  f.pass_congr (f.a.wipe_put _ _)

variable {u : Board p} {m : ℕ} (h : Cylinder u f.a m (pool f.s f.i))

open scoped Classical in
@[simp] theorem chart_pass (l : Lane u) : (f.chart h l).1 = f.pass l.val := by
  rw [pass,dite_eq_left (((h.valid _).mp l.property).1)]
  rfl

open scoped Classical in
@[simp] theorem chart_read (l : Lane u) : (f.chart h l).2.val = f.a.read l.val := rfl

open scoped Classical in
@[simp] theorem pass_chart (v) : f.pass (((f.chart h).symm v).val) = v.1 := by
  rw [← f.chart_pass h,Equiv.apply_symm_apply]

open scoped Classical in
@[simp] theorem read_chart (v) : f.a.read (((f.chart h).symm v).val) = v.2.val := by
  rw [← f.chart_read h,Equiv.apply_symm_apply]

open scoped Classical in
theorem pass_eq {x y} (hx : On f.s x) (hy : On f.t y) :
    f.pass x = f.pass y ↔ f.a.wipe x = f.a.wipe y := by
  rw [pass,pass,dite_eq_left ((f.source.valid _).mp hx).1,dite_eq_left ((f.target.valid _).mp hy).1,
    Equiv.apply_eq_iff_eq, Subtype.mk.injEq]

end Step
end OAI.NumberTheory.EllipticRank.Geo
