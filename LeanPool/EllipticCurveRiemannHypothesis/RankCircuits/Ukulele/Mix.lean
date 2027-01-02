/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Ukulele.Ear

/-! # Running and passing matrices of bounded height -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Uke

open NSA Growth
variable {z : Station} {p : z.Scope}
namespace Spool
variable (s : Spool p)
open HX
variable {o : Obs z.G}
open scoped Classical in
local notation "op(" A ")" => z.C.act (z.track A)
open scoped Classical in
local notation "P" => z.C.Pin o z.w
open scoped Classical in
local notation "val" => Zone.val (z.v p.w)

open scoped Classical in
/-- Using representatives. Legal and total. Laws for integral matrices. -/
def run (A : z.mat) := s.hear (s.rep A)

open scoped Classical in
@[legal] theorem legal_run : Legal s.run := by unfold run; legal

variable {A B : z.mat}

open scoped Classical in
/-- Even with cost up to double width for the representative, equivalent result. -/
theorem runs (a : z.OK A) (b : z.OK B) (u : z.ht B ≤ₐ[z.sharp.v] p.double)
    (c : Chain s.gap A B) (x : (z.V p.w).El o) :
    s.Tone (op(B) (val x)) (val (s.run A x)) := by
  obtain ⟨l,m⟩ := s.issued a
  exact (s.chimes b m.ok u (by trop [m.covers]) (c.symm.trans l)
    (Zone.val_mem _ x)).trans (s.hears m x)

open scoped Classical in
/-- Can use any passing representative. -/
theorem run_eq (a : z.OK A) (b : z.Pass p.w p.double B)
    (c : Chain s.gap A B) : s.run A = s.hear B := by
  ext x
  exact s.separate _ _ ((s.runs a b.ok (by trop [b.covers]) c x).symm.trans
    (s.hears b x))

open scoped Classical in
theorem run_chain (a : z.OK A) (b : z.OK B)
    (c : Chain s.gap A B) : s.run A = s.run B :=
  s.run_eq a (s.issued b).2 (c.trans (s.issued b).1)

open scoped Classical in
theorem run_add (a : z.OK A) (b : z.OK B) :
    s.run (A+B) = s.run A + s.run B := by
  obtain ⟨l,m⟩ := s.issued a
  obtain ⟨u,v⟩ := s.issued b
  rw [s.run_eq (a.add b) (m.add v) (l.add u),hear,z.vx_add m v]
  ext x; simp [run,hear]

open scoped Classical in
/-- Compute modulo Tone via product of representatives; error term also
has cost within double width (representative times gap), applied to a single-width
pin (`heard`), so is equivalent to zero. -/
theorem run_mul (a : z.OK A) (b : z.OK B) (w : A * s.wheel = s.wheel * A) :
    s.run (A*B) = s.run A * s.run B := by
  have c : A*s.gap = s.gap*A := by
    have i := z.finite
    unfold gap
    standardize with i w
    let := @Fintype.ofFinite _ i
    exact commute_spring w _
  obtain ⟨l,m⟩ := s.issued a
  obtain ⟨u,v⟩ := s.issued b
  have am := m.ok
  have bv := v.ok
  ext x
  simp only [Hom.mul_apply]
  refine s.separate _ _ <| (s.runs (a.mul b) (am.mul bv)
    (by trop [m.covers,v.covers]) (l.mul u c a bv) x).symm.trans ?_
  refine Tone.trans ?_ (s.hears m (s.run B x))
  obtain ⟨t,n,e⟩ := s.heard v x
  obtain ⟨r,g,h⟩ := s.chimes (am.mul s.pass_gap.ok) z.ok_zero
    (by trop [m.covers,s.pass_gap.covers]) (by trop) (l.annihilate c a s.pass_gap.ok) n
  rw [z.track_zero,act_zero_map,sub_zero] at h
  refine ⟨_,g,?_⟩
  rw [z.track_mul am bv,act_comp,← act_sub,run,e,
    ← act_comp,← z.track_mul am s.pass_gap.ok,h]

open scoped Classical in
/-- On pins of width t in the input, for A taking that width to single,
recovered action is already that of `vx`. -/
theorem run_narrow {t} (h : z.Pass t p.w A) (u : 0 ≤ t)
    (x : (z.V t).El o) :
    s.run A (z.vx t p.w 1 x) = z.vx t p.w A x := by
  have i := h.left.pass h.right (by trop [h.covers])
  refine s.separate _ _ ((s.runs h.ok h.ok (by trop [h.covers]) (by rfl) _).symm.trans ?_)
  rw [z.vx_val h,z.vx_val i,z.track_one,act_id]

open scoped Classical in
theorem run_small (h : z.Pass p.w p.w A) :
    s.run A = z.vx p.w p.w A := by
  ext x
  simpa only [z.vx_one p.width,Hom.id_apply] using s.run_narrow h (by trop) x

open scoped Classical in
theorem run_zero : s.run 0 = 0 :=
  let h : z.Pass p.w p.w 0 := ⟨p.width,p.width,z.ok_zero,by trop⟩
  (s.run_small h).trans (z.vx_zero h)

open scoped Classical in
theorem run_one : s.run 1 = 1 :=
  (s.run_small p.width.diag).trans (z.vx_one p.width)

end Spool
end OAI.NumberTheory.RankCircuits.Square.Uke
