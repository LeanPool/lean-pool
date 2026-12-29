/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Post.PP
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Geom.StackMask

/-!
# Lanes and grading

Piece of a carrier on a set of lanes; grading any cut family
by ordered lanes to get cut families on the lanes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Post

open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {T : Tower} {C : Sheet} [C.Tensor]

namespace Carrier

variable (c : Carrier C) (W : World T C)

open scoped Classical in
theorem piece_apply (S : Set c.idx) (t F A) :
    c.piece W S t F A = (c.stack W t F A).mask S := rfl

open scoped Classical in
theorem piece_mono : Monotone (c.piece W) :=
  fun _ _ h t F A => (c.stack W t F A).mask_mono h

open scoped Classical in
@[simp] theorem piece_empty : c.piece W ∅ = ⊥ := by
  funext t F A
  exact (c.stack W t F A).mask_empty

open scoped Classical in
@[simp] theorem piece_univ : c.piece W Set.univ = c.full W := by
  funext t F A
  exact (c.stack W t F A).mask_univ

open scoped Classical in
theorem piece_inter (S R : Set c.idx) :
    c.piece W (S ∩ R) = c.piece W S ⊓ c.piece W R := by
  funext t F A
  exact (c.stack W t F A).mask_inter S R

open scoped Classical in
theorem piece_union (S R : Set c.idx) :
    c.piece W (S ∪ R) = c.piece W S ⊔ c.piece W R := by
  funext t F A
  exact (c.stack W t F A).mask_union S R

open scoped Classical in
theorem piece_singleton (i : c.idx) (t F A) :
    c.piece W {i} t F A = (c.inc W i t F A).im :=
  (c.stack W t F A).mask_singleton i

open scoped Classical in
theorem len_piece [C.Length] (S : Set c.idx) [DecidablePred (· ∈ S)] (t F A) :
    len (c.piece W S t F A) = ∑ i, if i ∈ S then ((c.lane i).X W t F A).rk else 0 :=
  (c.stack W t F A).len_mask S

open scoped Classical in
theorem rk_sum [C.Length] (t F A) :
    (c.X W t F A).rk = ∑ i, ((c.lane i).X W t F A).rk := by
  simpa [full_apply] using c.len_piece W Set.univ t F A

open scoped Classical in
theorem len_piece_singleton [C.Length] (i : c.idx) (t F A) :
    len (c.piece W {i} t F A) = ((c.lane i).X W t F A).rk := by
  simp [len_piece]

variable [LinearOrder c.idx]

open scoped Classical in
/-- Graded cut family. -/
def grade (u : Ev C.Cut) (i : c.idx) : Ev C.Cut :=
  fun t F A => (c.pr W i t F A).map (u t F A ⊓ c.piece W (Set.Iic i) t F A)

open scoped Classical in
theorem grade_apply (u : Ev C.Cut) (i : c.idx) (t F A) :
    c.grade W u i t F A = (c.stack W t F A).gradeCut (u t F A) i := rfl

open scoped Classical in
theorem grade_le (u : Ev C.Cut) (i : c.idx) :
    c.grade W u i ≤ (c.lane i).full W :=
  fun t F A => by
    rw [Lane.full_apply, ← (c.pr_on W i t F A).tgt, grade]
    exact Arr.map_le_full ..

end Carrier

namespace Term

variable {W : World T C} {s : Finset ℕ} {c : Carrier C}

variable [C.Linear KB] [C.Length] [hW : W.Good]
include hW

open scoped Classical in
theorem stack (hc : c.Valid W s) {u : c.idx → Ev C.Cut}
    (hu : ∀ i, Term W s (c.lane i).single (u i)) :
    Term W s c (fun t F A => (c.stack W t F A).box (u · t F A)) :=
  (sup_finset (a := Finset.univ) hc (fun i _ => (hu i).map (Mat.inc hc i))).congr
    fun t F A _ => ((c.stack W t F A).box_eq (u · t F A)).symm

open scoped Classical in
theorem piece (hc : c.Valid W s) (S : Set c.idx) :
    Term W s c (c.piece W S) :=
  (sup_finset (a := Finset.univ.filter (· ∈ S)) hc (fun i _ => (Mat.inc hc i).im)).congr
    fun t F A _ => ((c.stack W t F A).mask_eq_sup S).symm

open scoped Classical in
theorem grade [LinearOrder c.idx] {u} (hu : Term W s c u) (i : c.idx) :
    Term W s (c.lane i).single (c.grade W u i) :=
  (hu.inf (piece hu.valid (Set.Iic i))).map (Mat.pr hu.valid i)

end Term
end OAI.NumberTheory.BSD.RADCOM.C05.Post
