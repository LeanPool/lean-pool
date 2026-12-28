/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import LeanPool.ShortBinaryCodes.Peer32MetricTag
public import LeanPool.ShortBinaryCodes.Peer32MetricPath

/-!
Counting disjoint groups of labelled endpoints using only path witnesses and two-sided
scaling.
-/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Metric
open Sep32 Group32 Sharp32 Hyper32
open scoped Fin.CommRing
noncomputable section

/-- A normalized polynomial realized by a five-step path word. -/
structure Witness where
  /-- Coefficient data for the normalized polynomial. -/
  c : Y → C
  /-- Whether every tie must have both indices zero, even outside the zero-sum pairs. -/
  f : Bool
  /-- Five-step path whose endpoint permutation realizes the polynomial. -/
  w : PathWord
  regular : Good c f
  equation : poly c = ⇑(travel w)

namespace Witness

/-- Tag of the polynomial in a path witness. -/
def key (r : Witness) := tag r.c

/-- Position permutation after acting on a witness by an element fixing the origin. -/
def pos (r : Witness) (a : X) (i : Y) : P := travel r.w * h a i
/-- Code reached using the chosen witness and point stabilizer element. -/
def reach (r : Witness) (a : X) (i : Y) : Space 32 := acted D5 (r.pos a i)

open scoped Classical in
theorem aff (r : Witness) (a : X) (i : Y) : r.pos a i ∈ affine :=
  affine.mul_mem (travel_aff _) (h_aff _ _)

theorem visit (r : Witness) (a : X) (i : Y) : Five (r.reach a i) := by
  rw [reach,pos,acted_mul]
  exact five_move _ (travel_five _) _ _

theorem at_zero (r : Witness) (a : X) (i : Y) : r.pos a i 0 = 0 := by
  rw [pos,Equiv.Perm.mul_apply,h_zero,travel_zero]

open scoped Classical in
theorem nontrivial (r : Witness) (a : X) (i : Y) : r.reach a i ≠ D5 := by
  intro e
  have p := act D5 (r.pos a i)
  change acted D5 (r.pos a i) = D5 at e
  rw [e] at p
  have v : travel r.w ∈ isometries D5 := by
    have v := (isometries D5).mul_mem (show r.pos a i ∈ isometries D5 from p)
      ((isometries D5).inv_mem (h5 a i))
    rwa [pos,mul_inv_cancel_right] at v
  rw [← common_group card3 card5] at v
  obtain ⟨u,b,k⟩ := h_exhaust _ v (travel_zero _)
  exact not_h _ r.regular.zero r.regular.one u b (r.equation.trans (congrArg (fun t : P => ⇑t) k))

variable {r s : Witness} {a b : X} {i j : Y}

open scoped Classical in
theorem collision (e : r.reach a i = s.reach b j) :
    ∃ x y, poly r.c = sandwich x y (poly s.c)
      (b + doublePower j * (-(doublePower (-i) * a))) (j + -i) := by
  have p := act D5 (r.pos a i)
  change acted D5 (r.pos a i) = acted D5 (s.pos b j) at e
  rw [e] at p
  have v : r.pos a i * (s.pos b j)⁻¹ ∈ isometries D5 :=
    p.trans (act _ _).symm
  rw [← common_group card3 card5] at v
  have z : (r.pos a i * (s.pos b j)⁻¹) 0 = 0 := by
    have eq : (s.pos b j)⁻¹ 0 = 0 := by
      apply (s.pos b j).injective
      change (s.pos b j) ((s.pos b j).symm 0) = _
      rw [Equiv.apply_symm_apply,at_zero]
    rw [Equiv.Perm.mul_apply,eq,at_zero]
  obtain ⟨x,y,k⟩ := h_exhaust _ v z
  have q := congrArg (fun p : P => p * s.pos b j * (h a i)⁻¹) k
  rw [inv_mul_cancel_right,pos,mul_inv_cancel_right,pos,← mul_assoc,mul_assoc _ (h b j),
    h_inv,h_mul] at q
  refine ⟨x,y,?_⟩
  rw [r.equation,s.equation,q]
  rfl

theorem mono (e : r.reach a i = s.reach b j) : s.key ≤ r.key := by
  obtain ⟨_,_,k⟩ := collision e
  exact (tag_lower s.regular r.regular k).1

theorem separate (e : r.reach a i = r.reach b j) (ok : r.f = true ∨ j = i) :
    a=b ∧ i=j := by
  obtain ⟨x,y,k⟩ := collision e
  have rule := (tag_lower r.regular r.regular k).2 rfl
  obtain ⟨eq,m⟩ := rule (ok.imp_right (fun h => by rw [h,add_neg_cancel]))
  have ij : j=i := sub_eq_zero.mp (by rwa [sub_eq_add_neg])
  rw [eq,m] at k
  have v := scale_unique r.regular r.regular k
  rw [ij,mul_neg,← mul_assoc,← power_add,add_neg_cancel,
      show doublePower 0 = 1 from rfl,one_mul] at v
  exact ⟨(sub_eq_zero.mp (show b-a=0 by rwa [sub_eq_add_neg])).symm,ij.symm⟩

end Witness

end
end LeanPool.ShortBinaryCodes.General.Peer32.Metric
