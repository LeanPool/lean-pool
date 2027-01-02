/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Transition
public import LeanPool.SunFourSquareCubic.A273568Normalize
public import LeanPool.SunFourSquareCubic.A273568Mark0

/-! # Odd Normalize -/

@[expose] public section

namespace Sun273568.Mark
open Sun273568.Geo Walk

/-- The sym odd data for the odd normalize construction. -/
def symOdd := syms.filter (fun M => cut 2 (act M (0,1,1)) == (0,1,1))
/-- The pick odd data for the odd normalize construction. -/
def pickOdd (i : ℕ) :=
  let v := unpack 11 i
  (dot v v % 11 != 10) || symOdd.any (fun P => book0.reps.contains (cut 11 (act P v)))


theorem allOdd : (List.range 1331).all pickOdd = true := by decide +kernel

lemma prim {P : Mat} (ho : RotationStep.OrthogonalAt P 1) (u : Vec)
    (h : Primitive u.1 u.2.1 u.2.2) :
    Primitive (act P u).1 (act P u).2.1 (act P u).2.2 := by
  intro q hq a b c
  have e := RotationStep.right_divides P a b c
  rw [ho] at e
  simp only [scale,one_pow,one_mul] at e
  exact h q hq e.1 e.2.1 e.2.2

lemma normalizeOdd (N : ℕ) (u : Vec) (hs : Start N u) (t : ℤ) (h : t ^ 10 ≡ 1 [ZMOD 11]) (hu :
  (dot u u + t ^ 2) % 11 = 0) :
    ∃ x v : Vec, x ∈ book0.reps ∧ Valid N v ∧ Represents 2 1 (0,1,1) v ∧ Represents 11 t x v := by
  let w := scale (t ^ 9) u
  have h1 : dot u u ≡ -(t ^ 2) [ZMOD 11] := by unfold Int.ModEq; omega
  have h2 : dot w w ≡ -1 [ZMOD 11] := by
    unfold w
    rw [dot_scale,scale_dot]
    calc
      _ ≡ t ^ 9 * (t ^ 9 * (-(t ^ 2))) [ZMOD 11] :=
        (Int.ModEq.refl _).mul ((Int.ModEq.refl _).mul h1)
      _ = -(t ^ 10) ^ 2 := by ring
      _ ≡ -(1 : ℤ) ^ 2 [ZMOD 11] := (h.pow 2).neg
      _ = -1 := by norm_num
  have hp := List.all_eq_true.mp allOdd (pack 11 w) (List.mem_range.mpr (pack11 w).1)
  rw [pickOdd,(pack11 w).2,Bool.or_eq_true] at hp
  have hh := (cut_dot 11 w w).trans h2
  have he : dot (cut 11 w) (cut 11 w) % 11 = 10 := by unfold Int.ModEq at hh; omega
  simp only [he,bne_self_eq_false,Bool.false_eq_true,false_or,List.any_eq_true,
    List.contains_iff_mem] at hp
  obtain ⟨P,hP,hx⟩ := hp
  obtain ⟨hP,hpar⟩ := List.mem_filter.mp hP
  have ho := orth_ok (List.all_eq_true.mp good_syms P hP)
  have heq : act P u = scale 1 (act P u) := by simp [scale]
  have hp0 : Represents 2 1 (0,1,1) u := by
    have e : cut 2 u = cut 2 (0,1,1) := by
      obtain ⟨_,_,a,b,c⟩ := hs
      simp only [cut,Prod.mk.injEq]
      omega
    intro f
    rw [one_mul,RotationStep.dot_comm f,RotationStep.dot_comm f]
    exact dot_congr f e
  have hpar' : cut 2 (act P (0,1,1)) = cut 2 (scale 1 (0,1,1)) := by
    rw [beq_iff_eq.mp hpar]
    decide
  refine ⟨_,act P u,hx,⟨(RotationStep.norm (by decide : (1 : ℤ) ≠ 0) ho heq).trans hs.1,
    prim ho u hs.2.1⟩,shift (by simp) hpar' hp0 heq,?_⟩
  intro f
  have ha := cut_right 11 f (act P (cut 11 w))
  rw [← right_dot] at ha
  have hb := ha.trans (cut_right 11 (right f P) w)
  unfold w at hb
  rw [scale_dot,right_dot] at hb
  apply Int.ModEq.symm
  calc
    _ ≡ t * (t ^ 9 * dot f (act P u)) [ZMOD 11] := (Int.ModEq.refl _).mul hb
    _ = t ^ 10 * dot f (act P u) := by ring
    _ ≡ 1 * dot f (act P u) [ZMOD 11] := h.mul (Int.ModEq.refl _)
    _ = _ := one_mul _


end Sun273568.Mark
