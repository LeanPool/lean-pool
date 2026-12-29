/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568MarkDefs
public import LeanPool.SunFourSquareCubic.A273568WalkProof

/-! # Transition -/

@[expose] public section

namespace Sun273568.Mark
open Geo Walk

/-- The represents condition used in the transition argument. -/
def Represents (q t : ℤ) (x v : Vec) : Prop :=
  ∀ f : Vec, dot f v ≡ t * dot f x [ZMOD q]

/-- The partial condition used in the transition argument. -/
def Partial (p t : ℤ) (a : Label) (v : Vec) : Prop :=
  Represents 11 t a.x v ∧ Represents 2 1 (0,1,1) v ∧
  (∀ z ∈ a.lines, z.1 ∣ dot z.2 v) ∧ p ∣ dot a.back v

/-- The full condition used in the transition argument. -/
def Full (p t : ℤ) (a : Label) (v : Vec) : Prop :=
  Partial p t a v ∧ p ∣ dot a.go v

lemma dot_congr {q : ℤ} {r s : Vec} (v : Vec) (h : cut q r = cut q s) :
    dot r v ≡ dot s v [ZMOD q] := by
  have e := (cut_dot q r v).symm
  rw [h] at e
  exact e.trans (cut_dot q s v)

lemma row {q : ℤ} {r d v : Vec} (h : aligned q r d = true)
    (hd : q ∣ dot d v) : q ∣ dot r v := by
  rw [aligned,beq_iff_eq] at h
  have e := dot_congr v h
  rw [dot_scale] at e
  have he := Int.modEq_iff_dvd.mp e.symm
  exact (dvd_sub_left (dvd_mul_of_dvd_right hd (scalar r d))).mp he

lemma cop {p q : ℤ} (h : q.natAbs.gcd p.natAbs = 1) : IsCoprime q p :=
  Int.isCoprime_iff_gcd_eq_one.mpr h

lemma shift {M : Mat} {p q t : ℤ} {x y v w : Vec} (hc : IsCoprime q p)
    (hm : cut q (act M x) = cut q (scale p y))
    (hv : Represents q t x v) (hw : act M v = scale p w) : Represents q t y w := by
  intro f
  have h := hv (right f M)
  rw [right_dot,right_dot,hw,scale_dot] at h
  have e := dot_congr f hm
  rw [RotationStep.dot_comm _ f, RotationStep.dot_comm (scale p y) f,scale_dot] at e
  have k := h.trans ((Int.ModEq.refl t).mul e)
  rw [mul_left_comm t p] at k
  rw [Int.modEq_iff_dvd,← mul_sub] at k
  exact Int.modEq_iff_dvd.mpr (hc.dvd_of_dvd_mul_left k)

lemma push {p : ℤ} {M : Mat} {L : List (ℤ × Vec)} {a : ℤ × Vec} {v w : Vec}
    (hp : pushed p M L a = true) (h : ∀ z ∈ L, z.1 ∣ dot z.2 v)
    (hw : act M v = scale p w) : a.1 ∣ dot a.2 w := by
  simp only [pushed,Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at hp
  obtain ⟨hc,b,hb,eq,ha⟩ := hp
  have e := row ha (v := v) (by rw [eq]; exact h b hb)
  rw [right_dot,hw,scale_dot] at e
  exact (cop hc).dvd_of_dvd_mul_left e

lemma reverse_line {p k : ℤ} {M : Mat} {d b v w : Vec} (hn : p ≠ 0) (hk : p ∣ k)
    (he : cut (p * p) (right b M) = cut (p * p) (scale k d)) (hd : p ∣ dot d v)
    (hw : act M v = scale p w) : p ∣ dot b w := by
  have h := dot_congr v he
  rw [right_dot,hw,scale_dot,dot_scale] at h
  have h2 := Int.modEq_iff_dvd.mp h.symm
  have h3 : p * p ∣ p * dot b w := (dvd_sub_left (mul_dvd_mul hk hd)).mp h2
  exact (mul_dvd_mul_iff_left hn).mp h3

theorem transition {p t : ℤ} {a b : Label} {M : Mat} {v : Vec} (hn : p ≠ 0)
    (ok : check p a b M = true) (hv : Full p t a v) :
    ∃ w, Partial p t b w ∧ act M v = scale p w := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hc,hd⟩,h1⟩,h2⟩,h3⟩,hx⟩,hy⟩,hk⟩,hr⟩,hl⟩ := ok
  obtain ⟨⟨h11,hpar,hL,_⟩,hgo⟩ := hv
  obtain ⟨i,hi⟩ := row h1 hgo
  obtain ⟨j,hj⟩ := row h2 hgo
  obtain ⟨k,he⟩ := row h3 hgo
  have eq : act M v = scale p (i,j,k) := by simp only [act,scale,hi,hj,he]
  refine ⟨_,⟨shift ?_ hx h11 eq,shift ?_ hy hpar eq,fun z hz => push (hl z hz) hL eq,
    reverse_line hn (Int.dvd_of_emod_eq_zero hk) hr hgo eq⟩,eq⟩
  · exact (cop (p := 11) (q := p) hc).symm
  · exact (cop (p := 2) (q := p) hd).symm

end Sun273568.Mark
