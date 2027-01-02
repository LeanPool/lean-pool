/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Transport
public import LeanPool.SunFourSquareCubic.A273568GeoBits

/-! # Geo Algebra -/

@[expose] public section

namespace Sun273568.Geo

theorem orth_ok {M : Mat} {d : ℤ} (h : orth M d = true) : RotationStep.OrthogonalAt M d := by
  simp only [orth,Bool.and_eq_true,beq_iff_eq] at h
  intro v
  have e : right (act M v) M =
      add (add (scale v.1 (right (act M (1,0,0)) M))
        (scale v.2.1 (right (act M (0,1,0)) M))) (scale v.2.2 (right (act M (0,0,1)) M)) := by
    simp only [right,act,dot,add,scale,Prod.mk.injEq]
    refine ⟨?_,?_,?_⟩ <;> ring
  rw [e,h.1.1,h.1.2,h.2]
  simp [add,scale,mul_comm]

lemma cut_dot (p : ℤ) (u v : Vec) :
    dot (cut p u) (cut p v) ≡ dot u v [ZMOD p] := by
  have e (x : ℤ) : x % p ≡ x [ZMOD p] := Int.emod_emod _ _
  exact ((e _ |>.mul (e _)).add (e _ |>.mul (e _))).add (e _ |>.mul (e _))

lemma cut_right (p : ℤ) (u v : Vec) :
    dot u (cut p v) ≡ dot u v [ZMOD p] := by
  have e (x y : ℤ) : x * (y % p) ≡ x * y [ZMOD p] :=
    (Int.ModEq.refl x).mul (show y % p ≡ y [ZMOD p] from Int.emod_emod _ _)
  exact ((e _ _).add (e _ _)).add (e _ _)

lemma rows_ok {p : ℤ} {M : Mat} {d s v : Vec} (h : rows p M d s = true)
    (hd : dot d (cut p v) % p = 0) :
    p ∣ dot M.1 v ∧ p ∣ dot M.2.1 v ∧ p ∣ dot M.2.2 v := by
  simp only [rows,Bool.and_eq_true,beq_iff_eq] at h
  have aux (r : Vec) (c : ℤ) (e : cut p r = cut p (scale c d)) : p ∣ dot r v := by
    apply Int.dvd_of_emod_eq_zero
    have eq : dot r v % p = dot (scale c d) (cut p v) % p := by
      have q := (cut_dot p r v).symm
      rw [e] at q
      exact (q.trans (cut_dot p _ _)).trans (cut_right p _ _).symm
    rw [eq]
    rw [dot_scale,Int.mul_emod,hd,mul_zero,Int.zero_emod]
  exact ⟨aux _ _ h.1.1,aux _ _ h.1.2,aux _ _ h.2⟩

theorem integral {a : Move} {v : Vec} (r : rows 9 a.M a.d a.s = true)
    (s : rows 5 a.M a.e a.t = true) (h9 : dot a.d (cut 9 v) % 9 = 0)
    (h5 : dot a.e (cut 5 v) % 5 = 0) : ∃ y : Vec, act a.M v = scale 45 y := by
  obtain ⟨ha,hb,hc⟩ := rows_ok r h9
  obtain ⟨hd,he,hf⟩ := rows_ok s h5
  have g (z : ℤ) (p : 9 ∣ z) (q : 5 ∣ z) : 45 ∣ z := by omega
  obtain ⟨i,hi⟩ := g _ ha hd
  obtain ⟨j,hj⟩ := g _ hb he
  obtain ⟨k,hk⟩ := g _ hc hf
  exact ⟨(i,j,k),by simp only [act,scale,hi,hj,hk]⟩

end Sun273568.Geo
