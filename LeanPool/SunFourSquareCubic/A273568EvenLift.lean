/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Faces0
public import LeanPool.SunFourSquareCubic.A273568Faces1
public import LeanPool.SunFourSquareCubic.A273568Faces2
public import LeanPool.SunFourSquareCubic.A273568Faces3
public import LeanPool.SunFourSquareCubic.A273568Faces4
public import LeanPool.SunFourSquareCubic.A273568Normalize
public import LeanPool.SunFourSquareCubic.A273568EvenChoice
public import LeanPool.SunFourSquareCubic.A273568Residual

/-! # Even Lift -/

@[expose] public section

namespace Sun273568.Geo
open Rotation273568

theorem all_faces (x : Vec) (hx : x ∈ labels) : Faces x := by
  simp only [labels,List.mem_cons,List.not_mem_nil,or_false] at hx
  intro b r hr
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨t0,check0⟩
    · exact ⟨t1,check1⟩
    · exact ⟨t2,check2⟩
    · exact ⟨t3,check3⟩
    · exact ⟨t4,check4⟩
    · exact ⟨t5,check5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨t6,check6⟩
    · exact ⟨t7,check7⟩
    · exact ⟨t8,check8⟩
    · exact ⟨t9,check9⟩
    · exact ⟨t10,check10⟩
    · exact ⟨t11,check11⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨t12,check12⟩
    · exact ⟨t13,check13⟩
    · exact ⟨t14,check14⟩
    · exact ⟨t15,check15⟩
    · exact ⟨t16,check16⟩
    · exact ⟨t17,check17⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨t18,check18⟩
    · exact ⟨t19,check19⟩
    · exact ⟨t20,check20⟩
    · exact ⟨t21,check21⟩
    · exact ⟨t22,check22⟩
    · exact ⟨t23,check23⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨t24,check24⟩
    · exact ⟨t25,check25⟩
    · exact ⟨t26,check26⟩
    · exact ⟨t27,check27⟩
    · exact ⟨t28,check28⟩
    · exact ⟨t29,check29⟩

theorem required (v : Vec) (N : ℕ) (hv : dot v v = (N : ℤ))
    (h3 : N % 3 = 2) (h5 : N % 5 = 0 ∨ N % 5 = 1 ∨ N % 5 = 4) :
    wanted.testBit (idx v) = true := by
  apply need
  · rw [norm9,(pack9 v).2,beq_iff_eq]
    have e := cut_dot 9 v v
    unfold Int.ModEq at e
    omega
  · simp only [norm5,(pack5 v).2,Bool.or_eq_true,beq_iff_eq]
    have e := cut_dot 5 v v
    unfold Int.ModEq at e
    omega

theorem lift (n : ℕ) (hn : 36000000 < n) (ho : n % 2 = 0) (hd : ¬64 ∣ n)
    (he : ¬ Extra n) (h3 : n % 3 ≠ 1) :
    ∃ m N : ℕ, (2 * (m : ℤ) ^ 3) ^ 2 + N = 22 * (n : ℤ) ∧
      (∀ a b : ℕ, N ≠ 4 ^ a * (8 * b + 7)) ∧
      (∀ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = N → Fits N m) := by
  obtain ⟨m,N,_,hm,heq,hb,h4,hp,hq,hl⟩ := Even.choose n hn ho hd he h3
  have e : (2 * (m : ℤ) ^ 3) ^ 2 + N = 22 * (n : ℤ) := by
    have hs : (N : ℤ) + 4 * (m : ℤ) ^ 6 = 22 * (n : ℤ) := by exact_mod_cast heq
    linear_combination hs
  refine ⟨m,N,e,hl,?_⟩
  intro i j k hi
  let u : Vec := (i,j,k)
  have hu : dot u u = (N : ℤ) := by
    simp only [u,dot]
    exact_mod_cast (by simpa only [sq] using hi : i * i + j * j + k * k = N)
  obtain ⟨x,v,hx,hv,ha⟩ := normalize u _ (unit m hm) (by omega)
  rw [hu] at hv
  have ht : (8 * (2 * (m : ℤ) ^ 3)) ^ 2 ≤ (N : ℤ) := by
    have hh : 256 * (m : ℤ) ^ 6 ≤ (N : ℤ) := by exact_mod_cast hb
    linear_combination hh
  exact found_fit x v m N hv h4 ht ha (surface x v (required v N hv hp hq) (by omega) (all_faces
    x hx))

end Sun273568.Geo
