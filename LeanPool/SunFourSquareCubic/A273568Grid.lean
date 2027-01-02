/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568GridLift
public import LeanPool.SunFourSquareCubic.A273568StripTotal
public import LeanPool.SunFourSquareCubic.A273568Select

/-! # Grid -/

@[expose] public section

namespace Sun273568.Grid
open Geo Strips Rotation273568


lemma params (p : ℕ) (s : Bool) (h : cost p s ≠ 0) :
    0 < 15 * (p : ℤ) ∧ IsCoprime 11 (15 * (p : ℤ)) := by
  unfold cost at h
  split at h <;> first | contradiction | exact ⟨by decide, Int.isCoprime_iff_gcd_eq_one.mpr (by
    decide)⟩

lemma square_cut {v : Vec} {n m q N : ℕ} {s : Bool} {H : ℤ}
    (hv : dot v v = (N : ℤ)) (e : N + 4 * m ^ 6 = 22 * n) (hd : (q : ℤ) ∣ H)
    (h : Root n m q s) : Square (cut H v) q s := by
  obtain ⟨j,hj,hs,hr⟩ := h
  have hh : N + j ^ 2 + 4 * m ^ 6 ≡ 4 * m ^ 6 [MOD q] := by
    rw [add_right_comm,e]
    exact hr
  have hz : N + j ^ 2 ≡ 0 [MOD q] := Nat.ModEq.add_right_cancel' (4 * m ^ 6) (by simpa using hh)
  have hq := (cut_dot H v v).of_dvd hd
  rw [hv] at hq
  refine ⟨j,hj,hs,(hq.add_right _).trans ?_⟩
  exact Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast (Nat.modEq_zero_iff_dvd.mp hz))

lemma local_cut {v : Vec} {n m p N : ℕ} {s : Bool}
    (hv : dot v v = (N : ℤ)) (e : N + 4 * m ^ 6 = 22 * n) (h6 : n % 6 = 4)
    (hm : m % 3 ≠ 0) (h5 : Root n m 5 s) (hp : Root n m p true) :
    Local (cut (15 * p) v) p s := by
  refine ⟨by simp [cut],?_,square_cut hv e ⟨3 * (p : ℤ),by ring⟩ h5,
    square_cut hv e ⟨15,by ring⟩ hp⟩
  have hq := (cut_dot (15 * p) v v).of_dvd (show (3 : ℤ) ∣ 15 * p from ⟨5 * (p : ℤ),by ring⟩)
  rw [hv] at hq
  have ht : m ^ 6 % 3 = 1 := by
    rw [Nat.pow_mod]
    rcases (show m % 3 = 1 ∨ m % 3 = 2 by omega) with h|h <;> rw [h]
  exact hq.trans (by unfold Int.ModEq; omega)

/-- The only remaining geometric input on the even side. -/
def RotationTables : Prop :=
  ∀ p : ℕ, ∀ s : Bool, cost p s ≠ 0 →
  ∀ x ∈ labels, ∀ z : Vec, Local z p s →
    Faces (cost p s) (15 * (p : ℤ)) x z

theorem chosen (tabs : RotationTables) (n : ℕ) (h6 : n % 6 = 4)
    (hc : Choice n) : Good n := by
  obtain ⟨m,p,s,hc,h3,h11,ha,h5,hp,hsize⟩ := hc
  let C := cost p s
  have hc' : 0 < C := Nat.pos_of_ne_zero hc
  have hm : 0 < m := by omega
  rw [mul_add,add_mul,mul_one] at hsize
  let N := 22 * n - 4 * m ^ 6
  have he : N + 4 * m ^ 6 = 22 * n := by unfold N; omega
  have hb : 4 * C ^ 2 * m ^ 6 ≤ N := by unfold N C; omega
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hb
  have hh : (2 * (m : ℤ) ^ 3) ^ 2 + (N : ℤ) = 22 * (n : ℤ) := by
    have eq : (N : ℤ) + 4 * (m : ℤ) ^ 6 = 22 * (n : ℤ) := by exact_mod_cast he
    linear_combination eq
  have ht : ((C : ℤ) * (2 * (m : ℤ) ^ 3)) ^ 2 ≤ (N : ℤ) := by
    have eq : 4 * (C : ℤ) ^ 2 * (m : ℤ) ^ 6 ≤ (N : ℤ) := by exact_mod_cast hb
    linear_combination eq
  rw [show (22 * n + 512 - (4 * m ^ 6) % 512) % 512 = N % 512 by omega] at ha
  obtain ⟨i,j,k,hi⟩ := OMAmo302507R1H1Legendre.legendre_three_squares N (Sun273568.Even.leg N ha)
  let u : Vec := (i,j,k)
  have hu : dot u u = (N : ℤ) := by
    simp only [u,dot]
    exact_mod_cast (by simpa only [sq] using hi : i * i + j * j + k * k = N)
  obtain ⟨x,v,hx,hv,hal⟩ := normalize u _ (unit m h11) (by omega)
  rw [hu] at hv
  have faces := tabs p s hc x hx _ (local_cut hv he h6 h3 h5 hp)
  obtain ⟨hd,hcop⟩ := params p s hc
  exact fits_good hh (Grid.lift hv (by omega) (by exact_mod_cast hc') hd hcop ht hal
    (Grid.surface (by omega) faces))

theorem even (tabs : RotationTables) : EvenOne := by
  intro n hn h6 hd he _
  rcases sieve n hn h6 hd he with h|⟨k,hk,h⟩
  · exact chosen tabs n h6 h
  subst n
  simp only [witnessTest,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨ww k,wx k,wy k,wz k,h.1,by unfold wx; omega,
    by unfold wy; omega,by unfold wz; omega,wm k,h.2⟩

theorem conditional (tables : RotationTables) (labelsCovered : Field.LabelCoverage) :
    ∀ n : ℕ, ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧
      0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2 * y - 4 * z = 2 * (m : ℤ) ^ 3 :=
  Field.conditional (even tables) labelsCovered

end Sun273568.Grid
