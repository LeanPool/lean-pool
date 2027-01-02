/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Chunks
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Ring

/-! # Strip Proof -/

@[expose] public section

namespace Sun273568.Strips
open Sun273568.Even


/-- The choice condition used in the strip proof argument. -/
def Choice (n : ℕ) : Prop :=
  ∃ m p : ℕ, ∃ s : Bool, cost p s ≠ 0 ∧ m % 3 ≠ 0 ∧ m % 11 ≠ 0 ∧
    allowed ((22 * n + 512 - (4 * m ^ 6) % 512) % 512) = true ∧
    Root n m 5 s ∧ Root n m p true ∧ 4 * (1 + (cost p s) ^ 2) * m ^ 6 ≤ 22 * n

/-- The covered condition used in the strip proof argument. -/
def Covered (n : ℕ) : Prop := Choice n ∨ ∃ k, wn k = n ∧ witnessTest k = true

lemma qr_sound {p m v : ℕ} {s : Bool} (h : qr p m v s = true) : Root v m p s := by
  simp only [qr, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨j,hj,hs,he⟩ := h
  refine ⟨j,hj,?_,he⟩
  intro e
  subst s
  simpa using hs

lemma union_sound {f : ℕ → ℕ} {L : List ℕ} {i : ℕ}
    (h : (unionBits f L).testBit i = true) : ∃ d, (f d).testBit i = true := by
  induction L with
  | nil => simp [unionBits] at h
  | cons a L ih =>
    rw [unionBits,Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim (fun e => ⟨a,e⟩) ih

lemma repeat_index {p x i k : ℕ} (h : (repeatBits p x k).testBit i = true)
    (hb : ∀ j, x.testBit j = true → j < p) : x.testBit (i % p) = true := by
  induction k generalizing i with
  | zero =>
    change x.testBit i = true at h
    rwa [Nat.mod_eq_of_lt (hb i h)]
  | succ k ih =>
    simp only [repeatBits,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h|⟨hle,h⟩
    · exact ih h
    · have e := ih h
      rwa [Nat.sub_mul_mod hle] at e

lemma tile_sound {v p d i : ℕ} (h : (tile v p d).testBit (i % p) = true) :
    Choice (v + 3840 * i) := by
  unfold tile at h
  dsimp only at h
  split at h
  next ok =>
    let b := d / 256
    let m := d % 256
    let s := two v m
    change pass v p m b = true at ok
    simp only [pass, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨hc,h3⟩,h11⟩,ha⟩,h5⟩,hbound⟩,hshift⟩ := ok
    rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight,seed_ok p s hc] at h
    have hh := repeat_sound p (fun j => qr p 0 (3840 * j) true) 1 _ h.1
    obtain ⟨j,hj,hn,he⟩ := qr_sound hh
    have hd : (i % p + b) % p ≡ i + b [MOD p] :=
      (Nat.mod_modEq _ _).trans ((Nat.mod_modEq i p).add_right b)
    have hz : 22 * (3840 * (i + b)) + j ^ 2 ≡ 0 [MOD p] := by
      refine (((hd.mul_left 3840).mul_left 22).add_right (j ^ 2)).symm.trans ?_
      rw [Nat.add_comm (i % p) b]
      exact he
    have hs : 22 * 3840 * b + 4 * m ^ 6 ≡ 22 * v [MOD p] := hshift
    refine ⟨m,p,s,hc,h3,h11,?_,?_,⟨j,hj,hn,?_⟩,?_⟩
    · rwa [show (22 * (v + 3840 * i) + 512 - (4 * m ^ 6) % 512) % 512 =
          (22 * v + 512 - (4 * m ^ 6) % 512) % 512 by omega]
    · obtain ⟨l,hl,hl0,hlv⟩ := qr_sound h5
      exact ⟨l,hl,hl0,by omega⟩
    · change 22 * (v + 3840 * i) + j ^ 2 ≡ 4 * m ^ 6 [MOD p]
      rw [show 22 * (v + 3840 * i) + j ^ 2 = 22 * v + (22 * 3840 * i + j ^ 2) by ring]
      refine (hs.symm.add_right _).trans ?_
      rw [show 22 * 3840 * b + 4 * m ^ 6 + (22 * 3840 * i + j ^ 2) =
           (22 * (3840 * (i + b)) + j ^ 2) + 4 * m ^ 6 by ring]
      simpa using hz.add_right (4 * m ^ 6)
    · exact Nat.le_trans hbound (by omega)
  next => simp at h

lemma row_sound {v i : ℕ} {r : Row} (h : (row v r).testBit (i % r.1) = true) :
    Choice (v + 3840 * i) := by
  obtain ⟨d,hd⟩ := union_sound h
  exact tile_sound hd

lemma row_small (v : ℕ) (r : Row) (i : ℕ) (h : (row v r).testBit i = true) : i < r.1 := by
  obtain ⟨d,hd⟩ := union_sound h
  unfold tile at hd
  dsimp only at hd
  split at hd
  · rw [Nat.testBit_and,Bool.and_eq_true,low,Nat.one_shiftLeft,
      Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hd
    exact hd.2
  · simp at hd

lemma bands_sound {v w i : ℕ} {rows : List Row}
    (h : (bands v w rows).testBit i = true) : Choice (v + 3840 * i) := by
  induction rows with
  | nil => simp [bands] at h
  | cons a L ih =>
    rw [bands,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact row_sound (repeat_index h (row_small v a))
    · exact ih h

lemma inside {v i : ℕ} {b : Band} (h : cover v b = true) (hi : i < b.1) :
    Covered (v + 3840 * i) := by
  have hlow : (low b.1).testBit i = true := by
    rw [low,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact hi
  simp only [cover,beq_iff_eq] at h
  have e := congrArg (fun x : ℕ => x.testBit i) h
  simp only [Nat.testBit_and,hlow,Bool.and_true,Nat.testBit_or,Bool.or_eq_true] at e
  rcases e with e|e
  · exact Or.inl (bands_sound e)
  obtain ⟨k,hk⟩ := union_sound e
  unfold direct at hk
  dsimp only at hk
  split at hk
  next he =>
    simp only [Bool.and_eq_true,beq_iff_eq] at he
    rw [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at hk
    subst i
    exact .inr ⟨k,he.1.2,he.2⟩
  next => simp at hk

/-- The forever data for the strip proof construction. -/
def Forever (v : ℕ) := ∀ i : ℕ, Covered (v + 3840 * i)

lemma step {v : ℕ} {b : Band} (h : cover v b = true)
    (more : Forever (v + 3840 * b.1)) : Forever v := by
  intro i
  by_cases hi : i < b.1
  · exact inside h hi
  have e := more (i - b.1)
  rwa [show v + 3840 * b.1 + 3840 * (i - b.1) = v + 3840 * i by omega] at e

theorem scan_sound {r : Row} {v : ℕ} {bs : List Band} (h : scan r v bs = true) :
    Forever v := by
  induction bs generalizing v with
  | nil =>
    simp only [scan,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
    intro i
    apply Or.inl
    apply row_sound (r:=r)
    rw [h.2,low,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact Nat.mod_lt _ (Nat.pos_of_ne_zero h.1)
  | cons b bs ih =>
    rw [scan,Bool.and_eq_true] at h
    exact step h.1 (ih h.2)

theorem chain_sound {v : ℕ} (h : Chain v) : Forever v := by
  induction h with
  | last h => exact scan_sound h
  | @more v stop bs h _ ih =>
    induction bs generalizing v with
    | nil =>
      rw [chunk,beq_iff_eq] at h
      exact h.symm ▸ ih
    | cons b bs ih' =>
      rw [chunk,Bool.and_eq_true] at h
      exact step h.1 (ih' h.2)

end Sun273568.Strips
