/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Criterion

/-! # Locate -/

@[expose] public section

namespace Sun273568.Batch

/-- A tested block and row supplying the requested residue-class starting point. -/
def Starts (m r : Nat) : Prop :=
  ∃ b : Block, ∃ i, test b = true ∧ i < b.w ∧
    read i b.first < 106463231 ∧ read i b.first % 2 = 1 ∧
    260 * m ^ 6 ≤ 22 * (read i b.first + 6463230 * b.h) ∧ read i b.first % 3231615 = r

/-- The located condition used in the locate argument. -/
def Located (m : Nat) (a : Mask) : Prop :=
  ∀ j, a.2.testBit j = true → Starts m (a.1 + j)

theorem empty (m : Nat) : Located m (3231615,0) := by
  intro j hj
  simp at hj

theorem single (m : Nat) (b : Block) (hb : test b = true) (i : Nat) :
    Located m (row m b i) := by
  unfold row
  dsimp only
  split
  next h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    intro j hj
    have e : j = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hj
    subst j
    exact ⟨b,i,hb,h.1.1.1,h.1.1.2,h.1.2,h.2,rfl⟩
  next => exact empty m

theorem combine (m : Nat) (x y : Mask) (hx : Located m x) (hy : Located m y) :
    Located m (merge x y) := by
  intro j h
  simp only [merge] at h ⊢
  split at h
  next hle =>
    simp only [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h|⟨hj,h⟩
    · exact hx j h
    rw [show x.1 + j = y.1 + (j - (y.1 - x.1)) by omega]
    exact hy _ h
  next => simp at h

theorem locate (m : Nat) (b : Block) (hb : test b = true) (k i : Nat) :
    Located m (cover m b k i) := by
  induction k generalizing i with
  | zero => exact single m b hb i
  | succ k ih =>
    rw [cover]
    split
    · exact combine m _ _ (ih i) (ih _)
    · exact empty m

theorem origin {m : Nat} {x : Mask} (h : Located m x) : Ready m (move x) := by
  intro r hr
  rw [move,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hr
  have hs := h _ hr.2
  rw [Nat.add_sub_of_le hr.1] at hs
  exact hs

theorem piece {m k i : Nat} {b : Block} {a : Mask}
    (hb : test b = true) (ha : cover m b k i = a) : Ready m (move a) := by
  subst a
  exact origin (locate m b hb k i)

theorem join {m x y : Nat} (hx : Ready m x) (hy : Ready m y) : Ready m (x ||| y) := by
  intro r h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (hx r) (hy r)

theorem noneReady (m : Nat) : Ready m 0 := by
  intro r h
  simp at h

theorem grouped (m : Nat) (g : List Block) (hg : g.all test = true) :
    Ready m (union m g) := by
  induction g with
  | nil => exact noneReady m
  | cons b bs ih =>
    rw [List.all_cons,Bool.and_eq_true] at hg
    exact join (origin (locate m b hg.1 15 0)) (ih hg.2)

theorem consRows {lo x : Nat} {xs : List Nat}
    (h : Ready (lo + 1) x) (hs : AllRows (lo + 1) xs) : AllRows lo (x::xs) := by
  rw [AllRows]
  exact ⟨h,hs⟩

theorem noRows (lo : Nat) : AllRows lo [] := by rw [AllRows]; trivial

theorem full_at (i : Nat) (hi : i < 3231615) : full.testBit i = true := by
  have aux (a j : Nat) (h : j < a) : ((1 <<< a) - 1 : Nat).testBit j = true := by
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true h
  exact aux _ _ hi

theorem last_hit (r : Nat) (hr : r < 3231615) : (through 45).testBit r = true := by
  have h : (through 45 &&& full).testBit r = true := by rw [sieve_check,full_at r hr]
  rw [Nat.testBit_and,full_at r hr,Bool.and_true] at h
  exact h

/-- Either an earlier cutoff already applies or there is a checked progression
    for this residue at a later value whose mask reaches it. -/
theorem descend (lo : Nat) (xs : List Nat) (r : Nat) (hr : r < 3231615)
    (h : passes lo xs = true) (ht : AllRows lo xs)
    (hh : (through (lo + xs.length)).testBit r = true) :
    (through lo).testBit r = true ∨
      ∃ k, k ≤ lo + xs.length ∧ (through k).testBit r = true ∧ Starts k r := by
  induction xs generalizing lo with
  | nil => exact .inl hh
  | cons a xs ih =>
    rw [AllRows] at ht
    simp only [passes,Bool.and_eq_true,beq_iff_eq] at h
    have e : lo + (a::xs).length = lo + 1 + xs.length := by simp; omega
    rw [e] at hh ⊢
    rcases ih (lo + 1) h.2 ht.2 hh with hhit|hd
    · have hbit : (through (lo + 1) &&& full).testBit r = true := by
        rw [Nat.testBit_and,full_at r hr,hhit]; rfl
      have eq := congrArg (fun t : Nat => t.testBit r) h.1
      change ((through (lo + 1) &&& full) &&& (through lo ||| a)).testBit r =
        (through (lo + 1) &&& full).testBit r at eq
      rw [Nat.testBit_and,hbit,Nat.testBit_or,Bool.true_and,Bool.or_eq_true] at eq
      exact eq.imp_right (fun ha => ⟨lo + 1,by omega,hhit,ht.1 r ha⟩)
    · exact .inr hd

end Sun273568.Batch
