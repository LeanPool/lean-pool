/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568RangeUnscaled

/-! # Finite coverage after scaling by sixteen -/

@[expose] public section

namespace Sun273568.D

lemma direct_two (n b d : ℕ) (hb : base2.testBit b = true)
    (e : n = b + 2 * d ^ 2) : Direct (16 * n) := by
  rw [base2,computed] at hb
  obtain ⟨m,z,y,s,hs,hy⟩ := make_sound _ _ _ _ _ _ hb
  apply direct_sixteen n m y z d s
  · have : (s : ℤ) + y = 2 * (m : ℤ) ^ 3 + 2 * z := by exact_mod_cast hs
    omega
  · omega
  · rw [e,hy]
    push_cast
    rfl

lemma extra_two (n : ℕ) (h : extra2.testBit n = true) : Direct (16 * n) := by
  simp only [extra2,Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,
    Nat.testBit_two_pow,decide_eq_true_eq] at h
  rcases h with ((((rfl|rfl)|rfl)|rfl)|rfl)|rfl
  · exact ⟨0,2,2,0,2,by decide⟩
  · exact ⟨0,10,2,12,-6,by decide⟩
  · exact ⟨0,10,2,16,-6,by decide⟩
  · exact ⟨2,16,0,20,-8,by decide⟩
  · exact ⟨0,2,10,16,18,by decide⟩
  · exact ⟨0,2,10,24,18,by decide⟩

lemma pair_bit (a b n : ℕ) (hn : n ≤ 142000000) (h : n % 240 = a ∨ n % 240 = b) :
    (pair a b).testBit n = true := by
  apply tile_complete _ _ _ _ (by norm_num; omega)
  simp only [Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,
    Nat.testBit_two_pow,decide_eq_true_eq]
  exact Or.imp Eq.symm Eq.symm h

lemma need_two (n : ℕ) (hn : n ≤ 2250000 ∨ Extra (16 * n)) (hd : ¬4 ∣ n) :
    need2.testBit n = true ∧ n < 142000001 := by
  simp only [need2,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,low_bit]
  rcases hn with hn|⟨a,ha,he⟩
  · have all : ∀ i : Fin 4, i.val ≠ 0 → (14 : ℕ).testBit i.val = true := by decide
    exact ⟨.inl (.inl (.inl ⟨tile_complete _ _ _ _ (by norm_num; omega)
      (all ⟨n % 4,by omega⟩ (by dsimp; omega)),by omega⟩)),by omega⟩
  · have : a = n := by omega
    subst a
    rcases he with ⟨e,f⟩ | ⟨e,f⟩ | ⟨e,f⟩
    · exact ⟨.inl (.inl (.inr ⟨pair_bit _ _ _ f e,by omega⟩)),by omega⟩
    · exact ⟨.inl (.inr ⟨pair_bit _ _ _ (by omega) e,by omega⟩),by omega⟩
    · exact ⟨.inr ⟨pair_bit _ _ _ (by omega) (.inl e),by omega⟩,by omega⟩

lemma range_two (n l u i j k t : ℕ) (h : need2.testBit n = true)
    (e : ((shift2 i ||| (tree base2 k j <<< t) ||| extra2) &&&
      (need2 &&& span l u)) = (need2 &&& span l u))
    (et : t = 2 * j ^ 2) (hl : l ≤ n) (hu : n < u) : Direct (16 * n) := by
  have hr : (need2 &&& span l u).testBit n = true := by
    rw [Nat.testBit_and,Bool.and_eq_true,span,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,low_bit]
    exact ⟨h,hl,by omega⟩
  have hx := apply_mask _ _ _ e hr
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_or,Bool.or_eq_true] at hx
  rcases hx with (h1|h2)|h3
  · obtain ⟨b,d,hb,he⟩ := shifted base2 11 i n h1
    exact direct_two _ _ _ hb he
  · subst t
    obtain ⟨b,d,hb,he⟩ := shifted base2 k j n h2
    exact direct_two _ _ _ hb he
  · exact extra_two n h3

end Sun273568.D
