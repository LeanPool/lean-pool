/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568RangeBitsets

/-! # Finite coverage without scaling -/

@[expose] public section

namespace Sun273568.D

lemma direct_one (n b d : ℕ) (hb : base1.testBit b = true)
    (e : n = b + 2 * d ^ 2) : Direct n := by
  obtain ⟨m,z,y,s,hs,hy⟩ := make_sound 393216 364 328 1 8 b hb
  refine ⟨m,y,z,d,s,?_,by omega,?_⟩
  · have : (s : ℤ) + y = (m : ℤ) ^ 3 + 2 * z := by
      rw [one_mul] at hs
      exact_mod_cast hs
    omega
  · rw [e,hy]
    push_cast
    rfl

lemma small_unscaled (n : ℕ) (hn : n ≤ 36000000) (hd : ¬16 ∣ n) : Direct n := by
  have h : need1.testBit n = true := by
    rw [need1,Nat.testBit_and,Bool.and_eq_true,low_bit]
    refine ⟨tile_complete _ _ _ _ (by norm_num; omega) ?_,by omega⟩
    have all : ∀ i : Fin 16, i.val ≠ 0 → (65534 : ℕ).testBit i.val = true := by decide
    exact all ⟨n % 16,by omega⟩ (by dsimp; omega)
  have hit := apply_mask _ _ n test1 h
  rw [shift1,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_or,Bool.or_eq_true] at hit
  rcases hit with (h1|h2)|hex
  · obtain ⟨b,d,hb,e⟩ := tree_sound _ _ _ _ h1
    exact direct_one n b d hb (by simpa using e)
  · obtain ⟨j,hj,ej⟩ := unshift _ _ _ h2
    obtain ⟨b,d,hb,e⟩ := tree_sound _ _ _ _ hj
    norm_num at e
    exact direct_one n b d hb (by omega)
  · simp only [extra1,Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,
      Nat.testBit_two_pow,decide_eq_true_eq] at hex
    rcases hex with rfl|rfl
    · exact ⟨0,3,1,1,-1,by decide⟩
    · exact ⟨0,3,0,8,-3,by decide⟩

end Sun273568.D
