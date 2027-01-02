/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568GeoDefs

/-! # Geo Bits -/

@[expose] public section

namespace Sun273568.Geo

theorem base_true (p i : Nat) (f : Nat → Bool) (hi : i < p) (h : f i = true) :
    (bits f p).testBit i = true := by
  induction p with
  | zero => omega
  | succ p ih =>
    rw [bits,Nat.testBit_or,Bool.or_eq_true]
    by_cases he : i = p
    · subst i
      right
      simp [h,Nat.one_shiftLeft]
    · exact .inl (ih (by omega))

theorem repeat_true (p k i : Nat) (f : Nat → Bool) (hi : i < p * 2 ^ k) (h : f (i % p) = true) :
    (repeatBits p (bits f p) k).testBit i = true := by
  induction k generalizing i with
  | zero =>
    simp at hi
    rw [Nat.mod_eq_of_lt hi] at h
    exact base_true p i f hi h
  | succ k ih =>
    rw [repeatBits,Nat.testBit_or,Bool.or_eq_true]
    by_cases he : i < p * 2 ^ k
    · exact .inl (ih i he h)
    · right
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
      rw [Nat.pow_succ,← Nat.mul_assoc] at hi
      refine ⟨by omega,ih _ (by omega) ?_⟩
      rwa [Nat.sub_mul_mod (by omega : p * 2 ^ k ≤ i)]

/-- The numerical pack parameter for the geo bits construction. -/
def pack (p : Nat) (v : Vec) : Nat :=
  (v.1 % (p : Int)).toNat + p * ((v.2.1 % (p : Int)).toNat + p * (v.2.2 % (p : Int)).toNat)

/-- The numerical idx parameter for the geo bits construction. -/
def idx (v : Vec) : Nat := (4375 * pack 9 v + 86751 * pack 5 v) % 91125

theorem pack9 (v : Vec) : pack 9 v < 729 ∧ unpack 9 (pack 9 v) = cut 9 v := by
  simp only [unpack,pack,cut,Prod.mk.injEq]
  omega

theorem pack5 (v : Vec) : pack 5 v < 125 ∧ unpack 5 (pack 5 v) = cut 5 v := by
  simp only [unpack,pack,cut,Prod.mk.injEq]
  omega

theorem pack11 (v : Vec) : pack 11 v < 1331 ∧ unpack 11 (pack 11 v) = cut 11 v := by
  simp only [unpack,pack,cut,Prod.mk.injEq]
  omega

theorem indices (v : Vec) : idx v < 91125 ∧ idx v % 729 = pack 9 v ∧ idx v % 125 = pack 5 v := by
  have ha := (pack9 v).1
  have hb := (pack5 v).1
  unfold idx
  omega

private theorem testBit_lowMask (bound index : Nat) :
    ((1 <<< bound) - 1).testBit index = decide (index < bound) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

theorem need (v : Vec) (h : norm9 (pack 9 v) = true) (g : norm5 (pack 5 v) = true) :
    wanted.testBit (idx v) = true := by
  obtain ⟨hi,h9,h5⟩ := indices v
  rw [wanted,Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true,
    testBit_lowMask,decide_eq_true_eq]
  exact ⟨⟨repeat_true _ _ _ _ (by omega) (h9.symm ▸ h : norm9 (idx v % 729) = true),
    repeat_true _ _ _ _ (by omega) (h5.symm ▸ g : norm5 (idx v % 125) = true)⟩,hi⟩

theorem choose_move (l : List Move) (x b r v : Vec) (hw : wanted.testBit (idx v) = true)
    (ha : l.all (valid x b r) = true) (hu : union l &&& wanted = wanted) :
    ∃ a : Move, valid x b r a = true ∧ dot a.d (cut 9 v) % 9 = 0 ∧ dot a.e (cut 5 v) % 5 = 0 := by
  have hh := congrArg (fun t : Nat => t.testBit (idx v)) hu
  change (union l &&& wanted).testBit (idx v) = _ at hh
  rw [Nat.testBit_and,hw,Bool.and_true] at hh
  clear hu
  induction l with
  | nil => simp [union] at hh
  | cons a l ih =>
    rw [List.all_cons,Bool.and_eq_true] at ha
    rw [union,Nat.testBit_or,Bool.or_eq_true] at hh
    rcases hh with hh|hh
    · rw [cover,Nat.testBit_and,Bool.and_eq_true] at hh
      have h9 := repeat_sound _ _ _ _ hh.1
      have h5 := repeat_sound _ _ _ _ hh.2
      rw [(indices v).2.1,plane,(pack9 v).2,beq_iff_eq] at h9
      rw [(indices v).2.2,plane,(pack5 v).2,beq_iff_eq] at h5
      exact ⟨a,ha.1,h9,h5⟩
    · exact ih ha.2 hh

end Sun273568.Geo
