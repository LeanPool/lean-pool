/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568SieveInterval0
public import LeanPool.SunFourSquareCubic.A273568SieveInterval5
public import LeanPool.SunFourSquareCubic.A273568SieveInterval10
public import LeanPool.SunFourSquareCubic.A273568SieveInterval15
public import LeanPool.SunFourSquareCubic.A273568SieveInterval20
public import LeanPool.SunFourSquareCubic.A273568SieveInterval25
public import LeanPool.SunFourSquareCubic.A273568SieveInterval30
public import LeanPool.SunFourSquareCubic.A273568SieveInterval35
public import LeanPool.SunFourSquareCubic.A273568SieveInterval40

/-! # Sieve -/

@[expose] public section

namespace Sun273568

theorem sieve_check : through 45 &&& full = full := by
  rw [show 45 = 40 + 5 from rfl, through_append_range,
    Nat.and_or_distrib_right, sieveMaskFrom40_checked]
  rw [show 40 = 35 + 5 from rfl, through_append_range,
    Nat.and_or_distrib_right, sieveMaskFrom35_checked]
  rw [show 35 = 30 + 5 from rfl, through_append_range,
    Nat.and_or_distrib_right, sieveMaskFrom30_checked]
  rw [show 30 = 25 + 5 from rfl, through_append_range,
    Nat.and_or_distrib_right, sieveMaskFrom25_checked]
  rw [show 25 = 20 + 5 from rfl, through_append_range,
    Nat.and_or_distrib_right, sieveMaskFrom20_checked]
  rw [show 20 = 15 + 5 from rfl, through_append_range,
    Nat.and_or_distrib_right, sieveMaskFrom15_checked]
  rw [show 15 = 10 + 5 from rfl, through_append_range,
    Nat.and_or_distrib_right, sieveMaskFrom10_checked]
  rw [show 10 = 5 + 5 from rfl, through_append_range,
    Nat.and_or_distrib_right, sieveMaskFrom5_checked]
  rw [show 5 = 0 + 5 from rfl, through_append_range,
    Nat.and_or_distrib_right, sieveMaskFrom0_checked]
  decide +kernel

theorem bits_sound (f : Nat → Bool) (p i : Nat)
    (h : (bits f p).testBit i = true) : i < p ∧ f i = true := by
  induction p with
  | zero => simp [bits] at h
  | succ p ih =>
    rw [bits, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨Nat.lt_succ_of_lt (ih h).1,(ih h).2⟩
    split at h
    next hf =>
      simp only [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at h
      subst i
      exact ⟨Nat.lt_succ_self p,hf⟩
    next => simp at h

theorem repeat_sound (p : Nat) (f : Nat → Bool) (k i : Nat)
    (h : (repeatBits p (bits f p) k).testBit i = true) : f (i % p) = true := by
  induction k generalizing i with
  | zero =>
    have hb := bits_sound f p i h
    rw [Nat.mod_eq_of_lt hb.1]
    exact hb.2
  | succ k ih =>
    simp only [repeatBits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hle,h⟩
    · exact ih i h
    · have e := ih _ h
      rwa [Nat.sub_mul_mod hle] at e

/-- Existence of a bounded modular square root with optional nonvanishing. -/
def Root (n m p : Nat) (strict : Bool) : Prop :=
  ∃ j : Nat, j < p ∧ (strict = true → j ≠ 0) ∧
    (22 * n + j ^ 2) % p = (4 * m ^ 6) % p

theorem decode (n m p k : Nat) (s : Bool) (hp : p ∣ 3231615)
    (h : (qrMask p m k s).testBit (n % 3231615) = true) : Root n m p s := by
  have hh := repeat_sound p (fun i => qr p m i s) k (n % 3231615) h
  rw [Nat.mod_mod_of_dvd n hp] at hh
  simp only [qr, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨j,hj,hs,he⟩ := hh
  refine ⟨j,hj,?_,?_⟩
  · intro e
    subst s
    simpa using hs
  rw [Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod] at he
  exact he

/-- The combinations of prime-wise roots that the coverage argument accepts. -/
def Pattern (R : Nat → Bool → Prop) : Prop :=
  ((R 3 true ∧ R 5 true) ∧ (((R 17 true ∨ R 19 true) ∨ R 23 true) ∨ R 29 true)) ∨
  ((R 3 false ∧ R 5 false) ∧
    ((((R 17 true ∨ R 19 true) ∧ (R 23 true ∨ R 29 true)) ∨
      (R 17 true ∧ R 19 true)) ∨ (R 23 true ∧ R 29 true)))

theorem good_sound (n m : Nat) (h : (goodBits m).testBit (n % 3231615) = true) :
    Pattern (Root n m) := by
  have ha := decode n m 17 18 true (by decide)
  have hb := decode n m 19 18 true (by decide)
  have hc := decode n m 23 18 true (by decide)
  have hd := decode n m 29 17 true (by decide)
  have hf := decode n m 3 21 true (by decide)
  have hg := decode n m 5 20 true (by decide)
  have hu := decode n m 3 21 false (by decide)
  have hv := decode n m 5 20 false (by decide)
  simp only [goodBits, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨⟨f,g⟩,e⟩ | ⟨⟨u,v⟩,e⟩
  · exact Or.inl ⟨⟨hf f,hg g⟩, Or.imp (Or.imp (Or.imp ha hb) hc) hd e⟩
  · refine Or.inr ⟨⟨hu u,hv v⟩,?_⟩
    rcases e with (⟨x,y⟩ | ⟨x,y⟩) | ⟨x,y⟩
    · exact Or.inl (Or.inl ⟨Or.imp ha hb x, Or.imp hc hd y⟩)
    · exact Or.inl (Or.inr ⟨ha x,hb y⟩)
    · exact Or.inr ⟨hc x,hd y⟩

theorem through_sound (n k : Nat) (h : (through k).testBit (n % 3231615) = true) :
    ∃ m, 1 ≤ m ∧ m ≤ k ∧ m % 11 ≠ 0 ∧ Pattern (Root n m) := by
  induction k with
  | zero => simp [through] at h
  | succ k ih =>
    rw [through, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨m,h1,h2,h3,h4⟩ := ih h
      exact ⟨m,h1,Nat.le_succ_of_le h2,h3,h4⟩
    split at h
    next => simp at h
    next hn => exact ⟨k + 1,Nat.succ_pos k,Nat.le_refl _,hn,good_sound n (k + 1) h⟩

theorem residue_coverage (n : Nat) :
    ∃ m, 1 ≤ m ∧ m ≤ 45 ∧ m % 11 ≠ 0 ∧ Pattern (Root n m) := by
  have hfull : full.testBit (n % 3231615) = true := by
    have hall (i j : Nat) (hij : j < i) : ((1 <<< i) - 1 : Nat).testBit j = true := by
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hij
    exact hall _ _ (Nat.mod_lt _ (by decide))
  have h := congrArg (fun z : Nat => z.testBit (n % 3231615)) sieve_check
  change (through 45 &&& full).testBit (n % 3231615) = _ at h
  rw [Nat.testBit_and, hfull, Bool.and_true] at h
  exact through_sound n 45 h

end Sun273568
