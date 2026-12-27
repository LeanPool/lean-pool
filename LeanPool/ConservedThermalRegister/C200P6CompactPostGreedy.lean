/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6CompactPostReadback

/-! # storage and readout Compact Post Greedy -/

@[expose] public section

namespace C200.P6.Public.Post
open Finset U3 C200.Coding.InnerScan
open C200.Coding.InnerBits hiding value
open C200.P6.Denotation

theorem value_bits (w n : ℕ) : value (bits w n) = n % 2 ^ w :=
  by
  rw [value_eq, bits_eq_word, word_mod]
  exact (word_spec _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))).1

theorem length_bits (w n : ℕ) : (bits w n).length = w :=
  by
  rw [bits_eq_word, word_mod]
  exact (word_spec _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))).2

theorem plusMod_fee {L : ℕ} {a b : List Bool} (ha : a.length = L) (hb : b.length = L) :
    (plusMod L a b).2 = 8 * L + 1 :=
  by
  simp only [plusMod, (plus_spec ..).2.2, ha, hb, max_self]
  omega

theorem minusMod_fee {L : ℕ} {a b : List Bool} (ha : a.length = L) (hb : b.length = L) :
    (minusMod L a b).2 = 9 * L + 1 :=
  by
  simp only [minusMod, (plus_spec ..).2.2, List.length_map, ha, hb, max_self]
  omega

theorem wireRead_fee {L : ℕ} {a : List Bool} (t : Fin (2 ^ L) → Bool)
    (ha : C200.Coding.InnerBits.value a < 2 ^ L) : (wireRead L t a).2 = romFee L :=
  by
  have r := (wireRead_spec L t a ha).2
  have p := Nat.two_pow_pos L
  change _ = 4 * (2 ^ L - 1)
  omega

theorem wideROM_fee {L H : ℕ} {a : List Bool} (t : Fin (2 ^ L) → List Bool)
    (ha : C200.Coding.InnerBits.value a < 2 ^ L) : (wideROM L H t a).2 = H * romFee L := by
  simp [wideROM, wireRead_fee _ ha]

theorem riskW_exact {L H : ℕ} (t : Fin (2 ^ L) → List Bool) (width : ∀ i, (t i).length = H)
    (x y : Cyclic L) : riskW H t x y = (rivalAt t (x - y), riskFee L H) :=
  by
  apply Prod.ext (riskW_spec H t width x y).1
  have fit : C200.Coding.InnerBits.value (minusMod L (inWord x) (inWord y)).1 < 2 ^ L := by
    rw [diffWordValue]; exact (x - y).val_lt
  simp [riskW, riskFee, minusMod_fee (inWord_spec x).2 (inWord_spec y).2, wideROM_fee _ fit]

theorem total_exact (W n : ℕ) (f : Fin n → List Bool × ℕ) : wideTotal W n f = totalW W n f :=
  by simp [wideTotal, gatedSum_exact, totalW]

theorem duoRisk_exact {L H W : ℕ} (t : Fin (2 ^ L) → List Bool)
    (width : ∀ i, (t i).length = H) (x y : Cyclic L) :
    duoRisk H W t x y =
      (bits W (value (rivalAt t (x - y)) + value (rivalAt t (y - x))),
        2 * riskFee L H + 10 * W + 1) :=
  by
  simp only [duoRisk, riskW_exact t width, addWide, pad_eq_bits, (plus_spec ..).1,
    (plus_spec ..).2.2, length_bits, max_self, Prod.mk.injEq]
  constructor
  · simp only [← value_eq, Bool.toNat_false, add_zero]
    simp only [value_bits]
    simp only [bits_eq_word]
    rw [word_mod W (value (rivalAt t (x - y)) + value (rivalAt t (y - x))),
      word_mod W (value (rivalAt t (x - y)) % 2 ^ W + value (rivalAt t (y - x)) % 2 ^ W)]
    rw [Nat.add_mod_mod, Nat.mod_add_mod]
  · omega

theorem score_exact {L j H W : ℕ} (t : Fin (2 ^ L) → List Bool)
    (width : ∀ i, (t i).length = H) (centers : Vector (Cyclic L) j) (x : Cyclic L) :
    score H W t centers x = bumpWire (j := j) H W t centers.get x := by
  simp only [score, bumpWire, total_exact, duoRisk_exact t width]

theorem gatedSum_width (W n : ℕ) (a : Fin n → List Bool) (g : Fin n → Bool × ℕ) :
    (gatedSum W n a g).1.length = W := by exact length_bits _ _

theorem score_width {L j H W : ℕ} (t : Fin (2 ^ L) → List Bool)
    (centers : Vector (Cyclic L) j) (x : Cyclic L) : (score H W t centers x).1.length = W :=
  by exact gatedSum_width _ _ _ _

theorem minW_exact {A : Type*} (wire W : ℕ) (f : A → List Bool × ℕ)
    (width : ∀ x, (f x).1.length = W) (a : A) (xs : List A) :
    minW wire f a (f a).1 xs =
      (xs.foldl (fun a b => if value (f a).1 ≤ value (f b).1 then a else b) a,
        (xs.map (fun x => (f x).2 + 6 * W + wire + 1)).sum) :=
  by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs
    ih =>
    simp only [minW, (leWire_spec ..).1, (leWire_spec ..).2, width, max_self, ← value_eq,
      List.foldl_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
    by_cases hx : value (f a).1 ≤ value (f x).1 <;> simp [hx, ih]

theorem book_exact {L H W : ℕ} (t : Fin (2 ^ L) → List Bool) (width : ∀ i, (t i).length = H)
    (j : ℕ) : book H W t j = bookGate H W t j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [book, bookGate, ← ih]
    have same :
      score H W t (book H W t j).1 =
        bumpWire (j := j) H W t (fun i : Fin j => (book H W t j).1[i]) :=
      funext (score_exact t width _)
    have bwidth (x : Cyclic L) :
        (bumpWire H W t (fun i : Fin j => (book H W t j).1[i]) x).1.length = W := by
      change (bumpWire H W t (book H W t j).1.get x).1.length = W
      rw [← score_exact t width (book H W t j).1 x]
      exact score_width t (book H W t j).1 x
    simp only [same]
    rw [minW_exact _ W _ bwidth]
    rfl

end C200.P6.Public.Post
