/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6MergedNativeModel
public import LeanPool.ConservedThermalRegister.C200WireLookup
public import LeanPool.ConservedThermalRegister.C200CompactArrayCore

/-! # storage and readout Compact Primitive Readback -/

@[expose] public section

namespace C200.P6.Denotation

/-- Read back binary addition with carry and its linear width charge. -/
def add (a b : List Bool) (carry : Bool) : List Bool × ℕ :=
  let width := max a.length b.length
  (bits (width + 1) (value a + value b + carry.toNat), 6 * width)

/-- Read back comparison with the supplied tie decision and width charge. -/
def compare (a b : List Bool) (tie : Bool) : Bool × ℕ :=
  (decide (value a < value b ∨ (value a = value b ∧ tie = true)), 6 * max a.length b.length)

/-- Reduce the input bit word to a valid address in the read-only table. -/
def romAddress (h : ℕ) (address : List Bool) : Fin (2 ^ h) :=
  ⟨value address % 2 ^ h, Nat.mod_lt _ (Nat.two_pow_pos h)⟩


/-- Read a single bit from the addressed cell and charge its lookup fee. -/
def rom (h : ℕ) (table : Fin (2 ^ h) → Bool) (address : List Bool) : Bool × ℕ :=
  (table (romAddress h address), romFee h)

/-- Read the requested bit prefix from a tagged bank and charge the reads. -/
def taggedBank (h w : ℕ) (table : Fin (2 ^ h) → List Bool) (address : List Bool) :
    List Bool × ℕ :=
  ((table (romAddress h address)).take w, w * (2 * romFee h + 2) + 3 * w + 1)

/-- Read a vector entry and record its indexed access fee. -/
def memoryRead {A : Type u} (w : ℕ) (v : Vector A n) (i : Fin n) : A × ℕ :=
  Public.read w v i v[i]

/-- Store the supplied values and charge their production and storage. -/
def store {A : Type u} (w : ℕ) (xs : List (A × ℕ)) : List A × ℕ :=
  Public.store w xs

/-- Build a vector from charged entries and add the assembly overhead. -/
def assemble {A : Type u} (w n : ℕ) (f : Fin n → A × ℕ) : Vector A n × ℕ :=
  Public.assemble w n f

open C200.Coding.InnerBits (word word_spec plus_spec compareWords compareWords_spec mask_value
  wireRead wireRead_spec lowBit)
open C200.Protected.ArrayCore (readScan read_ok store_data assemble_data)

private theorem value_native (a : List Bool) : value a = C200.Coding.InnerBits.value a := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [value, Public.Routing.value, C200.Coding.InnerBits.value, ih]

private theorem bits_recover (a : List Bool) : bits a.length (value a) = a := by
  induction a with
  | nil => rfl
  | cons x xs
    ih =>
    rw [List.length_cons, value, Public.Routing.value, bits, Public.Routing.bitsOf]
    have lo : (x.toNat + 2 * value xs) % 2 = x.toNat := by cases x <;> simp
    have hi : (x.toNat + 2 * value xs) / 2 = value xs := by cases x <;> simp; omega
    change Public.Routing.bitsOf xs.length (value xs) = xs at ih
    rw [lo, hi, ih]
    cases x <;> rfl

/-- Both output and fee agree, including empty and unequal-width words. -/
theorem add_exact (a b : List Bool) (carry : Bool) :
    add a b carry = C200.Coding.InnerBits.plus a b carry :=
  by
  obtain ⟨v, len, fee⟩ := plus_spec a b carry
  apply Prod.ext
  · simp only [add, value_native, ← len, ← v]
    simp only [← value_native, bits_recover]
  · exact fee.symm

/-- Full exact comparison, including high zero bits and either tie convention. -/
theorem compare_exact (a b : List Bool) (tie : Bool) :
    compare a b tie = compareWords a b tie :=
  by
  obtain ⟨sem, fee⟩ := compareWords_spec a b tie
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simpa only [compare, value_native, decide_eq_true_eq] using sem.symm
  · exact fee.symm

private theorem native_rom_take (h : ℕ) (t : Fin (2 ^ h) → Bool) (a : List Bool) :
    wireRead h t (a.take h) = wireRead h t a := by
  induction h generalizing a with
  | zero => rfl
  | succ h ih =>
    cases a with
    | nil => rfl
    | cons b a =>
      simp only [List.take_succ_cons, wireRead, lowBit, List.headD_cons, List.tail_cons, ih]

/-- The exact tree lookup and its complete fee for every address list.
Extra high bits and missing high bits have their original meanings. -/
theorem rom_exact (h : ℕ) (t : Fin (2 ^ h) → Bool) (a : List Bool) :
    rom h t a = wireRead h t a :=
  by
  rw [← native_rom_take h t a]
  have fit : C200.Coding.InnerBits.value (a.take h) < 2 ^ h :=
    by
    rw [mask_value]
    exact Nat.mod_lt _ (Nat.two_pow_pos h)
  obtain ⟨data, fee⟩ := wireRead_spec h t (a.take h) fit
  apply Prod.ext
  · rw [data]
    apply congrArg t
    apply Fin.ext
    simp only [romAddress, value_native, mask_value]
  · change romFee h = (wireRead h t (a.take h)).2
    have pos := Nat.two_pow_pos h
    change 4 * (2 ^ h - 1) = _
    omega

private theorem readScan_cost_inRange {A : Type u} (w : ℕ) (a : List A) (i : ℕ)
    (fit : i < a.length) : (readScan w a (List.replicate i ())).2 = (i + 1) * (w + 2) := by
  induction a generalizing i with
  | nil => simp at fit
  | cons x a ih =>
    cases i with
    | zero => simp [readScan]
    | succ i =>
      have hi : i < a.length := Nat.lt_of_succ_lt_succ fit
      simp only [List.replicate_succ, readScan, ih _ hi, Nat.add_one_mul]
      omega

/-- The index type guarantees the native addressed word exists.
The calculation includes the full serialized bank and actual unary scan. -/
theorem memoryRead_exact {A : Type u} (w : ℕ) (a : Vector A n) (i : Fin n) (fallback : A) :
    memoryRead w a i = C200.Protected.ArrayCore.read w a i fallback :=
  by
  apply Prod.ext
  · exact (read_ok w a i fallback).1.symm
  · have fit : i.val < a.toList.length := by simp
    simp only [memoryRead, Public.read, C200.Protected.ArrayCore.read,
      readScan_cost_inRange w _ _ fit]

/-- The exact materialized output and successor-by-successor write charges. -/
theorem store_exact {A : Type u} (w : ℕ) (a : List (A × ℕ)) :
    store w a = C200.Protected.ArrayCore.store w a :=
  by
  apply Prod.ext
  · exact (store_data w a).symm
  · induction a with
    | nil => simp [store, Public.store, C200.Protected.ArrayCore.store]
    | cons a as
      ih =>
      simp only [store, Public.store, C200.Protected.ArrayCore.store, List.map_cons, List.sum_cons,
        List.length_cons, Nat.add_one_mul] at ih ⊢
      omega

/-- Both projections of the original vector materialization, including bank
traversal, serialization and unary slot routing. -/
theorem assemble_exact {A : Type u} (w n : ℕ) (f : Fin n → A × ℕ) :
    assemble w n f = C200.Protected.ArrayCore.assemble w n f :=
  by
  apply Prod.ext
  · exact (assemble_data w n f).symm
  · have writes := congrArg Prod.snd (store_exact w (List.ofFn f))
    simpa only [assemble, store, Public.assemble, C200.Protected.ArrayCore.assemble] using
      congrArg (fun cost => cost + n * (w + 2) + n * (n + 1)) writes

theorem variant_add_exact (a b : List Bool) (carry : Bool) :
    Public.Routing.add a b carry = C200.Coding.InnerBits.plus a b carry :=
  add_exact a b carry

theorem variant_compare_exact (a b : List Bool) (tie : Bool) :
    Public.Routing.compareWords a b tie = compareWords a b tie :=
  compare_exact a b tie

theorem variant_rom_exact (h : ℕ) (t : Fin (2 ^ h) → Bool) (a : List Bool) :
    Public.Routing.wireRead h t a = wireRead h t a :=
  rom_exact h t a

theorem variant_read_exact {A : Type u} (w : ℕ) (a : Vector A n) (i : Fin n) (fallback : A) :
    Public.read w a i fallback = C200.Protected.ArrayCore.read w a i fallback :=
  memoryRead_exact w a i fallback

theorem variant_store_exact {A : Type u} (w : ℕ) (a : List (A × ℕ)) :
    Public.store w a = C200.Protected.ArrayCore.store w a :=
  store_exact w a

theorem variant_assemble_exact {A : Type u} (w n : ℕ) (f : Fin n → A × ℕ) :
    Public.assemble w n f = C200.Protected.ArrayCore.assemble w n f :=
  assemble_exact w n f

end C200.P6.Denotation
