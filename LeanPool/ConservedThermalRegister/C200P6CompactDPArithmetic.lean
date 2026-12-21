/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6MergedNativeModel
public import LeanPool.ConservedThermalRegister.C200DPProtectedInput
public import LeanPool.ConservedThermalRegister.C200P6CompactGaussianCoreReadback
public import LeanPool.ConservedThermalRegister.C200P6TaggedROMReadback

/-! # storage and readout Compact dynamic programming Arithmetic -/

@[expose] public section

namespace C200.P6.Denotation
open C200.Coding C200.Coding.InnerBits
open scoped Function

theorem dpValue_native (a : List Bool) : Denotation.value a = InnerBits.value a :=
  GaussianReadback.value_eq a

theorem dpBits_native (w n : ℕ) : bits w n = word w n :=
  GaussianReadback.bitsOf_eq w n

theorem dpBits_recover (a : List Bool) : bits a.length (InnerBits.value a) = a := by
  induction a with
  | nil => rfl
  | cons x xs
    ih =>
    rw [List.length_cons, InnerBits.value, bits, Public.Routing.bitsOf]
    have lo : (x.toNat + 2 * InnerBits.value xs) % 2 = x.toNat := by cases x <;> simp
    have hi : (x.toNat + 2 * InnerBits.value xs) / 2 = InnerBits.value xs := by
      cases x <;> simp; omega
    change Public.Routing.bitsOf xs.length (InnerBits.value xs) = xs at ih
    rw [lo, hi, ih]
    cases x <;> rfl

private theorem dpBits_take (H w n : ℕ) : (bits w n).take H = bits (min H w) n := by
  induction H generalizing w n with
  | zero => simp [Public.Routing.bitsOf]
  | succ H ih =>
    cases w with
    | zero => simp [Public.Routing.bitsOf]
    | succ w =>
      rw [show min (H + 1) (w + 1) = min H w + 1 by omega]
      simp only [Public.Routing.bitsOf, List.take_succ_cons, ih]

theorem productMeter_exact (a b : List Bool) :
    productMeter a b.length = ((times a b).1.length, (times a b).2) := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    cases x <;>
      simp only [productMeter, List.foldr_cons, show xs.foldr _ (0, 0) = _ from ih, times,
        List.length_cons, Bool.false_eq_true, ite_false, ite_true, (plus_spec ..).2.1,
        (plus_spec ..).2.2]

theorem cappedAccumulate_exact (H : ℕ) (a b s : List Bool) :
    cappedAccumulate H a b s = C200.Protected.Gates.cappedMAC H a b s :=
  by
  rw [C200.Protected.Gates.cappedMAC_exact]
  unfold cappedAccumulate mac
  dsimp only
  rw [productMeter_exact]
  obtain ⟨sumVal, sumLen, sumCost⟩ := plus_spec (times a b).1 s false
  apply Prod.ext
  · have sumVal' :
      InnerBits.value (InnerBits.plus (times a b).1 s false).1 =
        InnerBits.value (times a b).1 + InnerBits.value s :=
      by simpa using sumVal
    simp only [dpValue_native, ← (times_value_width a b).1, ← sumLen, ← sumVal',
      ← dpBits_take, dpBits_recover]
  · simp only [sumCost]

theorem minusMod_exactFee (L : ℕ) (a b : List Bool) (ha : a.length = L) (hb : b.length = L) :
    (minusMod L a b).2 = 9 * L + 1 :=
  by
  simp only [minusMod, (plus_spec ..).2.2, List.length_map, ha, hb, max_self]
  omega

private theorem weightWires_exactFee (L i : ℕ) :
    (weightWires L i).2 = 4 * L + 2 + i * (11 * L + 5) := by
  induction i with
  | zero => simp [weightWires]
  | succ i ih =>
    obtain ⟨_, _, _, h, _⟩ := weightWires_spec L i
    simp only [weightWires]
    rw [ih, minusMod_exactFee L _ _ h (shiftMod_spec ..).2]
    ring

theorem shiftWeight_exactFee (L i : ℕ) :
    (shiftWeight L i).2 = 6 * L + 3 + i * (11 * L + 5) + (L - (i + 1)) :=
  by
  simp only [shiftWeight, weightWires_exactFee]
  omega

theorem dpWeight_native (L i : ℕ) : dpWeight L i = (U3.W L i : U3.G L) :=
  by
  have iterate :
    (fun (s : U3.G L × U3.G L) => (s.2, s.2 - 4 * s.1))^[i] (0, 1) =
      ((U3.F i : U3.G L), (U3.F (i + 1) : U3.G L)) :=
    by
    induction i with
    | zero => simp [U3.F]
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [U3.F]
  change (2 : U3.G L) ^ (L - (i + 1)) * _ = _
  rw [iterate]
  simp [U3.W]

theorem shiftWeight_exactWord (L i : ℕ) : bits L (dpWeight L i).val = (shiftWeight L i).1 :=
  by
  have ⟨data, width, _⟩ := shiftWeight_spec L i
  rw [dpWeight_native, ← data, residue, ZMod.val_natCast, Nat.mod_eq_of_lt]
  · simpa only [width] using dpBits_recover (shiftWeight L i).1
  · simpa only [width] using value_fits (shiftWeight L i).1

theorem dpDigit_native (x : DPSite b) : dpDigit x = C200.Coding.Resource.site x := by
  cases x with
  | none => rfl
  | some x => obtain ⟨j, c⟩ := x; cases c <;> rfl

theorem siteWire_exactFee (L : ℕ) (x : DPSite b) :
    (siteWire L x).2 = if dpDigit x < 0 then 13 * L + 3 else 2 * L + 1 := by
  cases x with
  | none => simp [siteWire, dpDigit]
  | some x =>
    obtain ⟨j, c⟩ := x
    cases c
    · have hn : -((j.val : ℤ) + 1) < 0 := by omega
      simp only [siteWire, dpDigit, Bool.false_eq_true, ite_false, hn, ite_true]
      rw [minusMod_exactFee L _ _ (pad_spec ..).1 (lowCounter_spec ..).2]
      omega
    · have hp : ¬((j.val : ℤ) + 1) < 0 := by omega
      simp [siteWire, dpDigit, hp]

end C200.P6.Denotation
