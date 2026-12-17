/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6CompactPostRank

/-! # storage and readout Compact Post Carry -/

@[expose] public section

namespace C200.P6.Public.Post
open Finset U3 C200.Coding C200.Coding.InnerScan
open C200.Coding.InnerBits hiding value
open C200.P6.Denotation

private theorem signedIndex_bits (L i J : ℕ) :
    (signedIndex L i J).1 = bits L ((i : Cyclic L) - (J : Cyclic L)).val :=
  by
  let a := (signedIndex L i J).1
  have facts := signedIndex_spec L i J
  have fit : C200.Coding.InnerBits.value a < 2 ^ L := by rw [← facts.2.1]; apply value_fits
  have val : C200.Coding.InnerBits.value a = ((i : Cyclic L) - (J : Cyclic L)).val :=
    by
    have eq := congrArg ZMod.val facts.1
    change ((C200.Coding.InnerBits.value a : ℕ) : G L).val = _ at eq
    rwa [ZMod.val_natCast_of_lt fit] at eq
  change a = _
  have al : a.length = L := facts.2.1
  calc
    a = pad L a := by simp [pad, ← al]
    _ = _ := by rw [pad_eq_bits, val]

private theorem carryGate_fee {L : ℕ} (J i j : ℕ) (g h x : Cyclic L) :
    (carryGate J i j g h x).2 =
      2 * (9 * L + 1) + (mulProfile (bits L ((i : Cyclic L) - (J : Cyclic L)).val) L).2 +
              (mulProfile (bits L ((j : Cyclic L) - (J : Cyclic L)).val) L).2 +
            2 * (2 * L + 1) +
          (8 * L + 1) +
        (12 * L + 1) :=
  by
  have signedFee (i : ℕ) : (signedIndex L i J).2 = 9 * L + 1 :=
    minusMod_fee (lowCounter_spec ..).2 (lowCounter_spec ..).2
  have fee (i : ℕ) (y : Cyclic L) :
    (timesMod L (signedIndex L i J).1 (inWord y)).2 =
      (mulProfile (bits L ((i : Cyclic L) - (J : Cyclic L)).val) L).2 + 2 * L + 1 :=
    by
    have p := congrArg Prod.snd (mulProfile_exact (signedIndex L i J).1 (inWord y))
    rw [signedIndex_bits, (inWord_spec y).2] at p
    change _ = (times (bits L ((i : Cyclic L) - (J : Cyclic L)).val) (inWord y)).2 at p
    simp only [timesMod, signedIndex_bits, ← p]
  have tw (i : ℕ) (y : Cyclic L) :
    (timesMod L (signedIndex L i J).1 (inWord y)).1.length = L := (pad_spec ..).1
  simp only [carryGate, signedFee, fee, plusMod_fee (tw _ _) (tw _ _), eqWire_exact]
  omega

private theorem scalarFee_exact {L : ℕ} (J : ℕ) (g h x : Cyclic L) :
    let coeff := List.range (2 * J + 1)
    let price := fun i : ℕ => (mulProfile (bits L ((i : Cyclic L) - (J : Cyclic L)).val) L).2
    let trial := fun i j =>
      2 * (9 * L + 1) + price i + price j + 2 * (2 * L + 1) + (8 * L + 1) + (12 * L + 1)
    (scalarGate J g h x).2 =
      (coeff.map (fun i => (coeff.map (fun j => trial i j + 1)).sum + 1)).sum :=
  by simp only [scalarGate, anyWire_exact, carryGate_fee]

private theorem allGate_fee {A : Type*} (f : A → Bool × ℕ) (c : ℕ) (each : ∀ i, (f i).2 = c)
    (xs : List A) : (allGate f xs).2 = xs.length * (c + 1) := by
  induction xs with
  | nil => simp [allGate]
  | cons x xs ih =>
    simp only [allGate, each, ih, List.length_cons, Nat.add_mul, one_mul]
    omega

private theorem filterMeter_fee {A : Type*} (f : A → Bool × ℕ) (c : ℕ)
    (each : ∀ i, (f i).2 = c) (xs : List A) : (filterMeter f xs).2 = xs.length * c := by
  induction xs with
  | nil => simp [filterMeter]
  | cons x xs ih =>
    cases eq : (f x).1 <;> simp [filterMeter, eq, each, ih, Nat.add_mul, Nat.add_comm]

theorem carryTable_exact {L : ℕ} (k J : ℕ) (g h : Cyclic L) :
    carryTable k J g h = wireCarries k J g h :=
  by
  let coeff := List.range (2 * J + 1)
  let price := fun i : ℕ => (mulProfile (bits L ((i : Cyclic L) - (J : Cyclic L)).val) L).2
  let trial := fun i j =>
    2 * (9 * L + 1) + price i + price j + 2 * (2 * L + 1) + (8 * L + 1) + (12 * L + 1)
  let fee := (coeff.map (fun i => (coeff.map (fun j => trial i j + 1)).sum + 1)).sum
  apply Prod.ext
  · rw [(wireCarries_spec (k := k) J g h).1]
    have sem (x : Cyclic L) :
      (coeff.any
          (fun i =>
            coeff.any
              (fun j =>
                decide
                  (((i : Cyclic L) - (J : Cyclic L)) * g +
                      ((j : Cyclic L) - (J : Cyclic L)) * h =
                    x)))) =
        scalarAllowed J g h x :=
      by
      simp [coeff, C200.Coding.InnerScan.scalarAllowed, offsets, List.any_map,
        Function.comp_def]
    simp only [carryTable, carryList]
    have eq :
      (fun v : Reports L k =>
          (List.finRange (k + 1)).all
            (fun i =>
              coeff.any
                (fun a =>
                  coeff.any
                    (fun b =>
                      decide
                        (((a : Cyclic L) - (J : Cyclic L)) * g +
                            ((b : Cyclic L) - (J : Cyclic L)) * h =
                          v i))))) =
        fun v => (List.finRange (k + 1)).all (fun i => scalarAllowed J g h (v i)) :=
      by
      funext v
      simp only [sem]
    exact congrArg (fun f => ((List.finRange (reportCount L k)).map reportLabel).filter f) eq
  · have each (v : Reports L k) :
      (allGate (fun i : Fin (k + 1) => scalarGate J g h (v i)) (List.finRange (k + 1))).2 =
        (k + 1) * (fee + 1) :=
      by
      simpa only [List.length_finRange] using
        allGate_fee _ fee (fun i => scalarFee_exact J g h (v i)) (List.finRange (k + 1))
    let test := fun v : Reports L k =>
      let r := allGate (fun i => scalarGate J g h (v i)) (List.finRange (k + 1))
      (r.1, r.2 + 2 * ((k + 1) * L) + 1)
    have c :=
      filterMeter_fee test ((k + 1) * (fee + 1) + 2 * ((k + 1) * L) + 1)
        (fun v => by simp only [test, each])
        ((List.finRange (nativeAlphabet L k).size).map (nativeAlphabet L k).label)
    rw [List.length_map, List.length_finRange] at c
    change
      reportCount L k * ((k + 1) * (fee + 1) + 2 * ((k + 1) * L) + 1) =
        (filterMeter test
            ((List.finRange (nativeAlphabet L k).size).map (nativeAlphabet L k).label)).2
    exact c.symm

end C200.P6.Public.Post
