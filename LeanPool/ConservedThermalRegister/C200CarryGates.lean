/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200WireBitmap

/-! # Original signed two-boundary carries from bounded Boolean arithmetic -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 C200.Coding InnerScan Finset

/-- Native constant-width unsigned residue of a loop-counter. Taking its low
L wires is a projection, without division gates. -/
def lowCounter (L i : ℕ) :=
  word L (i % 2 ^ L)

theorem lowCounter_spec (L i : ℕ) :
    residue L (lowCounter L i) = (i : G L) ∧ (lowCounter L i).length = L :=
  by
  have h := word_spec L (i % 2 ^ L) (Nat.mod_lt _ (by positivity))
  exact ⟨by simpa only [lowCounter, residue, h.1] using (ZMod.natCast_mod i (2 ^ L)), h.2⟩

/-- Coefficient i−J within the symmetric native window, implemented by a
two's complement subtractor before either multiplication. -/
def signedIndex (L i J : ℕ) :=
  minusMod L (lowCounter L i) (lowCounter L J)

theorem signedIndex_spec (L i J : ℕ) :
    residue L (signedIndex L i J).1 = (i : G L) - (J : G L) ∧
      (signedIndex L i J).1.length = L ∧ (signedIndex L i J).2 ≤ 9 * L + 1 :=
  by
  simpa only [signedIndex, (lowCounter_spec ..).1] using
    minusMod_spec L (lowCounter L i) (lowCounter L J) (lowCounter_spec ..).2
      (lowCounter_spec ..).2

/-- Evaluate the physical scalar test for a single ordered pair of signed
window coefficients using two modular multipliers and a real equality circuit. -/
def carryGate {L : ℕ} (J i j : ℕ) (g h x : G L) : Bool × ℕ :=
  let a := signedIndex L i J;
  let b := signedIndex L j J
  let u := timesMod L a.1 (inWord g);
  let v := timesMod L b.1 (inWord h)
  let z := plusMod L u.1 v.1;
  let e := eqWire (residue L z.1) x
  (e.1, a.2 + b.2 + u.2 + v.2 + z.2 + e.2)

/-- Bit-operation budget of one physical scalar-window pair trial. -/
def trialPrice (L : ℕ) :=
  2 * (9 * L + 1) + 2 * (L * (6 * (3 * L) + 1) + 2 * L + 1) + (8 * L + 1) + (12 * L + 1)

theorem carryGate_spec {L : ℕ} (J i j : ℕ) (g h x : G L) :
    (carryGate J i j g h x).1 =
        decide (((i : G L) - (J : G L)) * g + ((j : G L) - (J : G L)) * h = x) ∧
      (carryGate J i j g h x).2 ≤ trialPrice L :=
  by
  have a := signedIndex_spec L i J; have b := signedIndex_spec L j J
  have u := timesMod_spec L (signedIndex L i J).1 (inWord g) a.2.1 (inWord_spec _).2
  have v := timesMod_spec L (signedIndex L j J).1 (inWord h) b.2.1 (inWord_spec _).2
  have z := plusMod_spec L _ _ u.2.1 v.2.1
  constructor
  · simp only [carryGate, (eqWire_spec ..).1, z.1, u.1, v.1, a.1, b.1, (inWord_spec _).1]
  · unfold trialPrice
    have ca := a.2.2; have cb := b.2.2; have cu := u.2.2; have cv := v.2.2; have cz := z.2.2
    have ce :=
      (eqWire_spec
          (residue L
            (plusMod L (timesMod L (signedIndex L i J).1 (inWord g)).1
                (timesMod L (signedIndex L j J).1 (inWord h)).1).1)
          x).2
    unfold carryGate; dsimp only; omega

/-- Fold every pair in both closed coefficient intervals, preserving negative
and boundary coefficients even when they collide in the native cyclic group. -/
def scalarGate {L : ℕ} (J : ℕ) (g h x : G L) :=
  anyWire (fun i => anyWire (fun j => carryGate J i j g h x) (List.range (2 * J + 1)))
    (List.range (2 * J + 1))

/-- True disjunction and cost for a finite Boolean traversal. -/
theorem anyWire_truth {X : Type*} (p : X → Bool × ℕ) (q : X → Bool) (B : ℕ)
    (spec : ∀ x, (p x).1 = q x ∧ (p x).2 ≤ B) (xs : List X) :
    (anyWire p xs).1 = xs.any q ∧ (anyWire p xs).2 ≤ xs.length * (B + 1) :=
  by
  have h := anyWire_spec p q B spec xs
  exact ⟨h.1.trans (Bool.eq_iff_iff.mpr (by simp [(anyScan_spec q xs).1])), h.2⟩

theorem scalarGate_spec {L : ℕ} (J : ℕ) (g h x : G L) :
    (scalarGate J g h x).1 = scalarAllowed J g h x ∧
      (scalarGate J g h x).2 ≤ (2 * J + 1) * ((2 * J + 1) * (trialPrice L + 1) + 1) :=
  by
  let q := fun (i j : ℕ) =>
    decide (((i : G L) - (J : G L)) * g + ((j : G L) - (J : G L)) * h = x)
  let xs := List.range (2 * J + 1)
  have a (i : ℕ) :=
    anyWire_truth (fun j => carryGate J i j g h x) (q i) (trialPrice L)
      (fun j => carryGate_spec J i j g h x) xs
  have b :=
    anyWire_truth (fun i => anyWire (fun j => carryGate J i j g h x) xs)
      (fun i => xs.any (q i)) (xs.length * (trialPrice L + 1)) a xs
  exact
    ⟨by
      simpa [scalarGate, scalarAllowed, offsets, xs, q, List.any_map, Function.comp_def] using
        b.1,
      by simpa [scalarGate, xs] using b.2⟩

end C200.Coding.InnerBits
