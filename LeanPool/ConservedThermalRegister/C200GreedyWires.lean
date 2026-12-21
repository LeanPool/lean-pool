/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200RiskROM

/-! # Exact bounded-word center objective including all directed stored risks -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 C200.Coding InnerScan Finset

/-- The native indexed risk numerator. -/
def riskNum {L : ℕ} (t : Fin (2 ^ L) → List Bool) (x : G L) :=
  value (t ⟨x.val, x.val_lt⟩)

theorem pad_value {w : ℕ} (a : List Bool) (len : a.length ≤ w) : value (pad w a) = value a :=
  by
  rw [(pad_spec ..).2,
    Nat.mod_eq_of_lt ((value_fits _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) len))]

/-- Append two registers with known unsigned total within the final width. -/
def addWide (W : ℕ) (a b : List Bool) :=
  let x := plus (pad W a) (pad W b) false
  (pad W x.1, x.2 + 4 * W + 1)

theorem addWide_spec (W : ℕ) (a b : List Bool) (ha : a.length ≤ W) (hb : b.length ≤ W)
    (fit : value a + value b < 2 ^ W) :
    value (addWide W a b).1 = value a + value b ∧
      (addWide W a b).1.length = W ∧ (addWide W a b).2 ≤ 10 * W + 1 :=
  by
  have s := plus_spec (pad W a) (pad W b) false
  refine ⟨?_, (pad_spec ..).1, ?_⟩
  · rw [addWide, (pad_spec ..).2, s.1, pad_value _ ha, pad_value _ hb];
    simpa using Nat.mod_eq_of_lt fit
  · change _ + 4 * W + 1 ≤ _; rw [s.2.2, (pad_spec ..).1, (pad_spec ..).1, max_self]; omega

/-- Both directed discrepancies are gathered from the native ROM. -/
def duoRisk {L : ℕ} (H W : ℕ) (t : Fin (2 ^ L) → List Bool) (a b : G L) :=
  let u := riskW H t a b;
  let v := riskW H t b a
  let z := addWide W u.1 v.1
  (z.1, u.2 + v.2 + z.2)

theorem duoRisk_spec {L : ℕ} (H W : ℕ) (t : Fin (2 ^ L) → List Bool)
    (width : ∀ i, (t i).length = H) (hw : H ≤ W) (a b : G L)
    (fit : riskNum t (a - b) + riskNum t (b - a) < 2 ^ W) :
    value (duoRisk H W t a b).1 = riskNum t (a - b) + riskNum t (b - a) ∧
      (duoRisk H W t a b).1.length = W ∧
        (duoRisk H W t a b).2 ≤ 2 * (9 * L + 1 + H * (4 * 2 ^ L)) + 10 * W + 1 :=
  by
  have u := riskW_spec H t width a b; have v := riskW_spec H t width b a
  have z :=
    addWide_spec W (riskW H t a b).1 (riskW H t b a).1 (by simpa [u.1, width] using hw)
      (by simpa [v.1, width] using hw) (by simpa [u.1, v.1, riskNum] using fit)
  constructor
  · simpa [duoRisk, u.1, v.1, riskNum] using z.1
  · refine ⟨z.2.1, ?_⟩
    have ua := u.2; have va := v.2; have za := z.2.2; unfold duoRisk; dsimp only; omega

/-- Score one challenger, using every already-selected center exactly once. -/
def bumpWire {L j : ℕ} (H W : ℕ) (t : Fin (2 ^ L) → List Bool) (c : Fin j → G L) (x : G L) :=
  totalW W j (fun i => duoRisk H W t x (c i))

theorem bumpWire_spec {L j : ℕ} (H W : ℕ) (pos : 0 < W) (hw : H ≤ W)
    (t : Fin (2 ^ L) → List Bool) (width : ∀ i, (t i).length = H) (c : Fin j → G L) (x : G L)
    (fit : bumpNum (riskNum t) c x < 2 ^ W) :
    value (bumpWire H W t c x).1 = bumpNum (riskNum t) c x ∧
      (bumpWire H W t c x).1.length = W ∧
        (bumpWire H W t c x).2 ≤
          j * (macPrice W + (2 * (9 * L + 1 + H * (4 * 2 ^ L)) + 10 * W + 1)) + 2 * W + 1 :=
  by
  have pair (i : Fin j) : riskNum t (x - c i) + riskNum t (c i - x) < 2 ^ W :=
    (single_le_sum (f := fun z => riskNum t (x - c z) + riskNum t (c z - x))
          (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_lt
      fit
  have s (i : Fin j) := duoRisk_spec H W t width hw x (c i) (pair i)
  have z :=
    totalW_spec W j pos (fun i => duoRisk H W t x (c i)) (fun i => (s i).2.1.le) _
      (fun i => (s i).2.2) (by simpa [(s _).1, bumpNum] using fit)
  simpa only [bumpWire, (s _).1, bumpNum] using z
end C200.Coding.InnerBits
