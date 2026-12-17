/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200MappedCodec
public import LeanPool.ConservedThermalRegister.C200ParameterPhysical

/-! # Shared field ROM plus all finite-symbol and code-center bit work in original D
One copy of all public labels, actual native forward and backward maps, both field-node
paths and the writer's real center memory lookup are charged simultaneously. -/

@[expose] public section

namespace C200.Coding.InnerBits.Maps
open U3 C200.Coding C200.Coding.InnerScan C200.Coding.Resource C200.Coding.Resource.Binary
open Polynomial
/-- Honest nonnegative-coefficient polynomial in original specimen size for all w-bit
map implementation costs; M is the fixed logarithmic geometry parameter. -/
noncomputable def mapPolynomial (M : ℕ) : Polynomial ℕ :=
  let Q : Polynomial ℕ := (2 * (X + 1)) ^ M
  let T := Q + 2;
  let node := Q + 1 + Q * (24 * T + Q + 20)
  let write := (1 + Q * ((3 * Q + 1) + 8 * T + 3)) + (T + 1 + 2 * Q * (24 * T + T + 20))
  let read := (1 + 2 * Q * ((3 * T + 1) + 8 * T + 3)) + node
  Q * (8 * (Q + 1) + 1) +
    X * (((node + Q) + (write + Q * (4 * (Q * 2)) + Q)) + ((node + Q) + (read + Q)))
/-- Up to one invocation of each actual native encoder/receiver per message,
all n blocks and both node reads; no resource inference from observations is needed. -/
theorem codec_maps_polynomial {L k w n m b d : ℕ} (M : ℕ) (Lgeo : L = geom M d)
    (width : w ≤ L) (nd : n ≤ d) (hw : 0 < w) (space : n ≤ 2 ^ w) (tab : Tables L k (2 ^ w))
    (room : 2 ^ w ≤ tab.kept.card) (keep : Vector Bool (2 * 2 ^ w))
    (flags : ∀ i : Fin (2 * 2 ^ w), keep[i] = decide (i ∈ tab.kept)) (msg : Fin m → Word w)
    (z : ℕ) (obs : Fin (k + 1) → List Bool) :
    (wordLabels w).2 + (mappedWrite (n := n) (b := b) hw tab keep msg).2 +
        (mappedRead (n := n) (m := m) (b := b) hw tab keep z obs).2 ≤
      (wireWrite (b := b) hw space tab room msg).2 +
          (wireReadMsg (m := m) (b := b) hw space tab z obs).2 +
        (mapPolynomial M).eval d :=
  by
  have qr := alphabet_bound_geom (Lgeo ▸ width)
  have wl := Nat.lt_two_pow_self.le.trans qr
  have ll : L ≤ (2 * (d + 1)) ^ M :=
    Nat.lt_two_pow_self.le.trans (alphabet_bound_geom Lgeo.le)
  have wr := (mappedWrite_ok (b := b) hw space tab room keep flags msg).2
  have re := (mappedRead_ok (m := m) (b := b) hw space tab keep flags z obs).2
  have caps :
    (wordLabels w).2 + n * (writerExtra L w + readerExtra w) ≤ (mapPolynomial M).eval d :=
    by
    apply (Nat.add_le_add_right (wordLabels_ok w).2 _).trans
    unfold mapPolynomial writerExtra readerExtra nodeFee writeFee readFee
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X, pow_succ 2 w]
    gcongr
  rw [Nat.mul_add] at caps; omega
end C200.Coding.InnerBits.Maps
