/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200FixedNameProgram

/-! # The emitted native parameter table, including the machine and guard-word charges -/

@[expose] public section

namespace C200.Coding.InnerBits.Parameter.Dyadic
open C200.Coding.Resource Polynomial
/-- One call to the finite-state program feeds both rational guard endpoints, so its time is
charged once. Includes initializing the input precision and routing two signed-magnitude arms.
-/
structure Frame where
  /-- The emitted words for the lower rational endpoint. -/
  lo : EndWords
  /-- The emitted words for the upper rational endpoint. -/
  hi : EndWords
  /-- The fee for running the fixed name program. -/
  runFee : ℕ
/--
Compute the two true bound words directly from the input machine's emitted signed bit tape. -/
def frame (P : PolyName x) (p : ℕ) : Frame :=
  let b := p + 2;
  let f := P.fuel b;
  let z := signed (run P.prog b f)
  ⟨emitEnd z (f + 1) p false, emitEnd z (f + 1) p true, (b + 1) + f + 2 * (f + 1)⟩
/-- All of the fixed-parameter machine and lower/upper bracket arithmetic cost. -/
def Frame.fee (F : Frame) : ℕ :=
  F.runFee + F.lo.cost + F.hi.cost
/-- Exact representation of a reduced endpoint by the three emitted unsigned binary tapes. -/
def EndWords.matches (a : EndWords) (q : ℚ) : Prop :=
  value a.pos.bits = q.num.toNat ∧ value a.neg.bits = (-q.num).toNat ∧ value a.den = q.den
/--
A conservative integral polynomial in queried precision for the entire two-endpoint program.
-/
noncomputable def framePoly (P : PolyName x) : Polynomial ℕ :=
  let f := C P.coeff * (X + 3) ^ P.power
  (X + 3) + f + 2 * (f + 1) + (C (armCost false + armCost true)) * (f + 2) ^ 2 + 2 * (X + 4)
private theorem safe (P : PolyName x) (p : ℕ) :
    (P.fn (p + 2)).natAbs < 2 ^ (P.fuel (p + 2) + 1) :=
  by
  let c := run P.prog (p + 2) (P.fuel (p + 2))
  have l : c.out.length ≤ P.fuel (p + 2) := run_output_length ..
  have w : (value c.out) < 2 ^ (P.fuel (p + 2) + 1) :=
    (value_fits c.out).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  change (signed c).natAbs < _
  cases n : c.neg <;> simpa [signed, n] using w
/-- Both canonical rational endpoints are actually emitted and match the exact data passed to
the Gaussian circuit, with tape initialization, bounded machine ticks, arithmetic and wires metered.
-/
theorem frame_spec (P : PolyName x) (p : ℕ) :
    (frame P p).lo.matches (bound P.fn p false) ∧
      (frame P p).hi.matches (bound P.fn p true) ∧ (frame P p).fee ≤ (framePoly P).eval p :=
  by
  let f := P.fuel (p + 2)
  have a := emit_end_spec P.fn (f + 1) p (safe P p) false
  have b := emit_end_spec P.fn (f + 1) p (safe P p) true
  refine ⟨⟨a.1, a.2.1, a.2.2.1⟩, ⟨b.1, b.2.1, b.2.2.1⟩, ?_⟩
  have q :
    (framePoly P).eval p =
      p + 3 + f + 2 * (f + 1) + (armCost false + armCost true) * (f + 2) ^ 2 + 2 * (p + 4) :=
    by simp [framePoly, f, PolyName.fuel, Nat.add_assoc]
  rw [q, add_mul];
  change
    ((p + 2 + 1) + f + 2 * (f + 1)) + (emitEnd (P.fn (p + 2)) (f + 1) p false).cost +
        (emitEnd (P.fn (p + 2)) (f + 1) p true).cost ≤
      _
  obtain ha := a.2.2.2; obtain hb := b.2.2.2
  change _ ≤ armCost false * (f + 2) ^ 2 + (p + 4) at ha
  change _ ≤ armCost true * (f + 2) ^ 2 + (p + 4) at hb
  omega
end C200.Coding.InnerBits.Parameter.Dyadic
