/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Match.Key
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Match.Desk
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Match.Cap
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Match.Spectrum
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Arch.Hall
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Base.Good

/-! # Channels, scores and side data -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes}

open scoped Classical in
/-- The channels: archimedean knobs at infinite spots and finite keys. -/
inductive Chan (E : Type) [Field E] [NumberField E] (S : Set Nat.Primes)
  | sky (v : Spot E none) (h : Knob)
  | land (j : Key E S)

open scoped Classical in
/-- Target values on finite keys, a set of plain keys, and a distinguished escape key that is not
plain. -/
structure Score (E : Type) [Field E] [NumberField E] (S : Set Nat.Primes) where
  /-- The target value at each finite key. -/
  freq : Key E S → ℂ
  /-- The predicate marking the plain keys. -/
  plain : Key E S → Prop
  /-- The distinguished escape key. -/
  esc : Key E S
  dark : ¬ plain esc

open scoped Classical in
/-- The difference shape whose coefficient is the inverse of the size of the spot of `j`. -/
def diff (j : Key E S) : Shape :=
  .diff (j.v.size : ℂ)⁻¹ (by
    rw [norm_inv, Complex.norm_natCast]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast j.v.one_lt_size))

namespace Score

variable (m : Score E S)

open scoped Classical in
/-- The shape of each channel: `diff` for keys that are not plain, and plain otherwise. -/
def shape : Chan E S → Shape
  | .sky .. => .plain
  | .land j => if m.plain j then .plain else diff j

open scoped Classical in
/-- The target reading: one on archimedean channels and `m.freq j` on the key channel `j`. -/
def target : Chan E S → ℂ
  | .sky .. => 1
  | .land j => m.freq j

open scoped Classical in
/-- The output channel, namely the channel of the escape key. -/
abbrev out : Chan E S := .land m.esc

open scoped Classical in
lemma shape_out : m.shape m.out = diff m.esc := ite_eq_right m.dark

open scoped Classical in
lemma pos {j : Key E S} (hj : ¬ m.plain j) {n : ℕ}
    (h : (m.shape (.land j)).valid n) : 0 < n := by
  rw [shape, ite_eq_right hj] at h
  exact h.resolve_left (by intro e; cases e)

open scoped Classical in
/-- Validity of a channel list: distinct channels, none equal to the output, with each exponent
valid for its shape. -/
def Valid (l : List (Chan E S × ℕ)) : Prop :=
  (m.out :: l.map Prod.fst).Nodup ∧ ∀ p ∈ l, (m.shape p.1).valid p.2

end Score

open scoped Classical in
/-- The data relating a score over `E` to a field `K`: key and spot maps, degrees, an automorphism,
a cap and a padding amplitude. -/
structure Side (m : Score E S) (K : Type) [Field K] [NumberField K] where
  /-- The map from keys of `E` to keys of `K`. -/
  dest : Key E S → Key K S
  /-- The surjection from infinite spots of `E` to infinite spots of `K`. -/
  arch : Spot E none → Spot K none
  arch_onto : Function.Surjective arch
  only {j} : dest j = dest m.esc → j = m.esc
  /-- The exponent with which the size of a key equals a power of the size of its destination. -/
  k : Key E S → ℕ
  kpos (j) : 0 < k j
  short {j} : m.plain j → k j = 1
  size (j : Key E S) : j.v.size = (dest j).v.size ^ k j
  /-- The ring endomorphism of `K` used to twist the trace. -/
  σ : K →+* K
  stable : (dest m.esc).v.under σ = (dest m.esc).v
  /-- The positive real parameter of the dial and wall. -/
  s : ℝ
  pos : 0 < s
  /-- The set of ideles over which the central mean is taken. -/
  H : Set (Ade K)ˣ
  /-- The central averaging amplitude on the ideles. -/
  C : Amp (Ade K)ˣ
  cap : Cap s H C
  reach (j) : (dest j).v.P ^ k j ∈ H
  /-- The padding amplitude on adelic `GL2`. -/
  W : Parcel K
  pad : Pad S W
  good (j : Key K S) : Good K j.p

namespace Side

variable {m : Score E S} (P : Side m K)

open scoped Classical in
/-- The destination in `K` of the escape key. -/
abbrev e := P.dest m.esc
open scoped Classical in
/-- The map on adelic `GL2` induced by the automorphism `P.σ`. -/
abbrev spin := Ade.mapG P.σ

open scoped Classical in
lemma apart {j} (h : j ≠ m.esc) : Disjoint ({(P.dest j).loc} : Set _) {P.e.loc} :=
  Key.sep (mt P.only h)

end Side

end OAI.NumberTheory.RankCircuits.LT.Match
