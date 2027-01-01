/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Balance
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Sign
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Schanuel.TensorPrice.Basic

/-! # Specification of stamps, keys and tickets -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice (Price)

open scoped Classical in
/-- Finite sites and supply wires. Connected on the paid (positive cost) wires. -/
structure Market where
  /-- The finite type of sites. -/
  S : Type
  /-- The finite type of supply wires. -/
  A : Type
  [finS : Fintype S]
  [finA : Fintype A]
  /-- The two endpoint sites of each supply wire, selected by a Boolean. -/
  edge : A → Bool → S
  /-- Cost per unit. 0 denotes a **marked** wire: total marked width
  may not exceed the mark allowance. -/
  cost : A → ℚ
  nn : ∀ a, 0 ≤ cost a
  size : 2 ≤ Fintype.card S
  connected (P : S → Prop) :
    (∀ a, 0 < cost a → (P (edge a false) ↔ P (edge a true))) →
    ∀ x y, P x → P y
  /-- A positive rational parameter `ε` of the market. -/
  ε : ℚ
  pos : 0 < ε

open scoped Classical in
attribute [instance] Market.finS Market.finA

open scoped Classical in
/-- Wires we'd like to produce; and the mark allowance. -/
structure Request (S D : Type) where
  /-- The two endpoint sites of each requested wire, selected by a Boolean. -/
  edge : D → Bool → S
  /-- The requested width of each wire. -/
  width : D → ℕ
  /-- The mark allowance, bounding the total marked width. -/
  mark : ℕ

variable {S D : Type}

open scoped Classical in
/-- The total width of a request plus its mark. -/
def Request.mass [Fintype D] (r : Request S D) := (∑ i, r.width i) + r.mark

open scoped Classical in
/-- Pins at both endpoints of each demand wire. -/
@[oom_inline] abbrev Pins (w : D → ℕ) := ∀ i, Bool → Bits (w i)

open scoped Classical in
/-- `1` if each pin pair has equal values at both ends, and `0` otherwise. -/
def ask {w : D → ℕ} (x : Pins w) : ℚ :=
  if ∀ i, x i false = x i true then 1 else 0

open scoped Classical in
/-- The price distance between the two values of `e`. -/
def distOn (p : Price ℚ S) (e : Bool → S) : ℝ := p.d (e false) (e true)

open scoped Classical in
/-- Uniform price bound on request given upper bounds on supply prices.
A common y for the marked edges, with credit r.mark * y. -/
def Quote (M : Market) [Fintype D] (r : Request M.S D) (z : ℝ) : Prop :=
  0 ≤ z ∧ ∀ (p : Price ℚ M.S) (y : ℝ), 0 ≤ y →
    (∀ a, 0 < M.cost a → distOn p (M.edge a) ≤ M.cost a) →
    (∀ a, M.cost a = 0 → distOn p (M.edge a) ≤ y) →
    ∑ i, r.width i * distOn p (r.edge i) ≤ z + r.mark * y

open scoped Classical in
/-- A key: a width for each element of `A`, a signed exponent and two bounded numbers `lo` and `hi`.
-/
@[ext] structure Key (A : Type) (w b : ℕ) where
  /-- The width assigned by the key to each element of `A`, a number at most `w`. -/
  width : A → Fin (w + 1)
  /-- The signed exponent of the key, bounded by `b`. -/
  exponent : Signed b
  /-- The low counter of the key, at most `b`. -/
  lo : Fin (b + 1)
  /-- The high counter of the key, at most `b`. -/
  hi : Fin (b + 1)

section
variable (A : Type) [Finite A] (w b : ℕ)
derive_bus Key A w b
open scoped Classical in
instance : Fintype (Key A w b) := .ofFinite _
end

variable {A : Type} {w b : ℕ}

open scoped Classical in
/-- Bits of the key's width at every element. -/
@[oom_inline] abbrev Load (k : Key A w b) := ∀ a, Bits (k.width a).val

open scoped Classical in
/-- Extends a load to `w`-bit words by padding with `false`. -/
def pad {k : Key A w b} (y : Load k) : A → Bits w :=
  fun a i => if h : i.val < (k.width a).val then y a ⟨_, h⟩ else false

open scoped Classical in
/-- How to implement locally, as a sum over keys. The key specifies
supply widths, low and high counters, and exponent for weighting. -/
structure Form (S A : Type) (d : D → ℕ) (w b : ℕ) where
  /-- The predicate saying which keys are valid. -/
  valid : Key A w b → Prop
  /-- The local sign at each site for a key, demand pins and supply bits. -/
  sign : S → Key A w b → Pins d → (A → Bits w) → SignType

variable {d : D → ℕ}

namespace Form
variable (F : Form S A d w b)

open scoped Classical in
/-- The local sign of the form at site `s` on the padded load. -/
def digit (k : Key A w b) (x : Pins d) (y : Load k) (s : S) : SignType :=
  F.sign s k x (pad y)

open scoped Classical in
/-- `2 ^ exponent` times the sum over loads of the product of the local signs over all sites. -/
def ticket [Fintype S] [Fintype A] (k : Key A w b) (x : Pins d) : ℚ :=
  2 ^ k.exponent.val * ∑ y : Load k, ∏ s, (F.digit k x y s : ℚ)

open scoped Classical in
/-- The valid keys of a form. -/
@[oom_inline] abbrev Choice := {k // F.valid k}

end Form

open scoped Classical in
/-- The total key width on edges of cost zero. -/
def marked (M : Market) (k : Key M.A w b) : ℕ :=
  ∑ a, if M.cost a = 0 then (k.width a).val else 0

open scoped Classical in
/-- The sum of key widths weighted by edge costs. -/
def charges (M : Market) (k : Key M.A w b) : ℝ :=
  ∑ a, (k.width a).val * (M.cost a : ℝ)

open scoped Classical in
/-- The hardware cost bound, nearly linear in `B * (w + b)` up to logarithmic factors. -/
@[oom_hint] def hardware (w b B : ℕ) :=
  B * (1 + w + b) * (1 + Nat.clog 2 (w + b)) ^ shield 100

open scoped Classical in
/-- Implementation is exact as a sum, and has provisions for cutting
the sum to low-price terms, also when doing a batch of substitutions.
Balance gives control of the dropped contributions from two tails:
high lo (small error), then in the rest high hi (divisible error).
In the price bound there's a penalty proportional to lo + hi,
besides small rate loss and additive overhead. -/
structure Sound (M : Market) [Fintype D] (r : Request M.S D)
    (N L H B : ℕ) (F : Form M.S M.A r.width w b) : Prop where
  total (x) : ∑ k : F.Choice, F.ticket k.val x = ask x
  balance (x) : Balance L H (N * r.mass) (fun k : F.Choice => k.val.lo.val)
    (fun k => k.val.hi.val) (fun k => F.ticket k.val x)
  locality (s) (k) : F.valid k → ∀ (x x' : Pins r.width) (y y' : Load k),
    (∀ i t, r.edge i t = s → x i t = x' i t) →
    (∀ a t, M.edge a t = s → y a = y' a) →
    F.digit k x y s = F.digit k x' y' s
  widths (k) : F.valid k → ∑ a, (k.width a).val ≤ N * r.mass
  mark (k) : F.valid k → marked M k ≤ r.mark
  price (k) : F.valid k → ∀ z, Quote M r z →
    charges M k ≤ z + (M.ε : ℝ) * r.mass + N * (k.lo.val + (k.hi.val : ℝ)) + B
  test : Gates F.valid (hardware w b B)
  gate (s) : Gates (fun p : _ × _ × _ => F.sign s p.1 p.2.1 p.2.2) (hardware w b B)

open scoped Classical in
/-- The market `M` admits, for every sufficiently wide request, a form that is `Sound` with
parameters `N`, `L`, `H`, `B`. -/
def Offers (M : Market) (D : Type) [Fintype D] (N L H B : ℕ) : Prop :=
  ∀ (r : Request M.S D) (w b : ℕ),
    N * r.mass ≤ w → B * r.mass ≤ b →
    ∃ F : Form M.S M.A r.width w b, Sound M r N L H B F

open scoped Classical in
/--
N chosen structurally before demand index type (important since
the number of demands can depend on pack size) and before accuracy.
Can pad capacities arbitrarily.
-/
class API : Prop where
  stamps (M : Market) : ∃ N, 0 < N ∧
    ∀ (D : Type) [Fintype D] (L H : ℕ), 0 < L → 0 < H →
      ∃ B, 0 < B ∧ Offers M D N L H B

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
