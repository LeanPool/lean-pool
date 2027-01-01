/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Bank
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.CheckSpec

/-! # Specification of radix routing costs -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats.Speed

/-- The gate cost bound for pairing, in terms of the number of colors, the number of indices and the
widths. -/
@[oom_hint] def pairCost (I C α : Type) [Bus C] [Bus α] :=
  2 ^ shield 1000000 * (1 + Nat.card C) ^ 8 * (1 + Nat.card I) *
  (1 + width C + width α + Nat.clog 2 (Nat.card I))

/-- Match equal colors by some permutation. Importantly, gating costs
for routing payload include no log-cardinality multiplier on its width
(with fixed color set). Deterministic, not witness-based. -/
class PairAPI : Prop where
  pair (I C : Type) [Finite I] [Bus C] [Finite (Pin C)] :
    ∃ π : (I → C) → (I → C) → Equiv.Perm I,
      (∀ a b : I → C, (∀ z, Nat.card {i // a i = z} = Nat.card {i // b i = z}) →
        ∀ i, b (π a b i) = a i) ∧
      ∀ (α : Type) [Bus α] [Finite (Pin α)],
        Gates (fun p : (I → C) × (I → C) × (I → α) =>
          (fun i => p.2.2 (π p.1 p.2.1 i))) (pairCost I C α) ∧
        Gates (fun p : (I → C) × (I → C) × (I → α) =>
          (fun i => p.2.2 ((π p.1 p.2.1).symm i))) (pairCost I C α)

/-- The radix fee `2 ^ (shield 10^15 * D)`. -/
@[oom_hint] def radixFee (D : ℕ) := 2 ^ (shield 1000000000000000 * D)
/-- The constant `2 ^ 20` (shielded), an extra radix factor. -/
@[oom_hint] def radixExtra := 2 ^ shield 20
/-- The number of radix slots, `radixExtra * D * n / b`. -/
@[oom_hint] def radixSlots (D n b : ℕ) := radixExtra * D * n / b

/-- Replace a large-arity call by small-arity calls exactly. E.g.,
arity b^D to b with width penalty 4 and volume penalty O(D). -/
class RadixAPI : Prop where
  radix (g d D n b w : ℕ) :
    2 ^ shield 1000000000 ≤ D → Binary D → Binary d → D ≤ d →
    g = D * d → n = 2 ^ g → b = 2 ^ d → Binary w →
    2 ^ shield 1000000000 * g ≤ w → w ^ shield 1000000 ≤ b →
    ∃ (p : Bank)
      (f : Call n w × p.α → SignType × (Fin (radixSlots D n b) → Call b (4 * w))),
      width p.α ≤ radixFee D * n * w ∧
      Gates f (radixFee D * n * w) ∧
      ∀ x, ∑ u, ((f (x, u)).1 : ℚ) * ∏ i, ((f (x, u)).2 i).eval = x.eval

end OAI.NumberTheory.HeckeWeil.Flats.Speed
