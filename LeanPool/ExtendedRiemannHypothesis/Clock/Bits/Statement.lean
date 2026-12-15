/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Clock.Params
public import LeanPool.ExtendedRiemannHypothesis.Comparison.LowSignal
public import LeanPool.ExtendedRiemannHypothesis.Price.View.Cost

/-!
# Interface for bit and pad preparation

The sole physical tensor extension here is adjoining independent labels (pads).
Once their residues are revealed, padding is completely transparent, so for
pricing both without and with low reads, this extension tensors in an
independent view `fresh` or `freshPlus`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open NumberField OAI.NumberTheory.Transcendence.Tensor

/-- Indexing of pads = shared low signals: entry in the list, lane, bit and chunk. -/
abbrev Bits.Idx (X : Type) (n : ℕ) (Bit : Type) (p : Params) :=
  X × Fin n × Bit × Fin p.B

/--
Given localized `x` (the paper's `x⁺`) on `U`, decompose into bits, tensor in a
fresh factor and prepare low signals. The size bound at input uses exponent
`C`; `u` corresponds to the scale slack base `b`.

The conclusion is packaged as a structure. Intended consumer is aggregation
of all the jobs over the high seed; for any fixed job the chosen inputs
`bit` and its pads as well as prices are accessible here.
-/
structure Bits {K : Type} [Field K] [NumberField K] (Q : DigitPrime K) (p : Params)
    (C u : ℕ) {E : Type} [Finite E] (V : View Plane E) (n : ℕ)
    {X : Type} [Fintype X] (x : X → Fin n → E → 𝓞 K) (U : X → Cell) where
  /- New tensor factor, either raw or enhanced by low reads. -/
  /-- The added tensor factor that carries the pads. -/
  Fresh : Type
  [finite : Finite Fresh]
  [nonempty : Nonempty Fresh]
  /-- The view of the added factor before the low reads. -/
  fresh : View Plane Fresh
  /-- The view of the added factor after the low reads. -/
  freshPlus : View Plane Fresh
  /- Bit decomposition of the localized list. -/
  /-- The common index type of the binary expansion used by each entry and lane. -/
  Bit : Type
  [fintype : Fintype Bit]
  /-- The binary digits of the localized input values, extended to the added factor. -/
  bit : X → Fin n → Bit → E × Fresh → 𝓞 K
  /-- The ring-integer coefficients for reconstructing the inputs from their bits. -/
  c : Bit → 𝓞 K
  card_le : Fintype.card Bit ≤ p.B ^ 3
  rep (a j e) : ∑ b, c b * bit a j b e = x a j e.1
  c_width (b) : WidthLE (c b) ((p.B : ℝ) ^ 2)
  bit_idem (a j b e) : bit a j b e = 0 ∨ bit a j b e = 1
  bit_held (a j b) : (V.prod fresh).center.HoldsOn (U a) (bit a j b)
  /- Pads. -/
  /-- The pad for each input entry, lane, bit and chunk. -/
  pad : X → Fin n → Bit → Fin p.B → E × Fresh → 𝓞 K
  pad_width (a j b i e) : WidthLE (pad a j b i e) ((p.B : ℝ) ^ 2)
  pad_held (a j b i) : (V.prod fresh).center.HoldsOn (U a) (pad a j b i)
  pad_at (a j b i) : (V.prod freshPlus).center.Has (p.V • axis) (pad a j b i)
  /- Lows formed by masking the bits with pads. -/
  /-- The low signals obtained by masking each bit with its pad. -/
  low : Bits.Idx X n Bit p → Low Q (E × Fresh)
  lowOK : LowOK (V.prod fresh) n low (p.m * (u : ℝ) ^ 10)
    ((p.m : ℝ) ^ (100 * (C + 1)))
  low_x (a j b i e) :
    (low (a, j, b, i)).x e = Q.β p.r * bit a j b e + pad a j b i e
  low_width (k e) : WidthLE ((low k).x e) ((p.B : ℝ) ^ 2 + p.r * Q.c)
  eta_le : p.r * Q.c ≤ (p.B : ℝ) ^ 402
  low_cell (k) : (low k).cell = U k.1
  low_v (k) : (low k).v = p.V
  cover (l : ℝ) (hl : 1 / (u : ℝ) ≤ l) (hl' : l ≤ u) :
    ∃ i, ∀ s : ℝ, p.a / 4 ≤ s → s ≤ 8 * p.b →
      (∀ a j b, l * s ∈ interior (low (a, j, b, i)).S.carrier) ∧ 1 < p.V * s
  /- Birth pricing. -/
  withLows_eq : (V.prod fresh).withLows low = V.prod freshPlus
  price (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    J.center freshPlus = H.center fresh + charge low

attribute [instance] Bits.finite Bits.nonempty Bits.fintype

/-- Preparation theorem. The final hypothesis counts, for each momentum, how many entries
can have small support at that momentum. This replaces integration over
sectors and follows from the wall guarantees and overlap bound. -/
def BitsThm : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Q : DigitPrime K),
  ∃ B₀ : ℕ,
  ∀ (p : Params), B₀ ≤ p.B → Q.q = p.q →
  ∀ (C u : ℕ), p.B ^ 500 ≤ u → u ≤ p.m → p.M ≤ (p.m : ℝ) ^ C →
  ∀ (E : Type) [Finite E] (V : View Plane E) (n : ℕ),
  ∀ (X : Type) [Fintype X], Fintype.card X ≤ p.m ^ C →
  ∀ (x : X → Fin n → E → 𝓞 K) (U : X → Cell),
  (∀ a j e, WidthLE (x a j e) p.B) →
  (∀ a j, V.center.HoldsOn (U a) (x a j)) →
  (∀ P : Plane, ∃ t : Finset X, t.card ≤ 2 ∧
    ∀ a ∉ t, p.Z * ‖P‖ ≤ (U a).support P) →
  Nonempty (Bits Q p C u V n x U)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
