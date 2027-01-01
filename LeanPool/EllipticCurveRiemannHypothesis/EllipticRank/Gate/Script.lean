/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Theater
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.ANG.SKU
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Arrow.Lyric
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Inv.Contract

/-! # Catalog, sources and packets of a script -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open OAI.NumberTheory.RankCircuits DeskTheory Gems ANG
open Arrow (Duo)

/-- The `Duo` of the shape `t.S r`. -/
abbrev Stage.Pair (t : Stage) (r : Shard) := Duo (t.S r)

namespace Theater
variable (t : Theater)

/-- Entropy normalization for ingress SKU (alignment per lane group). -/
def base := (t.n : ℝ) * Nat.card t.D / t.ratio

/-- A selected SKU and benchmarks in register units. -/
structure Item where
  /-- The SKU of the item over `t.K` with indices in `t.D ⊕ t.D`. -/
  sku : SKU t.K (t.D ⊕ t.D)
  width (a) : sku.width a ≤ t.n * (t.width - (t.N : ℝ)⁻¹^100)
  band (c) (hc : c ∈ sku.stripes) : c.band.b ≤ 2 * c.band.a
  /-- The real number `h` of the item in register units, at most `t.I.G ^ 4`. -/
  h : ℝ
  /-- The nonnegative real number `e` of the item in register units, at most `t.I.G ^ 4`. -/
  e : ℝ
  supply : sku.Supply t.P (h * (base t * t.n)) (e * base t)
  h_le : h ≤ (t.I.G : ℝ) ^ 4
  e_lo : 0 ≤ e
  e_le : e ≤ (t.I.G : ℝ) ^ 4

/-- Packets with values in `A` over the flow of the script's setup. -/
abbrev Packet (A : Type) := Flow.Packet t.P.flow A

/-- Packet entropy rate. -/
abbrev Pe {A : Type} (r : Shard) (p : t.Packet A) := t.P.flow.e p.desk / t.E r

/-- Packet height. -/
abbrev Ph {A : Type} (r : Shard) (p : t.Packet A) := t.P.flow.ht p.desk / t.Z r

/-- Any extra ordinary inputs. -/
structure Sidecar (r : Shard) where
  /-- The type indexing the extra ordinary inputs. -/
  Aux : Type
  /-- The finite nonempty alphabet of each extra input. -/
  alphabet : Aux → Type
  [finite (a) : Finite (alphabet a)]
  [inh (a) : Nonempty (alphabet a)]
  /-- The packet on the alphabet of each extra input. -/
  packet : (a : Aux) → t.Packet (alphabet a)
  rate_le (a) : t.Pe r (packet a) ≤ (t.I.M : ℝ)^4
  cost_le (a) : t.Ph r (packet a) ≤ (t.I.M : ℝ)^4

attribute [instance] Sidecar.finite Sidecar.inh

end Theater

/-- Cash test lot. Use `Stage.adjust` to instantiate shapes at any shard count.
Noise keys may include `none` (fresh full register pair). -/
structure Demand (t : Stage) (U : Type) (roll : Inv.Roll) where
  /-- The source shape of the demand at one shard. -/
  src : Shape (t.g .one)
  /-- The destination shape for each point of the roll. -/
  dst : roll.Ω → Shape (t.g .one)
  /-- The list of noise keys, each in `Option U`, where `none` means a fresh register pair. -/
  noise : SlotList (Option U)
  /-- The map from the source times one pair shape per noise entry to each destination. -/
  test : (j : roll.Ω) →
    (src.prod (.pi fun _ : noise.I => t.Pair .one)).Hom (dst j)
  src_le : src.vol ≤ t.I.M
  dst_le (j) : (dst j).vol ≤ t.I.M
  noise_le : noise.size ≤ t.I.M

/-- Any finite list of desired markers and test lots, plus extra families. -/
structure Script extends Theater where
  /-- The finite type indexing the desired markers. -/
  U : Type
  [finiteItem : Finite U]
  /-- The item of the theater assigned to each index in `U`. -/
  item : U → toTheater.Item
  /-- The roll used by the demands of the script. -/
  roll : Inv.Roll
  /-- The finite type indexing the demands. -/
  J : Type
  [finiteDemand : Finite J]
  /-- The demand over `U` and `roll` for each index in `J`. -/
  demand : J → Demand toStage U roll
  /-- The sidecar of extra inputs for each shard. -/
  side : (r : Shard) → toTheater.Sidecar r

attribute [instance] Script.finiteItem Script.finiteDemand

namespace Script

variable (t : Script)

/-- Keys addressed directly by register queries. Gate marker available
also on non-gates, without the gate guarantees of Voice. -/
inductive Mark (t : Script)
  | mask (u : Option t.U)
  | gate (G : t.stock.Table)

/-- Null key shapes. -/
abbrev Stub := { a : Shape.Code (t.g .one) // a.shape.vol ≤ t.I.M }

/-- Primitive tokens. -/
inductive Key (t : Script)
  | mark (m : t.Mark)
  | win (j : t.J)
  | nil (a : t.Stub)

/-- The shard `r` adjusted to the source shape of demand `j`. -/
abbrev source (r : Shard) (j : t.J) := t.adjust r (t.demand j).src

/-- The catalog of `r`: its keys have the pair, source and adjusted nil shapes, with auxiliary
symbols from the side data. -/
abbrev cat (r : Shard) : Catalog (t.g r) where
  Key := t.Key
  shape
    | .mark _ => t.Pair r
    | .win j => t.source r j
    | .nil a => t.adjust r a.val.shape
  Aux := (t.side r).Aux
  auxSym := (t.side r).alphabet

/-- The renaming sending each mark symbol of the arrow alignment to the corresponding seed key token
of the catalog. -/
abbrev read (r : Shard) :
    Rename (Arrow.aln (t.S r) t.Mark) (t.cat r).tokens.Sym where
  slot m := .key (.seed (.mark m))
  alphabet _ := .refl _

/-- Coupon with requested tests. -/
abbrev request (r : Shard) (j : t.J) (S : ℝ) :
    Inv.Coupon (t.cat r) t.roll where
  src := t.source r j
  fog := .pi fun _ : (t.demand j).noise.I => t.Pair r
  noise := SlotList.wrap (t.cat r) ((t.demand j).noise.map fun u => Key.mark (.mask u))
  dst i := t.adjust r ((t.demand j).dst i)
  test := (t.demand j).test
  S := S

end Script
end OAI.NumberTheory.EllipticRank.Gate
