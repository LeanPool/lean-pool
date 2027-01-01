/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Lens.Cell
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Lens.PrimeInterval
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.RSumMore

/-! # Hit sides and eligible primes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth

/-- Choice of a side in a lens pair, often the narrow side. -/
inductive HitSide
| lo
| hi
deriving DecidableEq

namespace HitSide

/-- The value `l` on the low hit side and `h` on the high hit side. -/
@[internal] def pick {α : Type*} (n : HitSide) (l h : α) : α :=
  @ite _ (Transfer.Use (n = lo)) (decEq n lo) l h

@[simp] theorem pick_lo {α : Type*} (l h : α) : lo.pick l h = l := rfl
@[simp] theorem pick_hi {α : Type*} (l h : α) : hi.pick l h = h := rfl

@[legal] theorem plot_pick {I : NSA.Probe} {α : I → Type*} {S : NSA.Space}
    [∀ i, NSA.Law (α i) S] (n : HitSide) {x y : ∀ i, α i} (hx : NSA.Plot x) (hy : NSA.Plot y) :
    NSA.Plot fun i => @ite _ (Transfer.Use (n = lo)) (decEq n lo) (x i) (y i) := by
  cases n
  · exact hx
  · exact hy

/-- The swap of the hit sides `lo` and `hi`. -/
def flip : HitSide → HitSide
| lo => hi
| hi => lo

@[simp] theorem flip_lo : lo.flip = hi := rfl
@[simp] theorem flip_hi : hi.flip = lo := rfl
@[simp] theorem flip_flip (n : HitSide) : n.flip.flip = n := by cases n <;> rfl

end HitSide
end OAI.NumberTheory.RankCircuits.Square

namespace OAI.NumberTheory.RankCircuits
namespace HPrime
open NSA

/-- The finite set of primes in the real interval `[x, y]`. -/
@[internal] def primesIcc (x y : ℝˢ) : HFinset hPrimes :=
  ★(((Finset.range (⌊y⌋₊+1)).filter (fun p : ℕ => x ≤ (p:ℝ) ∧ p ≤ y)).subtype Nat.Prime)

theorem mem_primesIcc {x y : ℝˢ} {p : HPrime} :
    p ∈ primesIcc x y ↔ x ≤ p.num ∧ p.num ≤ y := by
  standardize
  erw [Finset.mem_subtype, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le (Nat.le_floor h.2), h⟩⟩

theorem card_le {s : HFinset hPrimes} {x : ℝˢ} (hx : 0 ≤ x)
    (h : ∀ p : HPrime, p ∈ s → p.num ≤ x) : (HFinset.card s : ℝˢ) ≤ x := by
  standardize with hx h
  rw [← Nat.le_floor_iff hx]
  rw [← Nat.sub_zero ⌊x⌋₊, ← Nat.card_Ioc]
  exact Finset.card_le_card_of_injOn Subtype.val (fun p hp =>
    Finset.mem_Ioc.mpr ⟨p.prop.pos, Nat.le_floor (h p hp)⟩) Subtype.val_injective.injOn

end HPrime
end OAI.NumberTheory.RankCircuits

namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth

/-- Central frequency-ratio N in aggregate crossing. -/
@[internal, trop_unfold] def hitRatio (L H : Slot) : ℝˢ := H.a / L.a

/-- Target aggregate volume. -/
@[internal, trop_unfold] def hitVolume (L H : Slot) : ℝˢ := L.nu * H.mu

/-- Volume of an individual paired lens (any exponent). -/
@[internal, trop_unfold] def hitDim (s t : Slot) (p : HPrime) : ℝˢ :=
  s.t * t.nu * p.log

/-- Radial restriction. -/
@[internal, trop_unfold] def Slot.RadSub (s S : Slot) :=
  S.a ≤ s.a ∧ s.b ≤ S.b ∧ s.t = S.t

namespace HitSide
variable (n : HitSide) (L H : Slot)

/-- Narrow slot. -/
abbrev nar := n.pick L H

/-- Wide slot. -/
abbrev wide := n.flip.pick L H

/-- Low hit slot. Definitionally L for narrow-low. -/
@[internal] def low (p : HPrime) : Slot :=
  n.pick L (L.trim (H.a / p.num) (H.b / p.num))

/-- High hit slot. Definitionally H for narrow-high. -/
@[internal] def high (p : HPrime) : Slot :=
  n.pick (H.trim (p.num * L.a) (p.num * L.b)) H

/-- Wide hit slot. -/
@[internal] def tile (p : HPrime) : Slot :=
  n.flip.pick (n.low L H p) (n.high L H p)

theorem tile_lo (p : HPrime) : lo.tile L H p = lo.high L H p := rfl
theorem tile_hi (p : HPrime) : hi.tile L H p = hi.low L H p := rfl

/-- Volume of lens. -/
@[internal] def dim (p : HPrime) : ℝˢ :=
  hitDim (n.low L H p) (n.high L H p) p

/-- The left endpoint of the eligibility range: `hitRatio L H` on the low side and `H.b / L.b` on
the high side. -/
@[internal] def left : ℝˢ := n.pick (hitRatio L H) (H.b / L.b)
/-- The right endpoint of the eligibility range: `H.b / L.b` on the low side and `hitRatio L H` on
the high side. -/
@[internal] def right : ℝˢ := n.pick (H.b / L.b) (hitRatio L H)

/-- The prime `p` is eligible when its numerical value lies between `n.left L H` and `n.right L H`.
-/
@[internal] def Eligible (p : HPrime) : Prop := n.left L H ≤ p.num ∧ p.num ≤ n.right L H

/-- All geometrically eligible primes. -/
@[internal] def eligible : HFinset hPrimes :=
  HPrime.primesIcc (n.left L H) (n.right L H)

variable (S : HFinset hPrimes)

/-- Aggregate error parameter. -/
@[internal, trop_unfold] def error : ℝˢ :=
  (n.nar L H).ell / (n.wide L H).ell +
  L.t / H.t + H.t / (hitRatio L H * L.t) +
  (hsqrt (hsqrt (hitRatio L H)))⁻¹ / (n.nar L H).ell

/-- Conditions for aggregate lens geometry. -/
structure Stencil : Prop where
  pnt : PNT.Effective
  small : n.error L H ≺ 1
  hit : ∀ ⦃p : HPrime⦄, p ∈ S → n.Eligible L H p
  few : (HFinset.card (n.eligible L H \ S) : ℝˢ) ≼ hsqrt (hitRatio L H)

/-- Thickness/length precision conditions for aggregate lens estimates. -/
@[trop_unfold] def Reads (g : Scale) :=
  g.Mod L.t ∧ g.Mod L.t⁻¹ ∧
  g.Mod H.t ∧ g.Mod H.t⁻¹ ∧
  g.Mod (n.nar L H).ell⁻¹

/-- Select tiles inside a radial interval. -/
@[internal] def inside (l r : ℝˢ) : HFinset hPrimes :=
  HFinset.filter (opack fun p => truthData (l ≤ (n.tile L H p).a ∧ (n.tile L H p).b ≤ r)) S

/-- Select tiles containing an endpoint (closed). -/
@[internal] def across (q : ℝˢ) : HFinset hPrimes :=
  HFinset.filter (opack fun p => truthData ((n.tile L H p).a ≤ q ∧ q ≤ (n.tile L H p).b)) S

variable {n L H S} {p : HPrime}

theorem mem_eligible : p ∈ n.eligible L H ↔ n.Eligible L H p := HPrime.mem_primesIcc

theorem mem_inside {l r} :
    p ∈ n.inside L H S l r ↔ p ∈ S ∧ l ≤ (n.tile L H p).a ∧ (n.tile L H p).b ≤ r := by
  rw [inside, HFinset.mem_filter]
  cases n <;> simp only [tile_lo, tile_hi, low, high, pick_lo, pick_hi] <;> standardize <;> rfl

theorem mem_across {q} :
    p ∈ n.across L H S q ↔ p ∈ S ∧ (n.tile L H p).a ≤ q ∧ q ≤ (n.tile L H p).b := by
  rw [across, HFinset.mem_filter]
  cases n <;> simp only [tile_lo, tile_hi, low, high, pick_lo, pick_hi] <;> standardize <;> rfl

@[legal] theorem legal_inside (n : HitSide) : Legal (n.inside) := by
  obtain ⟨f,h⟩ : ∃ f : fixed Stamp ⟶ᵢ fixed Stamp ⟶ᵢ HFinset hPrimes ⟶ᵢ fixed ℝ ⟶ᵢ fixed ℝ ⟶ᵢ
      HFinset hPrimes,
      ∀ L H S a b, f L H S a b = n.inside L H S a b := by
    unfold inside
    cases n <;> simp only [tile_lo, tile_hi, low, high, pick_lo, pick_hi] <;> standardize <;>
      exact ⟨_,fun L H S a b => rfl⟩
  rw [show n.inside = (fun L H S a b => f L H S a b) by funext; rw [h]]
  legal
@[legal] theorem legal_across (n : HitSide) : Legal (n.across) := by
  obtain ⟨f,h⟩ : ∃ f : fixed Stamp ⟶ᵢ fixed Stamp ⟶ᵢ HFinset hPrimes ⟶ᵢ fixed ℝ ⟶ᵢ HFinset hPrimes,
      ∀ L H S a, f L H S a = n.across L H S a := by
    unfold across
    cases n <;> simp only [tile_lo, tile_hi, low, high, pick_lo, pick_hi] <;> standardize <;>
      exact ⟨_,fun L H S a => rfl⟩
  rw [show n.across = (fun L H S a => f L H S a) by funext; rw [h]]
  legal

end HitSide
end OAI.NumberTheory.RankCircuits.Square
