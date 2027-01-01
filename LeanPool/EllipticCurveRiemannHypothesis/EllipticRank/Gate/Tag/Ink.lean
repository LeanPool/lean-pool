/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Tag.Print
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.ANG.Paint.Fuel
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.ANG.DyeTheorem
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Move.Pass
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.ANG.Grazes
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.W.Rules

/-! # Marked and inked entries -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart

open Theater Frame
variable {t : Theater} {r : Shard}

open OAI.NumberTheory.RankCircuits.Spectrum

namespace Theater.Item

open scoped Classical in
/-- Beam a block, common fuel for all lanes. -/
abbrev blot (k) (x : t.Ω r → t.Lane → t.R) (y : t.Ω r → Dig) (u) (a) :=
  beam k (fun v => x v a) y u

variable (A : t.Item)

open scoped Classical in
/-- A line ready for shading. -/
structure Ink (F : t.Frame r) (k : Sector (Housing.Axis t.d)) (w m : ℝ)
    (x : t.Ω r → t.Lane → t.R) : Prop where
  ceiling : w ≤ (t.N:ℝ)^10
  clear : Clear k A.sku m (Real.exp w) (fun u a => (x u a).valMinAbs)
  live : F.τ.Live F.deck x

variable {A} {F : t.Frame r}

open scoped Classical in
lemma Marked.ink (est : Estate t.kit) {p} {w m : t.Row → ℝ} (h : A.Marked w m p)
    (c : ∀ i, w i ≤ (t.N : ℝ) ^ 10)
    (x : p.Seat) (l : F.τ.Live F.deck x.note) (i z) :
    A.Ink F (t.area i z) (w i.2) (m i.2) (t.block i z ∘ x.note) where
  ceiling := c _
  clear := {
    lit := (seat_carries (E := t.lab r) est.traffic x).mono fun _ y =>
      (h i z).lit.carry (y.comp (t.lineLift r i z ∘ p.packet.signal))
    fits := fun u => (h i z).fits (x.sym u)
    typed := .pi fun a => by
      rw [Stage.area, ← t.line_cell (r := r) z a]
      exact (x.tuned (i,t.line r z a)).map ZMod.valMinAbs
  }
  live := l.map _

open scoped Classical in
/-- The `Shaded` condition for the frame `F` with the item's `sku` and the given parameters `k`,
`m`, `s`, `fee` on `x`. -/
abbrev Draft (A : t.Item) (F : t.Frame r) (k) (m s fee) (x : t.Ω r → t.Lane → t.R) :=
  Shaded F.τ F.deck k A.sku m s fee x

variable {k : Sector (Housing.Axis t.d)} {w m : ℝ} {x : t.Ω r → t.Lane → t.R}

open scoped Classical in
lemma Ink.draft (h : A.Ink F k w m x) :
    A.Draft F k m (Real.exp w) 0 x := by
  have g := h.clear.shade (m := 2^t.k) F.good (h.live.map (fun x a => (x a).valMinAbs))
  rw [show castLetter (2^t.k) (fun u a => (x u a).valMinAbs) = x from by
    funext u a; simp [castLetter]] at g
  exact ⟨_,_,g⟩

open scoped Classical in
/-- Beam gives shaded block at cost in width, trim and fee. -/
lemma Ink.dye (h : A.Ink F k w m x) (est : Estate t.kit)
    {y : t.Ω r → Dig} {l}
    (fl : Flake l (fun u => ((y u).val : ℤ))) (live : F.τ.Live F.deck y)
    {i c} (g : Grazes k l (t.site i c) t.eps) :
    A.Draft F (t.site i c) (m + 2*t.eps) (Real.exp (w + t.N/2)) (t.mist r)
      (blot (t.site i c) x y) := by
  rw [Real.exp_add]
  have card : (Nat.card t.Lane : ℝ) ≤ t.eps⁻¹ := by
    rw [Nat.card_sum]; gpay geometry t [t.card]
  have width (a) : Real.exp w * Real.exp (A.sku.width a) ≤ Real.exp t.eps⁻¹ := by
    rw [← Real.exp_add,Real.exp_le_exp]
    refine (add_le_add h.ceiling ((A.width a).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)))).trans ?_
    gpay both t [t.width_le,t.width_ge] unfold [Dial.width]
  have e : stroke (t.site i c) (2^t.k) (fun u a => (x u a).valMinAbs)
      (fun u => ((y u).val : ℤ)) = blot (t.site i c) x y := by
    unfold stroke
    simp only [ZMod.coe_valMinAbs, Int.cast_natCast]; rfl
  rw [← e]
  exact ANG.dye (d := t.toDial) (E := t.space r) est F.good
    (h.live.map fun x a => (x a).valMinAbs)
    (live.map fun y => (y.val : ℤ)) h.clear fl ⟨_,_,t.site_rect i c⟩ g card (by positivity) width _

end Theater.Item
end OAI.NumberTheory.EllipticRank.Gate
