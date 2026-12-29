/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Tag.Room
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Measure

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Spectrum
open Gate Wind
open Housing (Axis)

namespace Mask

variable {t : Theater} {A : t.Item}

open scoped Classical in
abbrev Sec (t : Theater) := Sector (Axis t.d)

open scoped Classical in
structure Pallet (A : t.Item) (Z : Sec t) (r : Shard) (w trim : ℝ) where
  Ω : Type
  desk : Desk t.P Ω
  x : Ω → r.label → t.Lane → ℤ
  costume (i) : Costume t.frame Z A.sku w trim desk (fun u => x u i)
  hue (i) (j) : Hue t.frame (Kit.st desk) Z (fun u => (x u i j : t.R))
  inj : Function.Injective (fun u i j => (x u i j : t.R))

open scoped Classical in
def slack (t : Theater) := (t.N : ℝ)⁻¹ / 4
open scoped Classical in
def room (t : Theater) := (t.N : ℝ)^10 / 4
open scoped Classical in
def cut (t : Theater) := t.s^5 / 4

open scoped Classical in
def InStock (A : t.Item) (Z : Sec t) : Prop :=
  ∃ (r : Shard) (P : Pallet A Z r (room t) (cut t)),
    P.desk.ht ≤ A.h * t.n * (t.base * (Nat.card r.label * Z.mass)) ∧
    (A.e - slack t) * (t.base * (Nat.card r.label * Z.mass)) ≤ P.desk.e

open scoped Classical in
theorem base_ge (t : Theater) : 1 ≤ t.base := by
  gpay t [Nat.card_pos (α := t.D), t.ratio_ge,t.ratio_le] unfold [Theater.base]

open scoped Classical in
lemma recover {w} (h : w ≤ room t) {z : t.Lane → ℤ} (s : A.sku.Short w z) (a) :
    (z a : t.R).valMinAbs = z a :=
  A.unpack a ((s a).trans (Real.exp_le_exp.mpr (by
    gcongr
    apply h.trans
    unfold room
    linarith only [show (0:ℝ) ≤ t.N ^ 10 by positivity])))

open scoped Classical in
lemma recover_inj {I Ω : Type} {w} (h : w ≤ room t) {x : Ω → I → t.Lane → ℤ}
    (s : ∀ i u, A.sku.Short w (x u i)) (j : Function.Injective x) :
    Function.Injective (fun u i a => (x u i a : t.R)) := by
  intro u v e
  apply j
  funext i a
  rw [←recover h (s i u), ←recover h (s i v), show (x u i a : t.R) = (x v i a : t.R)
    from congrFun (congrFun e i) a]

open scoped Classical in
lemma lanes (t : Theater) : (Nat.card t.Lane : ℝ) ≤ t.s⁻¹^2 := by
  rw [Nat.card_sum, Nat.cast_add, ← two_mul]
  gpay t [t.card]

open scoped Classical in
lemma width (t : Theater) : t.k * Real.log 2 ≤ t.s⁻¹ := by
  rw [t.klog]
  gpay t [show t.width ≤ (t.I.G : ℝ) from t.width_le]

end Mask
end OAI.NumberTheory.EllipticRank.ANG
