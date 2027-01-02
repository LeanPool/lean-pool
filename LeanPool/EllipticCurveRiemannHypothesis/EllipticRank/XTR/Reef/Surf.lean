/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Kayak.Means
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.FirstSpec
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Grade

/-! # Seas and surfaces -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

/-- The scale `QS 509999990`. -/
@[trop_unfold] abbrev water := QS 509999990
/-- The scale `QS 509999960`. -/
@[trop_unfold] abbrev wave := QS 509999960
/-- The scale `QS 509999930`. -/
@[trop_unfold] abbrev beach := QS 509999930
/-- The scale `QS 5`. -/
@[trop_unfold] abbrev pebble := QS 5
/-- The real number `1 / Q 509999970`. -/
@[trop_unfold] def grain := 1/Q 509999970

/-- The size `Current.base` of the bank. -/
abbrev bank := Current.base

/-- The hypernatural number `SlackN 700000001 * bank ^ 2`. -/
def extent : ℕˢ := (SlackN 700000001) * bank ^ 2

@[trop_trigger hnatCast] theorem extent_cast :
    (extent : ℝˢ) = (Slack 700000001) * (bank:ℝˢ)^2 := by
  unfold extent; push_cast; rfl

/-- The finite type `HFin extent` of sheets. -/
abbrev Sheet := HFin extent

@[trop_trigger hnatCast] theorem Sheet_card : (hcard Sheet:ℝˢ) = extent := by
  unfold Sheet; rw [hcard_hFin]

instance : root.Small Sheet := Scale.small_hFin (by trop)

/-- The type `Row ×ᵢ Sheet` of reeds. -/
abbrev Reed := Row ×ᵢ Sheet

theorem reed_card : (hcard Reed : ℝˢ) ≤ rowCap := by
  rw [show hcard Reed = hcard Piece * hcard Depth * hcard Sheet by
    unfold Reed Row; standardize; simp]
  unfold rowCap; push_cast
  trop

/-- The type `Tape A Reed` of seas over `A`. -/
abbrev Sea (A) := Tape A Reed
/-- Cube of flags indexed by column subsets, with randomness Sea. -/
abbrev Board (A) (V : C.Obj) := HFinset A → Sea A → V.Flag

scoped instance (priority := 5) (A : NSA.Obj.{0}) [locTier.Small A] : root.Small A :=
  .of_mod ((locTier.small_mod A).mono (by trop))

section
variable {I : NSA.Obj.{0}} [HFinite I] [Nonempty I]
/-- The average over `i` of the excess `(X i).excess (Y i) r`. -/
def ex (X Y : I → V.Flag) (r : G.R) := ravg (fun i => (X i).excess (Y i) r)

end

/-- The proposition that `x / m` is tiny at the scale `T`. -/
@[trop_unfold] abbrev Small (T : Scale) (m x : G.R) := T.Tiny (x/m).val
/-- The proposition that `x / m` is a modulus of the scale `T`. -/
@[trop_unfold] abbrev Mild (T : Scale) (m x : G.R) := T.Mod (x/m).val

variable {A : NSA.Obj.{0}} [locTier.Small A]

/-- Intermediate estimates normalized by m (not necessarily by dim).
Displacement excess control instead of full growth. T for recoding errors;
tail estimates at a range of precisions. -/
structure Surf (T : Scale) (f : Menu A) (X : Board A V) (m : G.R) : Prop where
  coarse : ledgerD ≤ G
  mass : ledgerD.Mod V.dim.val
  pos : 0 < m
  size : ledgerD.Mod m.val
  big : ¬ ledgerD.Tiny m.val
  legal : Legal X
  bounded : ∃ b : ℝˢ, ledgerD.Mod b ∧ 1 ≤ b ∧ ∀ S x, (X S x).Within (-b) b
  reads : ∀ S x x', (∀ r i, i ∈ S → x r i = x' r i) → X S x = X S x'
  escape : ∀ S, (ex (X S) (X ∅) (1/1000000) / m).val ^ 2
    ≼ₐ[pebble.v] ((HFinset.card S:ℝˢ)+1)^3
  tail : ∀ S i, i ≤ 509999990 → (QS i).Mod (HFinset.card S) →
    Small (QS i) m (ex (X S) (X ∅) (G.res (Q (i+2))/2))
  gate : ∀ S g, g ∈ f → Pure g S → Small T m (cost (X S) (align g))
  perm : ∀ S p, Small T m (d2 (X S) (fun x => X (himage p S) (align (sew p) x)))

/-- Flatness (also normalized by m). -/
def Smooth (T : Scale) (X : Board A V) (m : G.R) :=
  ∀ a b c d, Rect a b c d → Small T m (gap (X a) (X b) (X c) (X d))

/-- Singleton excess signal. -/
def Loud (X : Board A V) (m : G.R) :=
  ∀ i : A, ¬ Small (QS 0) m (ex (X {i}) (X ∅) 1)

/-- Empty nearly centered in score range. -/
def Ground (X : Board A V) :=
  ∀ x, (X ∅ x).Within (-grain) grain

end OAI.NumberTheory.RankCircuits.XTR.Reef
