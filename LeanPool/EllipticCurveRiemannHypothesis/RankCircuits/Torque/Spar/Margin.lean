/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Relay.Carry

/-! # Margins: the fiber of a port and its orthogonal port -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism

namespace Pas

namespace Port
variable {S A : Type*}
/-- The subtype of points of `S` where the port `x` reads the same value as at `s`. -/
abbrev Margin (x : Port S A) (s : S) :=
  {t : S // x.get t = x.get s}

/-- The port from `S` to the margin at `s` that records a point's fiber position, complementary to
`x`. -/
def margin (x : Port S A) (s) : Port S (x.Margin s) where
  get i := ⟨x.put i (x.get s),by simp⟩
  put i t := x.put t.val (x.get i)
  put_get _ := by simp
  put_put _ _ _ := by simp
  get_put _ t := by
    apply Subtype.ext
    change x.put (x.put t.val _) (x.get s) = t.val
    simp [← t.property]

lemma margin_orth (x : Port S A) (s) : x.Orth (x.margin s) where
  free _ _ := by apply Subtype.ext; exact x.put_put ..
  other _ _ := x.get_put ..
  put _ _ _ := by simp [margin]

end Port

variable {S A I : NSA.Obj.{0}}

/-- The internal object form of the margin of `x` at `s`. -/
@[internal] def Margin (x : HP S A) (s : S) : NSA.Obj :=
  ★(x.Margin s)

/-- The internal form of the margin port, from `S` to `Margin x s`. -/
@[internal] def margin (x : HP S A) (s : S) : HP S (Margin x s) :=
  ★(x.margin s)

lemma margin_orth (x : HP S A) (s : S) : hpOrth x (margin x s) := by
  standardize; exact x.margin_orth s

instance (x : HP S A) (s : S) : Nonempty (Margin x s) := ⟨margin x s s⟩

/-- The underlying element of `S` of a margin point. -/
@[internal] def Margin.val {x : HP S A} {s} (i : Margin x s) : S := ★(i.val)

instance [HIdx S] (x : HP S A) (s : S) : HIdx (Margin x s) :=
  ⟨★ᵢ[S](Fintype.ofFinite _), ★(Classical.typeDecidableEq _)⟩

lemma hpFree.margin_at {x : HP S A} {f : S ⟶ᵢ I} (h : hpFree x f) {s} (i : Margin x s) :
    Pas.atPort (margin x s) f i = iconst _ (f (Margin.val i)) := by
  standardize with h; funext t; exact h i.val (x.get t)

end Pas
end OAI.NumberTheory.RankCircuits
