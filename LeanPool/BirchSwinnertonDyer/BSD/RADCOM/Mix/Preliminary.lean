/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.Core
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.Split
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.Joint

/-!
# Preliminary stage of construction

Pencil laws with marker identification; no literal action yet.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix

variable {T : Tower} [T.CoreBridge] {W : Coh} [W.Coords] {a : ℕ}
    (M : Mix T W a)

/-- A linear mixed system whose front frames have pencils equal to the marker pencils. -/
class Preliminary : Prop extends M.Laws, M.Linear where
  front (b) : Frame.Valid b → M.pen b.front = W.marker T b.mark

theorem preliminary [M.Core] : M.Preliminary where
  front _ h := M.pen_marker h.apart.left rfl

variable [M.Preliminary]

lemma pen_front {b} : Frame.Valid b → M.pen b.front = W.marker T b.mark :=
  Preliminary.front (M := M) b

/-- Use strict marker identification to upgrade to a product with the marker pen. -/
lemma product_marker {b} (hb : Frame.Valid b) :
    (M.pen b).Product (W.marker T b.mark) (M.pen b.rear) := by
  rw [← M.pen_front hb]; exact M.product_split hb

end OAI.NumberTheory.BSD.RADCOM.Mix
