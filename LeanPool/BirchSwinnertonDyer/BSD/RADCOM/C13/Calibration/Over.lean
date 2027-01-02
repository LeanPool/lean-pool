/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Calibration.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Sound
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Euler.Transport
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Cut.Exact
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Proof.Laws

/-!
# Restriction of pixels
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Calibration

open Sheet Pen Conservation
variable {T : Tower} {C : Sheet} {F : Pen T C} {X l r : HMat ℕ → C.Cut} {D : Set (HMat ℕ)}

theorem Pixel.over (h : Pixel F X l r) (hd : D ⊆ F.dom) :
    Pixel (F.over D) X l r :=
  ⟨h.flat.over hd, h.left.over hd, h.right.over hd, h.left_meet.over hd,
    h.right_meet.over hd, fun hw => h.le (hd hw)⟩

theorem fine_sub [T.BasicLaws] [C.Linear KB] [C.Reg]
    (f : F.Fine) (x : F.FlatCut X) : (F.sub X).Fine :=
  ⟨x.sub f.toLex, f.toLinear.sub x.toStable, f.nonempty⟩

variable [C.Tensor] [T.Laws] [C.Linear KB] [C.Compatible KB] [C.Reg]
    [C.Length] [C.Biexact] {Y : Tests T C}
    (hd : D ⊆ F.dom) (f : F.Fine) (g : (F.over D).Fine) (y : Y.Valid)

include hd f g y

theorem cutGram_over (x : F.FlatCut X) :
    cutGram (F.over D) Y X = cutGram F Y X := by
  funext a
  exact y.iso_gram_rank (fine_sub g (x.over hd)) (fine_sub f x) rfl
    ((IsoOn.refl (F.sub X) (D ∩ F.dom)).over D F.dom) a

theorem layer_over (hl : F.FlatCut l) (hr : F.FlatCut r) :
    layer (F.over D) Y l r = layer F Y l r := by
  unfold layer
  rw [cutGram_over hd f g y hl, cutGram_over hd f g y hr]

theorem gram_over (h : Pixel F X l r) :
    gram (F.over D) Y X l r = gram F Y X l r := by
  unfold gram
  rw [layer_over hd f g y h.left h.right, layer_over hd f g y h.left_meet h.right_meet]

end OAI.NumberTheory.BSD.RADCOM.C13.Calibration
