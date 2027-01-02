/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.Latitude
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.ProductDispl
public import Mathlib.MeasureTheory.Group.Convolution
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Displ
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.ProductProof
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Strike

/-! # Calls and displacement laws under gates and tensors -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open AR

variable {F : Frame} {W : Web F} [Lat W] {A B : F}

lemma act_call (g : A ⟶ᵍ B) (x y : W A) (t : ℝ) :
    call (g ▷ᵍ x) (g ▷ᵍ y) t = call x y t := by
  simp only [call, gap, ← Lat.act_shift, ← Lat.act_inf, len_act]

lemma act_displ (g : A ⟶ᵍ B) (x y : W A) :
    displ (g ▷ᵍ x) (g ▷ᵍ y) = displ x y :=
  displ_unique (displ_int ..) fun _ => (act_call ..).trans (displ_call ..).symm

variable [AllTight W] [TrivialCenter W]

lemma displ_ten_pair (x x' : W A) (y y' : W B) :
    displ (x ⊗ᵍ y) (x' ⊗ᵍ y') = (displ x x').conv (displ y y') :=
  displ_prod (Lat.rate_one _) (Lat.rate_one _) _
    (fun hx hy => ten_mono hx hy) (fun _ _ _ => Lat.shift_ten ..) ten_shift
    (by intros; rw [dist_sq_ten_dev (center_dev _) (center_dev _)]; ring) ..

end OAI.NumberTheory.HeckeWeil.G
