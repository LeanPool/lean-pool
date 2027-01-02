/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Approx.Word
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.SlotRank
import Mathlib.Algebra.Colimit.DirectLimit

/-!
# The cylinder ring as a direct limit
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Split Sheet Ob Arr OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]

open scoped Classical in
private def push (v w : Word C) (h : v ≤ w) : v.ob.End →+* w.ob.End :=
  (Word.embed h).op

open scoped Classical in
private instance : DirectedSystem (fun v : Word C => v.ob.End) (push · · ·) where
  map_self := by intro v x; rw [push, Word.embed_refl]; exact Hom.ext (Slot.arr_ofEq_op ..)
  map_map := by intro _ _ _ h k x; unfold push; rw [Word.embed_trans h k, Slot.comp_op]

public section

open scoped Classical in
/-- Ring of local operators. -/
def Cyl (C : Sheet) [C.Tensor] [C.Length] [C.Rectangle] : Type 1 :=
  DirectLimit (fun v : Word C => v.ob.End) push

open scoped Classical in
@[no_expose] instance : Ring (Cyl C) := by unfold Cyl; infer_instance

namespace Word
variable {v w : Word C}

open scoped Classical in
/-- The ring map from endomorphisms of a word object into the direct limit ring of cylinders. -/
def cyl (v : Word C) : v.ob.End →+* Cyl C :=
  DirectLimit.Ring.of _ push v

open scoped Classical in
lemma cyl_embed (h : v ≤ w) (x) : w.cyl ((embed h).op x) = v.cyl x :=
  DirectLimit.Ring.of_f (f := push) h x

open scoped Classical in
lemma cyl_injective [C.ProductLength] [C.Ranked] (v : Word C) :
    Function.Injective v.cyl :=
  DirectLimit.mk_injective push (fun _ w h => (embed h).inj w.pos) v

end Word

namespace Cyl

open scoped Classical in
lemma exists₁ (x : Cyl C) : ∃ v : Word C, ∃ f, x = v.cyl f :=
  DirectLimit.exists_eq_mk push x

open scoped Classical in
lemma exists₂ (x y : Cyl C) : ∃ v : Word C, ∃ f g, x = v.cyl f ∧ y = v.cyl g :=
  DirectLimit.exists_eq_mk₂ push x y

open scoped Classical in
lemma exists₃ (x y z : Cyl C) :
    ∃ v : Word C, ∃ f g h, x = v.cyl f ∧ y = v.cyl g ∧ z = v.cyl h :=
  DirectLimit.exists_eq_mk₃ push x y z

open scoped Classical in
/-- The ring endomorphism of the cylinder ring induced by the color permutation `σ`. -/
def shift (σ : Equiv.Perm ℕ) : Cyl C →+* Cyl C :=
  DirectLimit.Ring.lift _ push _ (fun v => (v.move σ).cyl) fun v w h x => by
    have t := Word.cyl_embed (Word.move_le σ h) x
    rw [Word.embed_move] at t
    exact t

open scoped Classical in
lemma shift_cyl (σ) (v : Word C) (x) : shift σ (v.cyl x) = (v.move σ).cyl x := by rfl

variable [C.ProductLength]

open scoped Classical in
/-- The normalized length function on cylinders: `len f / rk` on each word. -/
def density : Cyl C → ℝ :=
  DirectLimit.lift push (fun v f => len f.arr / v.ob.rk) fun v w h f => by
    rw [push, Slot.len_op]
    rw [← mul_div_assoc, ← div_mul_eq_mul_div, mul_div_cancel_right₀ _ w.pos.ne']

open scoped Classical in
lemma density_cyl (v : Word C) (x) :
    density (v.cyl x) = len x.arr / v.ob.rk := by rfl

end Cyl
end
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
