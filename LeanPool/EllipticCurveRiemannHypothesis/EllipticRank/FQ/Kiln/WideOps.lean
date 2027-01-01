/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Kiln.Wide

/-! # Wide operations on families of plans -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pairShape
open HX.Knobs

variable {z : Input} {I : Obj} {a b : I → z.sig.Wire}

namespace Wide
variable {E F : ∀ i, Plan (a i)}
variable (ha : Framed a)
include ha

theorem either (h : Wide E) (k : Wide F) : Wide (fun i => (E i).either (F i)) := by
  apply (pair ha ha h k).map (ha.prod ha) ha
  obtain ⟨_,_,rfl⟩ := ha.pack
  unfold Boxed; is_internal

theorem both (h : Wide E) (k : Wide F) : Wide (fun i => (E i).both (F i)) := by
  have c := ha.prod ha
  refine map c ha (ker c ha (pair ha ha h k) (f := fun _ => sub _) ?_) (f := fun _ => fst _ _) ?_
  all_goals
    obtain ⟨_,_,rfl⟩ := ha.pack
    unfold Boxed; is_internal

theorem move (h : Wide E) {d : I → ℝˢ} (hd : IsInternal d) (m : ∀ i, z.G.Mod (d i)) :
    Wide (fun i => (E i).move (m i)) := by
  obtain ⟨_,_,rfl⟩ := ha.pack
  obtain ⟨_,_,_,_,_,rfl⟩ := h.unwrap
  obtain ⟨_,rfl⟩ := hd
  constructor <;> dsimp only [Card.move]
  · is_internal
  · unfold Boxed; is_internal

theorem run (h : Wide E) {d : I → Tick z.G} (hd : IsInternal (fun i => (d i).val)) :
    Wide (fun i => (E i).run (d i)) :=
  move ha h hd _

theorem pre (h : Wide E) (k : Wide F)
    {d : I → Tick z.G} (hd : IsInternal (fun i => (d i).val)) :
    Wide (fun i => (E i).pre (d i) (F i)) :=
  let l : IsInternal (fun i => -(d i).val) := IsInternal.comp (f := fun x => -x) (by is_internal) hd
  let s := move ha k l (fun i => (d i).neg_mod)
  both ha h (either ha s (lost ha (either ha h s) l))

theorem meters (τ : Method z) (h : Wide E) :
    IsInternal (fun i => τ.lengthRead (E i)) := by
  suffices aux : ∀ g k : I → Guard (abc z), IsInternal g → IsInternal k →
      IsInternal (fun i => τ.bill (g i) - τ.bill (k i)) from
    aux _ _ (lockup ha h) h.g
  rintro _ _ ⟨_,rfl⟩ ⟨_,rfl⟩
  is_internal

end Wide
end OAI.NumberTheory.EllipticRank.Forge
