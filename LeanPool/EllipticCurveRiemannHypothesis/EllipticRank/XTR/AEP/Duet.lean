/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.AEP.Fruit

/-! # Duets of independent sources -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp.Quartz
open NSA Growth ScaleSeq Igneous Leaf Radio XTR.AEP
open scoped Rack

variable {A : Arena topS} {V : A.Obj} {E : EC.Env}

/-- The internal proposition that the masks `s` and `t` are disjoint. -/
@[internal] def Apart (s t : MaskBits E) : Prop := ★(Disjoint s t)

variable (h : Horn E V)
variable {B C : Obj.{0}} {X : Source E ⟶ᵢ B} {Y : Source E ⟶ᵢ C}

private abbrev Pairing (E) := Recoder E ×ᵢ (MaskBits E ×ᵢ MaskBits E)

@[internal] private def Cast (X : Source E ⟶ᵢ B) (Y : Source E ⟶ᵢ C) (p : Pairing E) :=
  Apart (ifst (isnd p)) (isnd (isnd p)) ∧
  Plays X (ipair (ifst p) (ifst (isnd p))) ∧
  Plays Y (ipair (ifst p) (isnd (isnd p)))

private lemma apart_dots {s t : MaskBits E} (d : Apart s t) :
    dot (red s) (red t) = 0 ∧ dot (red s) (shade t) = - rate s := by
  constructor
  · calc
      _ = _ := dot_on _ _ _ 0 (by
        standardize with d
        intro i k; exact ite_eq_right (Finset.disjoint_left.mp d k))
      _ = _ := by ring
  · calc
      _ = _ := dot_on _ _ _ (-1) (by
        standardize with d
        intro i k; exact ite_eq_left (by simpa using Finset.disjoint_left.mp d k))
      _ = _ := by ring

/-- Pairings for independent readings, by disjoint realization. -/
lemma duet (f : hIndep X Y) (x : WideArrow X) (y : WideArrow Y) :
    ((fruit h).pos X).pair ((fruit h).pos Y) = 0 ∧
    ((fruit h).pos X).pair ((fruit h).neg Y) = - mass (hH X) := by
  have w : ∃ p, Cast X Y p := by
    have r := ready E
    standardize with f r
    obtain ⟨s,t,g,k⟩ := r.duo f
    exact ⟨(g,s,t),k⟩
  obtain ⟨p,b,d,a,k⟩ : ∃ p, Broad p ∧ Cast X Y p :=
    ⟨★(Classical.choose w), by brief, ★(Classical.choose_spec w)⟩
  obtain ⟨z,_⟩ := frame_note h a x (by brief)
  obtain ⟨l,r⟩ := frame_note h k y (by brief)
  obtain ⟨u,v⟩ := apart_dots d
  rw [z,l,r,note_pair h _ (red_box _) (red_box _),
    note_pair h _ (red_box _) (shade_box _), u,v,mass_zero,
    ← a.gain, gain, isnd_ipair]
  exact ⟨rfl, by xrtrop +cash⟩

/-- If independent and jointly injective, positive plus other's negative is zero. -/
lemma opposite (f : hIndep X Y) (s : Function.Injective (joint X Y))
    (x : WideArrow X) (y : WideArrow Y) :
    (fruit h).pos X + (fruit h).neg Y = 0 := by
  have e : hH X + hH Y = info (Source E) := by
    unfold Function.Injective at s
    standardize with f s
    rw [← f.H_pair]
    refine Eq.trans ?_ (Uniform.equiv (Equiv.refl _)).H_eq
    exact Same.H_eq ⟨fun _ _ => congrArg (fun p => (X p,Y p)),s⟩
  have d := (duet h f x y).2
  change sun h (mold X) + moon h (mold Y) = 0
  change (sun h (mold X)).pair (moon h (mold Y)) = _ at d
  apply (sun h (mold X) + moon h (mold Y)).norm_eq_zero.mp
  rw [← sq_eq_zero_iff,(sun h _).norm_add_sq,d,
    ← (sun h _).pair_self, ← (moon h _).pair_self,
    sun_self, moon_self,(plays X).gain,(plays Y).gain,← e]
  xrtrop +cash

end OAI.NumberTheory.RankCircuits.Ramp.Quartz
