/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Forge.Render

/-! # Roots, probes and ties of panels -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine

open scoped Classical in
/-- Equivalence by upper bounds. -/
def Ties {α : Type*} [LE α] (x y : α) := ∀ t, x ≤ t ↔ y ≤ t

namespace Ties

variable {α : Type*} [LE α] {x y z : α}

open scoped Classical in
@[refl] theorem refl (x : α) : Ties x x := fun _ => .rfl
open scoped Classical in
@[symm] theorem symm (h : Ties x y) : Ties y x := fun t => (h t).symm
open scoped Classical in
@[trans] theorem trans (h : Ties x y) (k : Ties y z) : Ties x z :=
  fun t => (h t).trans (k t)

end Ties

namespace Ties

variable {α : Type*} [Preorder α] {x y : α}

open scoped Classical in
theorem le (h : Ties x y) : x ≤ y := (h y).mpr le_rfl
open scoped Classical in
theorem ge (h : Ties x y) : y ≤ x := h.symm.le

open scoped Classical in
theorem both (h : x ≤ y) (k : y ≤ x) : Ties x y :=
  fun _ => ⟨fun a => k.trans a,fun a => h.trans a⟩

variable {P : Ports} {X Y : Type} {t u s r : Test P X}

open scoped Classical in
theorem add (h : Ties t u) (k : Ties s r) : Ties (t+s) (u+r) := by
  intro; rw [Test.add_le,Test.add_le,h _,k _]

open scoped Classical in
theorem pull (h : Ties t u) (f : Y → X) : Ties (t.pull f) (u.pull f) :=
  both (Test.pull_mono h.le _) (Test.pull_mono h.ge _)

open scoped Classical in
theorem shift (h : Ties t u) (d) : Ties (t.shift d) (u.shift d) :=
  both (Test.shift_mono h.le _) (Test.shift_mono h.ge _)

end Ties

variable {F : Frame}

open scoped Classical in
/-- The union of the supports of the expressions of the claims in `g`. -/
def roots (g : (letters F).Guard) := g.biUnion fun c => c.expr.support

namespace Assign

variable {X Y : Material F} (p q : Assign X) (v : V F)
variable (g h : (letters F).Guard)

open scoped Classical in
/-- The test of the claim `c`: its ping, pulled back along the rendering of its expression. -/
def probe (c : (letters F).Claim) : Test (F.K.ports v) X.A :=
  (ping c.sensor c.offset v).pull (p.render c.expr)

open scoped Classical in
/-- Guard interpreted in assignment: combined test. -/
def panel : Test (F.K.ports v) X.A := ∑ c ∈ g, p.probe v c

open scoped Classical in
@[simp] theorem panel_empty : p.panel v ∅ = 0 := by simp [panel]
open scoped Classical in
@[simp] theorem panel_single (c) : p.panel v {c} = p.probe v c := by simp [panel]

open scoped Classical in
theorem panel_le {t} : p.panel v g ≤ t ↔ ∀ c ∈ g, p.probe v c ≤ t := Test.sum_le

open scoped Classical in
theorem probe_le {c} (m : c ∈ g) : p.probe v c ≤ p.panel v g :=
  (p.panel_le v g).mp le_rfl c m

open scoped Classical in
theorem panel_mono (l : g ⊆ h) : p.panel v g ≤ p.panel v h :=
  (p.panel_le v g).mpr fun _ m => p.probe_le v h (l m)

open scoped Classical in
theorem panel_union : Ties (p.panel v (g ∪ h)) (p.panel v g + p.panel v h) := by
  intro; simp [panel_le,or_imp,forall_and]

open scoped Classical in
@[simp] theorem panel_pre (f : Y.Hom X) :
    (p.pre f).panel v g = (p.panel v g).pull f := by simp [panel,probe]

open scoped Classical in
theorem panel_agree (r : ∀ j ∈ roots g, p j = q j) :
    p.panel v g = q.panel v g := by
  apply Finset.sum_congr rfl
  intro c m
  rw [probe,probe,p.render_agree q]
  exact fun j k => r j (Finset.mem_biUnion.mpr ⟨c,m,k⟩)

open scoped Classical in
theorem panel_load (u : (letters F).Op)
    (r : ∀ a (x : (letters F).Expr a), p.render (u _ x) = q.render x) :
    Ties (p.panel v (u.load g)) (q.panel v g) := by
  intro; simp [panel_le,Alphabet.Op.load,probe,Alphabet.Op.claim,r]

open scoped Classical in
theorem panel_cut (U) :
    Ties (p.panel v ((Alphabet.cut U).load g)) ((p.cut U).panel v g) :=
  panel_load _ _ _ _ _ (fun _ _ => render_cut ..)

open scoped Classical in
theorem panel_post (i d) :
    Ties (p.panel v ((Alphabet.post i d).load g)) ((p.inner i d).panel v g) :=
  panel_load _ _ _ _ _ (fun _ _ => render_post ..)

open scoped Classical in
theorem panel_shift (d) :
    Ties (p.panel v (g.shift d)) ((p.panel v g).shift (δ v d)) := by
  intro
  simp [panel,Alphabet.Guard.shift,Alphabet.Claim.shift,probe,ping_shift]

open scoped Classical in
theorem panel_move (i d) :
    Ties (p.panel v (g.move i d)) (((p.inner i d).panel v g).shift (δ v d)) :=
  (panel_shift _ _ _ _).trans ((panel_post p v g i d).shift _)

end Assign
end OAI.NumberTheory.EllipticRank.Forge
