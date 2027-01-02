/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Port
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.HotPage
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.Iso

/-! # Branch and local pilot automorphisms -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX

variable (z : Station)

open scoped Classical in
/-- The branch element `A` has price at most `z.d.v` and every component is full. -/
@[internal] def ReadyPilot (A : z.branch) : Prop :=
  z.priceB A ≤ z.d.v ∧ (∀ σ, z.Full (A σ))

open scoped Classical in
/-- The load of the shift of mode `m` has absolute value at most `z.d.v`. -/
@[internal,trop_unfold] def PilotMode (m : Mode) : Prop :=
  |z.load m.shift| ≤ z.d.v

open scoped Classical in
lemma PilotMode.valid {z : Station} {m} (h : z.PilotMode m) : z.Valid m := by trop

open scoped Classical in
lemma ReadyPilot.cheap {z : Station} {A} (h : z.ReadyPilot A) : z.CheapB A := by trop [h.1]

section

open scoped Classical in
/-- The automorphism given by the branch action of `A` at a live slot when `A` is ready, and `1`
otherwise. -/
def pilot (s : Slot) (A : z.branch) : (z.X s).Aut :=
  if h : z.Live s ∧ z.ReadyPilot A then ⟨z.br s A,z.br_full h.1 h.2.cheap h.2.2⟩ else 1

open scoped Classical in
@[legal] theorem legal_readyPilot : Legal z.ReadyPilot := by
  apply IsPredicate.legal
  unfold IsPredicate
  standardize
  exact ⟨_,fun _ => Iff.rfl⟩

open scoped Classical in
@[legal] theorem legal_pilot : Legal z.pilot := by unfold pilot; legal

open scoped Classical in
lemma pilot_hom {s : Slot} {A : z.branch} (hs : z.Live s) (hA : z.ReadyPilot A) :
    (z.pilot s A).hom = z.br s A := by rw [pilot, dite_eq_left ⟨hs,hA⟩]

end

open scoped Classical in
/-- The local matrix `A` flies and has a flying right inverse. -/
@[internal] def ReadyPilotY (s : Slot) (p : HPrime) (m : Mode) (A : z.localMat p) : Prop :=
  z.Flies s p m m A ∧ ∃ B, z.Flies s p m m B ∧ A * B = 1

open scoped Classical in
@[internal] private def checkWord (P : z.Passports) (s : Slot) (p : HPrime) (m n : Mode)
    (A : z.localMat p) : Prop :=
  ★(P s p m n A)

open scoped Classical in
@[legal] theorem legal_readyPilotY : Legal z.ReadyPilotY := by
  obtain ⟨P,h⟩ : ∃ P : z.Passports,
      ∀ s p m n A, checkWord z P s p m n A ↔ z.ReadyPilotY s p m A := by
    standardize; exact ⟨_,fun _ _ _ _ _ => Iff.rfl⟩
  rw [show z.ReadyPilotY = (fun s p m A => checkWord z P s p m m A) by
      funext; rw [h]]
  legal

open scoped Classical in
lemma fly_bijective_of_readyPilotY {s : Slot} {p : HPrime} {m : Mode} {A : z.localMat p}
    (hs : z.Live s) (hp : z.Has p) (hm : z.Valid m) (hA : z.ReadyPilotY s p m A) :
    (z.fly s p m m A).Bijective := by
  obtain ⟨ha,B,hb,e⟩ := hA
  refine Hom.Surjective.bijective ?_ le_rfl
  intro u y
  exact ⟨z.fly s p m m B y,by
    rw [← Hom.comp_apply, ← z.fly_mul hs hp hm hm hm ha hb,e,z.fly_one hs hp hm,Hom.id_apply]⟩

open scoped Classical in
/-- The automorphism given by flying a ready local matrix when all side conditions hold, and `1`
otherwise. -/
def pilotY (s : Slot) (p : HPrime) (m : Mode) (A : z.localMat p) : (z.Y s p m).Aut :=
  if h : z.Live s ∧ z.Has p ∧ z.PilotMode m ∧ z.ReadyPilotY s p m A then
    ⟨z.fly s p m m A,z.fly_bijective_of_readyPilotY h.1 h.2.1 h.2.2.1.valid h.2.2.2⟩
  else 1

open scoped Classical in
@[legal] theorem legal_pilotY : Legal z.pilotY := by unfold pilotY; legal

open scoped Classical in
lemma pilotY_hom {s : Slot} {p : HPrime} {m : Mode} {A : z.localMat p}
    (hs : z.Live s) (hp : z.Has p) (hm : z.PilotMode m) (hA : z.ReadyPilotY s p m A) :
    (z.pilotY s p m A).hom = z.fly s p m m A := by rw [pilotY,dite_eq_left ⟨hs,hp,hm,hA⟩]

end OAI.NumberTheory.RankCircuits.Square.Station
