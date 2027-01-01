/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Sharp.Protocols.Parcel
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Sharp.Protocols.Mixing
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Sharp.Encoder

/-! # Swapping a tape -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

/-- A desk y equipped with a signal Y, a refundable message and
a finite family of sensor signals. -/
structure Rig (P : Setup F S) (A I V : Type) where
  /-- The outcome type of the rig's desk. -/
  β : Type
  /-- The desk of the rig. -/
  y : Desk P β
  /-- The `A`-valued signal on the desk's outcomes. -/
  Y : β → A
  /-- The type of mail values. -/
  M : Type
  /-- The refundable mail signal on the desk's outcomes. -/
  mail : β → M
  /-- The ticket on the outcome type used for refunding the mail. -/
  ticket : Ticket F β
  /-- The real postage rate at which the mail is refundable. -/
  postage : ℝ
  /-- The family of `V`-valued sensor signals indexed by `I`. -/
  sensor : I → β → V
  refundable : Refundable P mail ticket postage
  clears {γ : Type} (z : Desk P γ) (p : γ → β) :
    y.Carries id z p → z.Vanish (mail ∘ p) →
    (∀ i, z.Vanish (sensor i ∘ p)) → z.Vanish p

variable {I V : Type} [Fintype I]

/-- Send sensors to depths d, mail to depth D. -/
def Rig.test (g : Rig P A I V) (D : ℝ) (d : I → ℝ) : Exact g.β :=
  Test.exact D g.mail + ∑ i, Test.exact (d i) (g.sensor i)

/-- A desk before taking a sensor. -/
structure Rig.Standby (g : Rig P A I V) (z : Desk P γ) (p : γ → g.β) : Prop where
  holds : Holds g.y z p
  gone : z.Vanish (g.mail ∘ p)

variable [Laws P] [AddCommGroup A]

/-- Swap: expose x + g, then reveal mail and sensors. -/
structure Swap (x : Desk P α) (X : α → A) (g : Rig P A I V) where
  /-- The reveal of the joint signal of `X` and `g.Y` on the paired desk. -/
  sum : Reveal (x.pair g.y) (join X g.Y)
  /-- The receipt for revealing the mail from the kernel desk of `sum`, at rate `g.postage`. -/
  note : Receipt sum.k (g.mail ∘ Prod.snd) (prior g.ticket Prod.snd) g.postage
  /-- The tape exposing all sensor signals from the desk left after `note`. -/
  tape : Tape note.k Finset.univ (fun i => g.sensor i ∘ Prod.snd)
  inj : Function.Injective X

namespace Swap

variable {x : Desk P α} {X : α → A} {g : Rig P A I V}
variable (s : Swap x X g)

/-- The shots of the tape, indexed by `i`. -/
abbrev shot := s.tape.atIndex

theorem make (x : Desk P α) (j : Function.Injective X) (g : Rig P A I V) :
    Nonempty (Swap x X g) := by
  let r := (x.pair g.y).reveal (join X g.Y)
  obtain ⟨t⟩ := g.refundable r.k Prod.snd
  obtain ⟨u⟩ := Tape.make t.k Finset.univ (fun i => g.sensor i ∘ Prod.snd)
  exact ⟨r,t,u,j⟩

theorem receipt : Holds g.y s.sum.k Prod.snd :=
  (Holds.snd x g.y).comp s.sum.holds

theorem standby (i) : g.Standby (s.shot i).pre Prod.snd :=
  ⟨s.receipt.comp (s.note.holds.comp (s.tape.step i)),(s.tape.step i).gone s.note.gone⟩

theorem stopped : s.tape.k.e = 0 := by
  have q := s.note.holds.comp s.tape.holds
  have e : s.tape.k.Vanish Prod.snd :=
    g.clears _ _ (s.receipt.comp q).carry (s.tape.holds.gone s.note.gone)
      (fun i => s.tape.gone i (Finset.mem_univ _))
  have j : s.tape.k.Vanish (join X g.Y) := q.gone s.sum.kernel.vanish
  apply Desk.Vanish.e_zero
  apply (e.prod j).entails
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [join,Prod.mk.injEq] at h
  obtain ⟨rfl,h⟩ := h
  obtain rfl := s.inj (add_right_cancel h)
  rfl

theorem mail_cap : s.note.income ≤ g.y.H g.mail :=
  s.note.cap.trans (s.receipt.bound _)

theorem total :
    combine x X g.y g.Y + s.note.income + ∑ i, (s.shot i).e = x.e + g.y.e := by
  rw [←Desk.e_pair,add_assoc,add_comm s.note.income]
  have h := s.tape.income
  rw [s.stopped,zero_add] at h
  rw [show ∑ i, (s.shot i).e = s.note.k.e from h,s.note.balance,s.sum.kernel.e]
  unfold combine
  ring

theorem expense :
    s.sum.r + g.postage * s.note.income + ∑ i, (s.shot i).r ≤
      x.ht + g.y.liquid g.ticket := by
  let t := prior g.ticket (Prod.snd (α := α))
  have cap : (x.pair g.y).liquid t ≤ x.ht + g.y.liquid g.ticket := by
    simpa using! x.liquid_pair g.y 0 g.ticket
  have h : s.note.k.ht + g.postage * s.note.income ≤ s.sum.k.liquid t :=
    s.note.refund
  unfold shot
  cash only [cap,s.sum.kernel.liquid' t,h,s.tape.cost,s.tape.k.ht_nonneg]

theorem paid {D h : ℝ} {d : I → ℝ} (m : 0 ≤ h) (p : 0 ≤ D) (u : ∀ i, 0 ≤ d i) :
    h * combine x X g.y g.Y + D * s.note.income + ∑ i, d i * (s.shot i).e ≤
    cold (x.pair g.y) ((g.test D d).pull Prod.snd + Test.exact h (join X g.Y)) := by
  rw [add_assoc]
  apply le_trans _ (s.sum.kernel.subgradient _ m _)
  apply add_le_add le_rfl
  rw [Rig.test,Test.add_pull,Test.sum_pull]
  simp_rw [Test.exact_pull]
  rw [add_comm (Test.exact ..),add_comm (D * _)]
  apply le_trans _ (s.note.paid _ _ p)
  apply add_le_add_left
  simpa only [cold_zero,zero_add] using s.tape.paid 0 d u

theorem warm {D h : ℝ} {d : I → ℝ} (m : 0 ≤ h) (p : 0 ≤ D) (u : ∀ i, 0 ≤ d i)
    (free : Encoder.Free g.y (g.test D d) g.Y h) :
    h * combine x X g.y g.Y + D * s.note.income + ∑ i, d i * (s.shot i).e ≤
    cold g.y (g.test D d) + h * x.e := by
  let b := ((g.test D d).pull Prod.snd : Exact (α × g.β))
  let t := b + Test.exact h (X ∘ Prod.fst)
  have ub : cold (x.pair g.y) t ≤ cold g.y (g.test D d) + h * x.e := by
    rw [←cold_snd x g.y,←x.H_inj s.inj,←x.H_fst g.y X]
    exact cold_add _ _ m _
  apply (s.paid m p u).trans
  apply le_trans _ ub
  apply le_trans _ (free _ _ (x.carry_snd _) t Test.fst_le)
  refine cold_mono _ (Test.add_le.mpr ⟨Test.fst_le.trans Test.fst_le,Test.exact_le.mpr ?_⟩)
  intro a b agree
  exact congrArg₂ (· + ·) (agree.eq (Test.snd_le.trans Test.fst_le)) (agree.eq Test.snd_le)

end Swap

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
