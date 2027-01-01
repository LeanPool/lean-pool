/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Engine.Land
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Acoustics.Sings

/-! # Scanner panels and charges -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NumberField WPrism DeskTheory DeskTheory.Proof ANG
open Flow (Test)

namespace Scenery
variable (z : Scenery) {p : Nat.Primes}

/-- Geography at p. -/
abbrev Port (p : Nat.Primes) := Atlas z.toStationField p z.n z.bar

/-- The real number `2 * z.bar * z.n`. -/
abbrev scanTime : ℝ := 2*z.bar*z.n

/-- Lane tuple integral coordinates on lane set I. -/
abbrev Tape (I : Type) := I × Arch z.K → ℤ

variable (A : z.Port p) {I : Type}

/-- The scanner panel on `I × Arch z.K` sending `i` to the flat form of the trace of `X ⟨v,i⟩`. -/
def quay (X : A.Land I) (v : FinEmb z.K p) :
    Scanner.Panel A.g (A.P v) (I × Arch z.K) :=
  fun i => flat z.kit.b ((A.P v).trace (X ⟨v,i⟩))

/-- The sum over `i` of `(A.g.cell i).mu` times the length of the pair `X ⟨v,i⟩`, `Y ⟨v,i⟩`. -/
def charge (X Y : A.Land I) (v : FinEmb z.K p) :=
  ∑ i, (A.g.cell i).mu * (A.P v).len (X ⟨v,i⟩) (Y ⟨v,i⟩)

/-- The scanner of `A` at the place `v` for the frame of the chart of `z`. -/
abbrev horn (v) := A.scanner v (Wind.frame z.chart)

lemma quay_floor {X : A.Land I} (h : A.sea I ≤ X) (v) :
    (z.horn A v).floor (I × Arch z.K) ≤ z.quay A X v := by
  intro i
  let c : A.Chip := ⟨v,i⟩
  change c.D.floor _ ≤ _
  rw [quay, ← c.D.flat_plinth z.kit.b, flat_le, ← c.P.trace_crate]
  exact fun _ hm => h c hm

variable [Finite I] {T : Type} [Finite T] {α : Type}

/-- Alarm ringing once per seat T. -/
def klaxon (X : A.Land I) (v : FinEmb z.K p) (d : ℝ) (x : α → T → z.Tape I) :
    Sheet z.scene p α :=
  letI := Fintype.ofFinite I
  letI := Fintype.ofFinite T
  ∑ j, (z.horn A v).scan d (fun a => x a j) (z.quay A X v)

lemma klaxon_eq [Fintype I] [Fintype T] (X : A.Land I) (v : FinEmb z.K p) (d : ℝ)
    (x : α → T → z.Tape I) :
    z.klaxon A X v d x = ∑ j, (z.horn A v).scan d (fun a => x a j) (z.quay A X v) := by
  unfold klaxon
  rw [Subsingleton.elim (Fintype.ofFinite I) ‹Fintype I›,
      Subsingleton.elim (Fintype.ofFinite T) ‹Fintype T›]

variable (X : A.Land I) (v : FinEmb z.K p) (d : ℝ) (x : α → T → z.Tape I)

lemma klaxon_pull {β} (f : β → α) :
    (z.klaxon A X v d x).pull f = z.klaxon A X v d (x ∘ f) := by
  simp only [klaxon,Test.sum_pull,Scanner.scan_pull]; rfl

lemma klaxon_shift (e) :
    (z.klaxon A X v d x).shift e = z.klaxon A X v (d+e) x := by
  simp only [klaxon,Test.sum_shift,Scanner.scan_shift]

lemma klaxon_additive [AddCommGroup α] (g : α →+ (T → z.Tape I)) :
    (z.klaxon A X v d g).Additive := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite T
  exact Test.additive_sum fun j _ =>
    (z.horn A v).scan_additive d ((Pi.evalAddMonoidHom _ j).comp g) _

lemma klaxon_bounded : (z.klaxon A X v d x).Bounded d := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite T
  exact Test.bounded_sum.mpr (fun _ _ => Scanner.scan_bounded _ _ _ _)

/-- Price on a physical stage. -/
def alarmFee (c : z.StageDoor) (s : c.Ω → T → z.Tape I) :=
  rate c v (z.klaxon A X v z.scanTime s)

end Scenery

end OAI.NumberTheory.EllipticRank.Casting
