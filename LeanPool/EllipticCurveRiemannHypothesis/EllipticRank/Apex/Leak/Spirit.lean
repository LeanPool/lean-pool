/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Leak.Stagger
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.ACT.Light
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Hop.Light

/-! # Spirit of a call -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX.Env LEX.Env.Trace
open ANG hiding tap
open Gate Drum

variable {ι : Type} [Fintype ι] {E : Studio ι} {A : Problem ι}
variable {τ : E.lex.Trace} {G : Exact E.Ω}

namespace Roll
variable {R I : Type} [Finite R] [Finite I] {k : ℕ}
open scoped Classical in
local notation "B" => A.repeatOn R (I × Fin k)

namespace Pack
open Ping (Tray)
variable (P : Pack E A R I k) {a b M claim : ℝ}

open scoped Classical in
lemma cap : Ping.cap E B = xCap E A R I k + yCap E A R := by
  let := Fintype.ofFinite R
  let := Fintype.ofFinite I
  let := Fintype.ofFinite A.X
  let := Fintype.ofFinite A.Y
  simp [Ping.cap,Problem.Wire,Problem.repeatOn,Problem.color,xCap,yCap,
    finsum_eq_sum_of_fintype,Fintype.sum_sum_type,Fintype.sum_prod_type,
    ← Finset.sum_mul,Nat.card_eq_fintype_card]
  ring

open scoped Classical in
/-- Baking in shard count and horizontal multiplicity (including digit count). -/
lemma glow (ready : Ready A k a b M claim) (l : Nat.card I * k ≤ M) :
    Light B (Nat.card R * Nat.card I * k * claim) := by
  rw [mul_assoc (Nat.card R : ℝ) _ (k : ℝ),
    show (Nat.card I : ℝ) * k = Nat.card (I × Fin k) by simp]
  have count : (Nat.card (I × Fin k) : ℝ) ≤ M := by simpa
  rcases ready.cert with e|e
  · exact (e.repeatOn R _ count).light
  · exact (e.repeatOn R _ count).light

open scoped Classical in
/-- Activation. `release`: tap input bits and binary outputs, retaining
original output budget as excess over input-bit toll, retaining bump `1-(b-a)*(2*k)`
for binary output depths. `exchange`: trade for fresh activation (modulo leakage losses). -/
theorem play (C : Call E)
    (ready : Ready A k a b M claim) (l : Nat.card I * k ≤ M)
    (live : τ.Live G P.all) (good : τ.Good G) :
    val E R I k a b claim ≤ τ.H G (output A P.f P.g) +
      (2*k + 1/a) * (xCap E A R I k + yCap E A R - τ.H G P.all) := by
  have pos := ready.a_pos
  have r : A.Range a (1-a) := by
    intro x y z e p hp q hq m u
    have f := ready.range x y z e p hp q hq m u
    exact ⟨f.1,f.2.trans (by linarith only [ready.a_le,ready.b_le])⟩
  have low := sub_nonneg.mpr ready.narrow
  obtain ⟨F,d⟩ := Ping.crowd B τ.roots
  rw [val,mul_assoc,← cap]
  refine (mul_le_mul_of_nonneg_left (C F (glow ready l)) low).trans ?_
  refine (Ping.exchange P.typed (P.live live) good
    (P.release ready live good).settle pos (r.repeatOn R _) low
    (sub_le_self _ (mul_nonneg (sub_nonneg.mpr ready.a_le) (by positivity)))
    (by positivity) F d).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (P.height live good)
    (show 0 ≤ 2*k + 1/a by positivity)]

end Pack
end Roll

open scoped Classical in
/-- Binary fresh problem bound suffices for activation. -/
theorem Call.spirit (C : Call E) : Spirit E where
  lower ready l good lf lg tx ty :=
    Roll.Pack.play ⟨_,_,tx,ty⟩ C ready l (lf.map₂ lg Prod.mk) good

end OAI.NumberTheory.EllipticRank.Apex
