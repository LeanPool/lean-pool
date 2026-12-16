/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Sensor.Formula
public import LeanPool.BealConjecture.Sensor.Port

/-!
# Bracket estimate (internal interface)

 Here `T` remains finite. Our proof splits
into the bracket estimate and analytic estimates on profiles as
`T → ∞`.
-/

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.Beal.WindowPrice.Mux

open Cone Sensor OAI.NumberTheory.Transcendence.Arith MeasureTheory Profile Asymptotic

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ}

open scoped Classical in
/-- The core of type `P.Piece i` used in the sensor construction. -/
def core (P : Mux K A J D N) (i : D) : P.Piece i := ⟨_, (P.win i).cut.mem_parts⟩

open scoped Classical in
/-- The schedule data for the sensor construction, with `h`, `pos`, `δ` among its fields. -/
structure Schedule (P : Mux K A J D N) (v : FinPlace K) (κ : ℝ) where
  /-- The `h` parameter of `Schedule`, of type `ℝ`. -/
  h : ℝ
  pos : 0 < h
  /-- The δ of `Schedule`, of type `D → ℝ`. -/
  δ : D → ℝ
  /-- The β of `Schedule`, of type `D → Fin (N+1) → ℝ`. -/
  β : D → Fin (N+1) → ℝ

namespace Schedule

variable {P : Mux K A J D N} {v : FinPlace K} {κ : ℝ} (S : Schedule P v κ)

open scoped Classical in
/-- The γ for the sensor construction, given by `S.β i j + (P.win i).slope v κ`. -/
def γ (i : D) (j : Fin (N + 1)) := S.β i j + (P.win i).slope v κ

open scoped Classical in
/-- The η for the sensor construction, given by `S.β i j.castSucc - S.δ i`. -/
def η (i : D) (j : Fin N) := S.β i j.castSucc - S.δ i

open scoped Classical in
/-- The target for the sensor construction, given by `(P.band i j).lid 0 (P.top i j) (S.δ i +
  (P.win i).slope v κ)`. -/
def target (i : D) (j : Fin N) :=
  (P.band i j).lid 0 (P.top i j) (S.δ i + (P.win i).slope v κ)

variable (T : ℝ)

open scoped Classical in
/-- The raise by for the sensor construction, given by `P.off s * (S.h*T)`. -/
def raiseBy (s : J) := P.off s * (S.h*T)

open scoped Classical in
/-- The port for the sensor construction, given by `(P.start i - j.val) * (S.h*T) slope j :=
  P.coeffScore S.h T i j.castSucc + S.η i j`. -/
def port (i : D) : Port N where
  level j := (P.start i - j.val) * (S.h*T)
  slope j := P.coeffScore S.h T i j.castSucc + S.η i j

open scoped Classical in
/-- The curve for the sensor construction, given by `P.curve S.h T (S.γ i) i a`. -/
abbrev curve (i : D) (a : P.Piece i) : Curve N := P.curve S.h T (S.γ i) i a

open scoped Classical in
/-- The depth for the sensor construction, given by `(S.port T i).depth (S.curve T i (P.core
  i)) lower j`. -/
def depth (lower : Bool) (i : D) (j : Fin N) :=
  (S.port T i).depth (S.curve T i (P.core i)) lower j

open scoped Classical in
/-- Bookkeeping conditions ensured by taking `T` sufficiently large. -/
structure OK : Prop where
  t_pos : 0 < T
  score_gt (i t) : P.floorScore S.h T i < P.score S.h T S.δ S.β i t
  curve (i a) : (S.curve T i a).Valid
  nominal (i a) : (P.curve S.h T 0 i a).Valid
  port (i) : (S.port T i).Valid
  window (lower i j) : Window 0 (S.depth T lower i j)
  exterior (i j) {a} : a ≠ P.core i → ∀ r, 0 < r →
    (S.curve T i a).cap r ≤ (S.port T i).line j r

open scoped Classical in
/-- The slot err for the sensor construction, given by `(P.win i).cut.J.mass * ∫ r, |S.depth T
  lower i j r - S.target i j r| ∂logHaar`. -/
def slotErr (lower : Bool) (i : D) (j : Fin N) : ℝ :=
  (P.win i).cut.J.mass * ∫ r, |S.depth T lower i j r - S.target i j r| ∂logHaar

variable [Fintype D] [Fintype J]

open scoped Classical in
/-- The error for the sensor construction, given by `∑ _s : J, ∑ i, ∑ j, S.slotErr T lower i
  j`. -/
def error (lower : Bool) : ℝ :=
  ∑ _s : J, ∑ i, ∑ j, S.slotErr T lower i j

open scoped Classical in
/-- A concrete sensor realization. -/
structure Run (L : ScaledModel v κ) where
  ok : S.OK T
  /-- The live of `Run`, of type `Bool`. -/
  live : Bool
  /-- The `b` parameter of `Run`, of type `L.I → ℝ`. -/
  b : L.I → ℝ
  scale : ∃ g > 0, ∀ k, L.b k = g * b k
  /-- The f of `Run`, of type `Type`. -/
  F : Type
  [field : Field F]
  [charZero : CharZero F]
  [isAlgClosed : IsAlgClosed F]
  /-- The `e` parameter of `Run`, of type `K →+* F`. -/
  e : K →+* F
  /-- The σ of `Run`, of type `F →+* L.B`. -/
  σ : F →+* L.B
  emb : σ.comp e = L.emb
  /-- The `z` parameter of `Run`, of type `L.I → ∀ i, P.Term i → L.B`. -/
  z : L.I → ∀ i, P.Term i → L.B
  av (k i t) : (L.lab k).av (z k i t) = Real.exp (-(P.score S.h T S.δ S.β i t / L.b k))

attribute [instance] Run.field Run.charZero Run.isAlgClosed

namespace Run

variable {S T} {L : ScaledModel v κ} (R : S.Run T L)
  [Finite X] [Nonempty X]

open scoped Classical in
/-- The underlying data for the sensor construction, given by `P.raw S.h T R.live L R.b R.e R.σ
  R.z`. -/
def raw : Asymptotic L.u := P.raw S.h T R.live L R.b R.e R.σ R.z

open scoped Classical in
/-- The protocol for the sensor construction, given by `if R.live then P.cost L S.δ else 0`. -/
def protocol : ℝ := if R.live then P.cost L S.δ else 0

open scoped Classical in
/-- Like the baseline, but with actual rather than nominal residual. -/
def backing : Asymptotic L.u :=
  Asymptotic.mk L.u fun k =>
    (∑ s, A.drift (up (S.raiseBy T s))) +
    (∑ u : P.Noise, (Env.atom u.2.2.val (Seed (R.b k))).drift (up (P.level S.h T u))) +
    ∑ i, ∑ a, ∫ r, (S.curve T i a).resid r ∂((L.lab k).μ a.val (L.b k))

open scoped Classical in
/-- Bracket the raw cost using slot errors. -/
def Bracket : Prop :=
  R.raw - R.backing - const L.u R.protocol ∈
    Set.Icc (-const L.u (S.error T true)) (const L.u (S.error T false))

end Run

end Schedule

end OAI.NumberTheory.Beal.WindowPrice.Mux
