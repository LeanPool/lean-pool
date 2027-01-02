/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stamp.Pi

/-! # Digit moves and the cut loss bound -/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open OAI.NumberTheory.BSD.RADCOM.Layout

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

open scoped Classical in
/-- The loss `288 * (number of layout positions) * b^2 / J`. -/
def cutLoss {τ : Type} (L : Layout τ) (b J : ℝ) : ℝ :=
  288 * Nat.card L.idx * b^2 / J

open scoped Classical in
/-- The statement of the digit move price bound for families of contracted generators close to
wires. -/
class DigitMove : Prop where
  bound {K : Type} [Field K] [CharZero K] {C : Tariff K} (na : ¬ C.arch)
    {τ : Type} {D : Decor τ} {ι : Type} [Fintype ι]
    {L : ι → Layout τ} {R : ι → Type} [∀ i, Fintype (R i)] [∀ i, Nonempty (R i)]
    (H : ι → ℝ) (x : ∀ i, Gen K (R i))
    {y : ∀ i, Gen K (R i × D.Let (L i))} {b : ι → ℝ}
    (nn : ∀ i, 0 ≤ b i) (close : ∀ i, Gen.Close C (y i) (Gen.wire K _ 0) (b i))
    {J A : ℝ} (hJ : 0 < J) (h : J ≤ A) :
    let g := D.pi (fun i => Gen.contract D.dir (H i) (x i) (y i))
    Gen.Cheaper C (D.mark J g) (D.mark A g)
      (rent J (Layout.join L) - rent A (Layout.join L) + ∑ i, cutLoss (L i) (b i) J)

end OAI.NumberTheory.BSD.RADCOM.Stamp
