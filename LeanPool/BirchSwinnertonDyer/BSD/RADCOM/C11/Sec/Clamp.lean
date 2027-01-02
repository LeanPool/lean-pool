/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.DegDefs

/-!
# Endpoint penalties on calls

This API allows a possibly nonclosed regularity domain: assume the degree
extends to a closed system. Still the penalty limit computes interval calls.

`addCuts` is charging by cut indicators, `penalizeSeg` the particular
two-endpoint penalty, both unnormalized.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR

namespace Deg

variable {L : Type*} [Min L] [Len L] (d : Deg L ℝ)

/-- The degree with added charges `a i` times the length of the intersection with `F i`. -/
def addCuts {ι : Type*} [Fintype ι] (F : ι → L) (a : ι → ℝ) : Deg L ℝ :=
  d.plus fun Y ↦ ∑ i, a i * len (Y ⊓ F i)

/-- The degree penalized by `r` at both endpoints `A` and `B`, then shifted by `-r`. -/
def penalizeSeg (A B : L) (r : ℝ) : Deg L ℝ :=
  (d.addCuts (fun i : Bool ↦ if i then B else A) (fun _ ↦ r)).shift (-r)

lemma addCuts_reg {ι : Type*} [Fintype ι] (F : ι → L) (a : ι → ℝ) :
    (d.addCuts F a).Reg = d.Reg := rfl

lemma addCuts_deg {ι : Type*} [Fintype ι] (F : ι → L) (a : ι → ℝ) (Y) :
    (d.addCuts F a).deg Y = d.deg Y + ∑ i, a i * len (Y ⊓ F i) := rfl

lemma penalizeSeg_reg (A B : L) (r : ℝ) :
    (d.penalizeSeg A B r).Reg = d.Reg := rfl

end Deg

lemma Deg.penalizeSeg_deg {L : Type*} [ValLat L] (d : Deg L ℝ) (A B : L) (r : ℝ) (Y : L) :
    (d.penalizeSeg A B r).deg Y =
      d.deg Y + r * len A - r * (gap A Y + gap Y B) := by
  simp [penalizeSeg, shift, addCuts, plus, gap, inf_comm Y A]
  ring

namespace C11
open Filter Topology

/-- Task class asserting that cut charges preserve fullness and that penalty limits compute interval
calls. -/
class Clamp : Prop where
  addCuts
      {C : Sheet} [C.Length]
      {d : Deg C.Cut ℝ} {V} (hd : d.FullOn V)
      {ι : Type} [Fintype ι] (F : ι → C.Cut) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (d.addCuts F a).FullOn V

  penalizeSeg
      {C : Sheet} [C.Length]
      {d : Deg C.Cut ℝ} {V} (hd : d.FullOn V) (A B : C.Cut) {r} (hr : 0 ≤ r) :
    (d.penalizeSeg A B r).FullOn V

  limit
      {C : Sheet} [C.Length]
      {d D : Deg C.Cut ℝ} {V} (hd : d.Law) (hD : D.FullOn V)
      (h : ∀ Y, d.Reg Y → D.Reg Y ∧ D.deg Y = d.deg Y)
      {A B} (le : A ≤ B) (ha : d.Reg A) (hb : d.Reg B) (t : ℝ) :
    Tendsto (fun r ↦ (d.penalizeSeg A B r).H t - r * len A) atTop
      (𝓝 ((d.interval A B).H t + d.score t A))

end C11
end OAI.NumberTheory.BSD.RADCOM
