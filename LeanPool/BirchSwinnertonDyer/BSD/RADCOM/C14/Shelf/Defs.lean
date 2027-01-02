/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Lodge.Defs

/-! # Collision torches -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open OAI.NumberTheory.ShaFiniteness Sheet

variable {W : Coh} [W.Metric] {R : Type} [Fintype R]

/-- f is cheap on A: after extending with separator E and adding X,
shifting by the given sector shifts results in low price. Also, extending
f trivially results in a flag invariant under those shifts. -/
structure Cheap (Z : Sector W R) (v : W.Place) (T err : ℝ)
    (E : W.C.Ob) (X : W.G.Back.NFlag)
    (A : W.C.Ob) (s : R → W.G.Back.Arr) (f : W.G.Back.NFlag) : Prop where
  normal : v.Normal
  tpos : 0 < T
  even : Z.Even
  here : Z.Here v
  sep : W.Register E
  sep_step : W.StepF E X
  register : W.Register A
  on (r) : s r :ₒ W.H (A * E) ⟶ W.H (A * E)
  iso (r) : (s r).Iso
  test : W.TestF A f
  fixed (r) : (s r).act (f.rr (W.H E)) = f.rr (W.H E)
  step (r) : W.StepF (A * E) ((s r).act (f * X))
  low : Z.priceF v T (A * E) (fun r => (s r).act (f * X)) ≤ err

/-- Cheap at the packet, with spectator A. -/
structure Lodge.OK (L : Lodge W R) (v : W.Place) (T err : ℝ) (A : W.C.Ob)
    (f : W.G.Back.NFlag) : Prop where
  register : W.Register A
  cheap : Cheap L.Z v T err L.sep L.flag (A * L.pkt) (L.atShift A) f

/-- Test apparatus on packet and fresh register. -/
structure Torch (W : Coh) [W.Metric] (R ι κ : Type) where
  /-- The normalized flag tagging each element of `R`. -/
  tag : R → W.G.Back.NFlag
  /-- The fresh register object. -/
  fresh : W.C.Ob
  /-- The generic normalized flag of the torch. -/
  gen : W.G.Back.NFlag
  /-- The backward arrow for each move index. -/
  move : ι → W.C.Back.Arr
  /-- The code assigned to an element of `R` and a move index. -/
  code : R → ι → κ

namespace Torch
variable {ι κ : Type} (t : Torch W R ι κ)

/-- The generic arrow of the move `t.move i`. -/
def hit (i : ι) : W.G.Back.Arr := W.Harr (t.move i)

/-- Extend f trivially and move. -/
def spark (A : W.C.Ob) (i : ι) (f : W.G.Back.NFlag) : W.G.Back.NFlag :=
  ((W.H A).id * t.hit i).act (f.rr (W.H t.fresh))

/-- Conditions on a torch: tags, register, test flag, mean and size bounds of the generator,
isomorphic moves and cardinality bounds. -/
structure Good [Fintype ι] [Fintype κ] (L : Lodge W R) (p : Param) (ρ : ℝ) : Prop where
  tags : L.Tags p ρ t.tag
  register : W.Register t.fresh
  test : W.TestF t.fresh t.gen
  mean : t.gen.mean = 0
  size : t.gen.size ∈ Set.Icc 1 p.L
  on (i) : t.move i :ₒ (L.pkt * t.fresh).back ⟶ (L.pkt * t.fresh).back
  iso (i) : (t.move i).Iso
  card : Real.log (Fintype.card ι) ∈ Set.Icc (p.P^95) (p.P^105)
  codes : Real.log (Fintype.card κ) ≤ p.P / 2
  motion (r i) :
    let y := t.tag r * t.gen
    ((t.hit i).act y).d₂ y ≤ 1 / p.P^12000
  coh (r i j) : t.code r i = t.code r j →
    let y := (t.tag r).rr (W.H t.fresh)
    ((t.hit i).act y).d₂ ((t.hit j).act y) ≤ 1 / p.P^12000

end Torch

/-- Proposition class: a good torch and winning price yield distinct moves `i`, `j` and an
admissible flag giving a collision. -/
class Shelf : Prop where
  collision {W : Coh} [W.Metric] [W.Strict] [W.TensorCompat]
    {R ι κ : Type} [AddCommGroup R] [Fintype R]
    [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    {p : Param} {L : Lodge W R} {v : W.Place} {t : Torch W R ι κ} {ρ err : ℝ} :
    v.Normal → L.Good v → L.WinPrice p v 0.1 ρ err → t.Good L p ρ →
    ∃ (i j : ι) (A : W.C.Ob) (f : W.G.Back.NFlag),
      i ≠ j ∧ L.OK v p.T err A f ∧ (t.spark A i f).d₁ (t.spark A j f) ≤ 1 / p.P^2

end OAI.NumberTheory.BSD.RADCOM.C14
