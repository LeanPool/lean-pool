/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Exclusion.Directions

/-! # Complete free histories under additive loading -/

@[expose] public section

noncomputable section

namespace C19Bell.Count
open LeanEinstein.V37Substrate LeanEinstein.Stage1 C19Born

open Stage1Native Stage1Native.SharedAction

/-- Neighbor map of the infinite C19 lattice. -/
abbrev nb := infiniteGeometry.neighbor

end C19Bell.Count

namespace C19Bell.NativePair
open LeanEinstein.V37Substrate LeanEinstein.Stage1 C19Born
open InfiniteDynamics (W)
open Creation (plus)

/-- The two starting layers. -/
abbrev Data := C19Born.Field × C19Born.Field

/-- Subtract the baseline and both one-input contributions at the
area used by the V3.7 bond, before taking its C19 differences. -/
def interaction (q a b : C19Born.Field) (x : Site) : C3 :=
  W (plus (plus q a) b) x - W (plus q a) x - W (plus q b) x + W q x

theorem crossTerms (q a b : C19Born.Field) (x : Site) :
    interaction q a b x =
      wedge (a.chi x) (b.psi x) + wedge (b.chi x) (a.psi x) := by
  funext i
  fin_cases i <;> simp [interaction,W,plus,wedge] <;> ring

theorem same (q a : C19Born.Field) (x : Site) :
    interaction q a a x = 0 ↔ W a x = 0 := by
  rw [crossTerms]
  change W a x + W a x = 0 ↔ _
  constructor
  · intro e
    funext j
    exact Exchange.self_neg_zero (eq_neg_iff_add_eq_zero.mpr (congrFun e j))
  · intro e
    rw [e,add_zero]

/-- Includes arbitrary phases, all neighbors, both times and both fields.
The whole disturbance, including its location, travels with its label. -/
def addData (a b : Data) : Data := (plus a.1 b.1,plus a.2 b.2)

/-- Free evolution after addition of two complete profiles. -/
def launch (h : ℝ) (bg a b : Data) : History :=
  let q := addData bg (addData a b)
  run h q.1 q.2

theorem launch_comm (h : ℝ) (bg a b : Data) :
    launch h bg a b = launch h bg b a := by
  have sameData : addData a b = addData b a := by
    simp only [addData, plus, add_comm]
  unfold launch
  rw [sameData]

/-- The common map may use the entire pattern and any sequence of corner
operations independently on each input. The detector sees the full run.
Exchanging the labels here does not move either spatial profile. -/
theorem labels {P : Type} (h : ℝ) (bg : Data) (load : P → Data)
    (a b : P) (read : History → ℂ) :
    let f := launch h bg (load a) (load b)
    let g := launch h bg (load b) (load a)
    FreelyEvolves h f ∧ FreelyEvolves h g ∧ f = g ∧
      (read f = -read g ↔ read f = 0) := by
  intro f g
  have eq : f = g := launch_comm h bg (load a) (load b)
  refine ⟨free _ _ _,free _ _ _,eq,?_⟩
  rw [eq]
  exact ⟨Exchange.self_neg_zero,fun e => by rw [e,neg_zero]⟩

/-- A zero contribution on both initial layers. -/
def blank : Data := ⟨⟨0,0⟩,⟨0,0⟩⟩

/-- No nonzero alternating interaction amplitude of this form survives
subtraction of the two one-input controls and the background. -/
def response (h : ℝ) (bg a b : Data) (read : History → ℂ) :=
  read (launch h bg a b) - read (launch h bg a blank) -
    read (launch h bg b blank) + read (run h bg.1 bg.2)

theorem response_comm (h : ℝ) (bg a b : Data) (read : History → ℂ) :
    response h bg a b read = response h bg b a read := by
  unfold response
  rw [launch_comm h bg a b]
  ring

theorem mixed (h : ℝ) (bg a b : Data) (read : History → ℂ) :
    response h bg a b read = response h bg b a read ∧
    (response h bg a b read = -response h bg b a read ↔ response h bg a b read = 0) := by
  have e := response_comm h bg a b read
  exact ⟨e,by rw [e]; exact ⟨Exchange.self_neg_zero,fun z => by rw [z,neg_zero]⟩⟩

end C19Bell.NativePair
