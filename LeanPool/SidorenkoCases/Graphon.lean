/-
Copyright (c) 2026 The Formal Conjectures Authors and Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Conjectures Authors, Eonwoo Yoo
-/

/-
Copyright 2026 The Formal Conjectures Authors.
Modifications Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/- Lean Pool adapted the imports and updated the code for its Lean and Mathlib version. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.SmallGraphs

/-! # Graphons on the unit interval and their homomorphism densities -/

@[expose] public section

namespace LimitObjects

open MeasureTheory MeasureTheory.Measure Finset SimpleGraph

/-- The unit interval with its Borel measurable structure. -/
abbrev UnitInterval : Type := Set.Icc (0 : ℝ) 1

/-- The Formal Conjectures presentation of a graphon on the unit interval, used
for the step approximation. `Graphon.ofTauCeti` supplies this view of a Tau Ceti graphon. -/
structure Graphon where
  /-- The function on pairs of points. -/
  toFun : UnitInterval × UnitInterval → UnitInterval
  measurable : Measurable toFun
  symmetric : ∀ x y : UnitInterval, toFun (x, y) = toFun (y, x)

instance : CoeFun Graphon (fun _ => UnitInterval × UnitInterval → UnitInterval) := ⟨Graphon.toFun⟩

namespace Graphon

/-- View a Tau Ceti graphon as a unit-interval-valued function on the square. -/
noncomputable def ofTauCeti
    (W : TauCeti.DenseGraphLimits.Graphon UnitInterval volume) : Graphon where
  toFun p := ⟨W p.1 p.2, W.mem_Icc p.1 p.2⟩
  measurable := W.measurable.subtype_mk
  symmetric x y := Subtype.ext (W.symm x y)

@[ext]
theorem ext {W₁ W₂ : Graphon} (h : ∀ p, W₁ p = W₂ p) : W₁ = W₂ := by
  cases W₁; cases W₂; congr; funext p; exact h p

/-- Evaluate a graphon on an unordered pair of points. -/
def evalSym2 (W : Graphon) (e : Sym2 UnitInterval) : ℝ :=
  Sym2.lift ⟨fun u v => (W (u, v) : ℝ), fun u v => by simp [W.symmetric]⟩ e

/-- Evaluate a graphon at the images of the two endpoints. -/
def evalEdge {V : Type*} (W : Graphon) (x : V → UnitInterval) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v => (W (x u, x v) : ℝ), fun u v => by simp [W.symmetric]⟩ e

end Graphon

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The product of the graphon weights over the edges of a vertex assignment. -/
def graphonHomIntegrand (H : SimpleGraph V) [DecidableRel H.Adj]
    (W : Graphon) (x : V → UnitInterval) : ℝ :=
  ∏ e ∈ H.edgeFinset, W.evalEdge x e

/-- Integrate the edge-weight product over independently sampled vertex positions. -/
noncomputable def graphonHomDensity (H : SimpleGraph V) [DecidableRel H.Adj]
    (W : Graphon) : ℝ :=
  ∫ x : V → UnitInterval, graphonHomIntegrand H W x ∂(Measure.pi fun _ => volume)

/-- The average graphon weight over the unit square. -/
noncomputable def graphonEdgeDensity (W : Graphon) : ℝ :=
  ∫ p : UnitInterval × UnitInterval, (W p : ℝ) ∂(volume.prod volume)

omit [DecidableEq V] in
/-- The change of graphon representation preserves the density of every finite graph. -/
theorem graphonHomDensity_ofTauCeti (H : SimpleGraph V) [DecidableRel H.Adj]
    (W : TauCeti.DenseGraphLimits.Graphon UnitInterval volume) :
    graphonHomDensity H (Graphon.ofTauCeti W) = TauCeti.DenseGraphLimits.homDensity H W := by
  rw [TauCeti.DenseGraphLimits.homDensity_def, graphonHomDensity]
  congr 1
  funext x
  apply Finset.prod_congr rfl
  intro e _
  induction e using Sym2.ind with
  | _ u v =>
    rw [TauCeti.DenseGraphLimits.edgeFactor_mk]
    rfl

/-- The square integral in the unit-interval presentation is Tau Ceti's edge density. -/
theorem graphonEdgeDensity_ofTauCeti
    (W : TauCeti.DenseGraphLimits.Graphon UnitInterval volume) :
    graphonEdgeDensity (Graphon.ofTauCeti W) =
      TauCeti.DenseGraphLimits.homDensity (⊤ : SimpleGraph (Fin 2)) W := by
  rw [TauCeti.DenseGraphLimits.homDensity_top_fin_two]
  rfl

end LimitObjects
