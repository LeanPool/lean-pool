/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Pair
public import LeanPool.FPPLimitShape.AhlbergHoffman.Bridge.Shift
public import Mathlib.Probability.ProductMeasure

/-!
# Worlds of road copies and prepared roads

Source: Part V, Definition 3.2 (translated copies with fresh private inputs), Part V, Section 3.2
(preparation of a road in its own
strip), Part V, Section 5 (private coordinates indexed by location and road), Part V, Section 7
(separate private arrays for the roads of a
grid).

A *world* over a countable label set `Λ` is the physical configuration together with, for every
label, one private
array of the pair's field and one private copy of all edge weights. The law is the product of the
physical law `P`,
and, for each label, the product law of the field and an independent copy of `P`.

A *road copy* is one of the pair's two rules translated by a lattice vector `z` (its nominal line is
`{z/n + t d}` in scaled space) and read on one label. It is *prepared* (Part V, Section 3.2): the
rule receives the physical weights of
the edges whose midpoint lies within `r + K_lat/n` of the copy's nominal line in the oblique norm,
and the label's
private copy of every other edge weight.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}

/-- The inputs read on one label: a private array of the field and a private copy of the edge
weights.
-/
abbrev LabelInput (U : PrivateField) : Type := (U.Index → U.Sample) × Config

/-- A world: the physical configuration and the inputs of every label. -/
abbrev World (U : PrivateField) (Λ : Type) : Type := Config × (Λ → LabelInput U)

/-- The product sigma-field of a world. -/
@[reducible] noncomputable def worldMeasurableSpace (U : PrivateField) (Λ : Type) :
    MeasurableSpace (World U Λ) :=
  letI := U.sampleMeasurable
  inferInstance

/-- The product law of a world: `P` for the physical weights and, independently for each label, the
field's product
law and an independent copy of `P`. -/
noncomputable def worldLaw (P : Measure Config) (U : PrivateField) (Λ :
Type) :
    @Measure (World U Λ) (worldMeasurableSpace U Λ) :=
  letI := U.sampleMeasurable
  letI : ∀ i, IsProbabilityMeasure (U.law i) := U.probability
  P.prod (Measure.infinitePi fun _ : Λ => (Measure.infinitePi U.law).prod P)

/-- A copy of one of the pair's roads: its type (`false`: `A`, `true`: `B`), lattice translation and
label.
-/
structure RoadCopy (Λ : Type) where
  /-- `true` for a `B`-road, `false` for an `A`-road. -/
  isB : Bool
  /-- The microscopic lattice translation of the rule. -/
  shift : ℤ × ℤ
  /-- The label whose private inputs the copy reads. -/
  label : Λ

/-- The nominal direction of a copy. -/
noncomputable def copyDirection (g : RoadGeometry f) {Λ : Type} (c : RoadCopy Λ) : Plane :=
  cond c.isB (directionB g) (directionA g)

/-- Translation of a parametrized walk by a lattice vector; the nominal clock is unchanged. -/
noncomputable def translateWalk (p : ParametrizedWalk) (z : ℤ × ℤ) : ParametrizedWalk :=
  ⟨((fun i => p.val.1 i + z), p.val.2),
    (fun i => (Bridge.shiftIso z).map_rel_iff.mpr (p.property.1 i)), p.property.2⟩

/-- The midpoint of an edge, in microscopic coordinates. -/
noncomputable def edgeMidpoint (e : Edge) : Plane :=
  Sym2.lift ⟨fun a b => midpoint ℝ (toPlane a) (toPlane b), fun _ _ => midpoint_comm _ _⟩ e.val

/-- The strip of a nominal line `{z/n + t d}` (Part V, Section 3.2): edges whose scaled midpoint is
within `r + K_lat/n` of the line
in the oblique norm, with `r = s/1000`. -/
noncomputable def stripEdges (g : RoadGeometry f) (n : ℕ+) (d : Plane) (z : ℤ × ℤ) : Set Edge :=
  {e | ∃ t : ℝ, ‖g.frame ((1 / (n : ℝ)) • edgeMidpoint e - ((1 / (n : ℝ)) • toPlane z + t • d))‖ ≤
    (g.s : ℝ) / 1000 + latticeConstant g / n}

/-- The configuration equal to `ω` on `E` and to `ω'` elsewhere. -/
noncomputable def mixConfig (E : Set Edge) (ω ω' : Config) : Config := by
  classical
  exact fun e => if e ∈ E then ω e else ω' e

/-- The walk of a prepared road copy in a world (Part V, Section 3.2): the rule, translated by the
copy's shift, reads the physical
weights in its strip, the label's private weight copies elsewhere, and the label's private array. -/
noncomputable def copyWalk {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) {Λ : Type}
    (c : RoadCopy Λ) (x : World π.U Λ) : ParametrizedWalk :=
  let rule := cond c.isB π.roadB.rule π.roadA.rule
  let ω := mixConfig (stripEdges g n (copyDirection g c) c.shift) x.1 (x.2 c.label).2
  translateWalk (rule (ω ∘ Bridge.edgeShift c.shift, (x.2 c.label).1 ∘ π.U.shift c.shift)) c.shift

/-- The nominal point `z/n + t d` (scaled space) at nominal parameter `t` of a copy. -/
noncomputable def copyNominal (g : RoadGeometry f) (n : ℕ+) {Λ : Type} (c : RoadCopy Λ) (t : ℝ) :
Plane :=
  (1 / (n : ℝ)) • toPlane c.shift + t • copyDirection g c

/-- The occurrence coordinate of the first cut of a copy at nominal level `t` (the marked cut when
`t` is an
integer; Part V, Definition 3.2 and Section 8.1). -/
noncomputable def copyCut {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) {Λ : Type}
    (c : RoadCopy Λ) (x : World π.U Λ) (t : ℝ) : ℝ :=
  cutParameter (copyWalk π c x) t

end AhlbergHoffman.Strict.Improvement
