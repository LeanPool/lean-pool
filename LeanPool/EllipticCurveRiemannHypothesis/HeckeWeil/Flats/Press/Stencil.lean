/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Press.Pattern

/-! How to specify a pattern with public locality. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

/-- Window of data: cable means and pack shifts on an indexed neighborhood,
plus one global level. -/
structure Window (k : ℕ) (D H : Type) where
  /-- The real cable means at each neighbourhood index and port. -/
  μ : H → Port D → ℝ
  /-- The pack shift at each neighbourhood index and port. -/
  shift : H → Port D → Vec k
  /-- The single global level of the window. -/
  level : ℕ

/-- Pattern data at a base, with neighborhood indices in lieu of addresses. -/
structure Local (g : Shape) (k : ℕ) (D D' H : Type) where
  /-- The layout of each box. -/
  layout : g.R → Layout g k D
  /-- The box owning each pack position. -/
  owner : Vec k → g.R
  /-- The local port graph, returning a neighbourhood index and new base for each mode. -/
  dart : Bool → g.L → Port D' → H × g.L
  /-- The neighbourhood index, box and site that each node of a new base pulls, per mode. -/
  pull : Bool → g.L → g.C → H × g.R × g.S
  /-- The routes of each box in each of the two modes. -/
  routes : Bool → g.R → Routes g k D D'

/-- Rule for obtaining local pattern data from window. Neighborhood specified by a (fixed
finite) family of paths. -/
structure Stencil (g : Shape) (k : ℕ) (D D' : Type) where
  /-- The finite alphabet of neighbourhood indices. -/
  H : Alphabet
  /-- The path of ports leading to each neighbourhood index. -/
  path : H → List (Port D)
  /-- The rule producing local pattern data from a window. -/
  rule : Window k D H → Local g k D D' H

variable {g : Shape} {k : ℕ} {D D' B Y : Type}

namespace Stencil

variable (s : Stencil g k D D') [AddCommGroup Y]

/-- At each path, endpoint base and associated lane shift (pack bits discarded). -/
def loc (f : Frame D B (Y × Vec k)) (b : B) (h : s.H) : B × Y :=
  let t := f.walk (s.path h) (b, 0)
  (t.1, t.2.1)

/-- Assemble from local data and neighborhood addresses. -/
def assemble (loc : B → s.H → B × Y) (rule : B → Local g k D D' s.H) :
    Pattern g k D D' B Y where
  layout b := (rule b.1).layout b.2
  owner b := (rule b).owner
  plan m := {
    graph.dart v d :=
      let t := (rule v.1).dart m v.2 d
      let z := loc v.1 t.1
      ((z.1, t.2), z.2)
    pull v c :=
      let t := (rule v.1).pull m v.2 c
      let z := loc v.1 t.1
      ((z.1, t.2.1), z.2, t.2.2)
    routes b := (rule b.1).routes m b.2
  }

variable [Fintype D] [Fintype B] [Fintype Y]
  (f : Fabric D B (Y × Vec k))

/-- Read the window from the fabric. -/
def window (b : B) : Window k D s.H where
  μ h := f.mean (s.loc f.graph b h).1
  shift h d := (f.graph.dart (s.loc f.graph b h).1 d).2.2
  level := f.level

/-- Assembled pattern: window determines local data; path indices routed into actual
locations. -/
def pattern : Pattern g k D D' B Y := s.assemble (s.loc f.graph) (s.rule ∘ s.window f)

end OAI.NumberTheory.HeckeWeil.Flats.Press.Stencil
