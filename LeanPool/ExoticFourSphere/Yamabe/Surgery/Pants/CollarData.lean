/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Surgery.Pants.SurfaceDefinitions
public import Mathlib.Analysis.Normed.Group.AddCircle

/-! # Collar coordinates -/

namespace ExoticFourSphere

@[expose] public section
noncomputable section
namespace Yamabe.Surgery.Pants
open Klein

local notation "A" => AddCircle (1 : ℝ)

/-- Angular origin measured in turns from the midpoint of the front
cuff segment, chosen to put ear 0 at the half turns. -/
def mark (i : Fin 3) : ℝ :=
  if i = 0 then 0 else if i = 1 then 1/4 else -(1/4)

/-- Angle on panel b if positive-edge Fermi coordinate is t. -/
def cAngle (b : Bool) (i : Fin 3) (t : ℝ) : ℝ :=
  (if b then 1/2 - t else t) - mark i

/-- Darboux coordinates at cuff i; valid on |p|<width.
Second coordinate is turns. Use cuff_panel to compute. -/
def cuff (i : Fin 3) (x : ℝ × A) : Pants :=
  Classical.epsilon (fun y => ∃ b t, |t| ≤ 1/4 ∧ (cAngle b i t : A) = x.2 ∧
    y = panel b (fromCuff i (x.1,t)))

/-- The inverse collar used in `Pants`, with type `ℝ × A`. -/
def inverseCollar (i : Fin 3) (y : Pants) : ℝ × A :=
  Classical.epsilon (fun x => |x.1| < width ∧ cuff i x = y)

/-- Cuff l defined by `cuff i (x.1,x.2)`. -/
def cuffL (i : Fin 3) (x : ℝ × ℝ) : Pants :=
  cuff i (x.1,x.2)

/-- Smooth signed boundary coordinate near cuff i.
Band membership is simply `depth i y < width`. -/
def depth (i : Fin 3) (y : Pants) : ℝ :=
  (toCuff i y.coordinate).1

/-- Boundary defined by `Finset.univ.inf' Finset.univ_nonempty (fun i => depth i y)`. -/
def boundary (y : Pants) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => depth i y)

/-- The subset of `y` satisfying `depth i y < width`. -/
def band (i : Fin 3) : Set Pants := {y | depth i y < width}

/-- Ear i runs in the second coordinate from cuff i+1 to cuff i-1.
The closed surface portion has |x.2|≤1/4. -/
def seamChart (i : Fin 3) (x : ℝ × ℝ) : Pants :=
  panel false (fromSeam i (-x))

/-- The seam domain subset of `(ℝ × ℝ)`. -/
def seamDomain : Set (ℝ × ℝ) :=
  {x | |x.1| < width ∧ -width < bd x.1 (-x.2) ∧ -width < bd x.1 x.2}

/-- Small angle displacement in the ear-cuff corner. -/
def dev (p q : ℝ) : ℝ :=
  Real.arsinh (p / Real.sqrt (q^2 + C^2)) / C

/-- The seam depth is `(toSeam i y.coordinate).1`. -/
def seamDepth (i : Fin 3) (y : Pants) : ℝ :=
  (toSeam i y.coordinate).1

/-- The subset of `y` satisfying `seamDepth i y < width`. -/
def seamCollar (i : Fin 3) : Set Pants := {y | seamDepth i y < width}

/-- The inverse seam chart used in `Pants`, with type `ℝ × ℝ`. -/
def inverseSeamChart (i : Fin 3) (y : Pants) : ℝ × ℝ :=
  Classical.epsilon (fun x => x ∈ seamDomain ∧ seamChart i x = y)

end Yamabe.Surgery.Pants

end

end

end ExoticFourSphere
